// Package cancelbad is examples/cancel with a worker that can drop its job
// when the program stops.
package cancelbad

import "sync"

// Run gives two jobs to two workers. The interrupt goroutine is the
// environment: it asks the program to stop, at any point of the run.
//
// The check at the end finds the lost job.
//
//lean:system
//lean:always got <= sent && sent <= 2
func Run() {
	jobs := make(chan int)
	results := make(chan int, 2)
	done := make(chan struct{})
	stop := make(chan int, 1)
	var wg sync.WaitGroup
	go interrupt(stop)
	for i := 0; i < 2; i++ {
		wg.Add(1)
		go worker(jobs, results, done, &wg)
	}
	sent := 0
	for i := 0; i < 2; i++ {
		ok := submit(jobs, stop, i)
		if !ok {
			break
		}
		sent++
	}
	close(done)
	wg.Wait()
	close(results)
	got := 0
	for range results {
		got++
	}
	if got != sent {
		panic("a job is lost")
	}
}

// submit gives job j to a worker. It returns false if the environment
// stopped the program first.
func submit(jobs chan<- int, stop <-chan int, j int) bool {
	select {
	case jobs <- j:
		return true
	case <-stop:
		return false
	}
}

// worker does jobs until done is closed. It finishes the job that it has.
func worker(jobs <-chan int, results chan<- int, done <-chan struct{}, wg *sync.WaitGroup) {
	defer wg.Done()
	for {
		select {
		case j := <-jobs:
			// The defect: with done closed, this select can drop the job.
			select {
			case results <- j * 2:
			case <-done:
				return
			}
		case <-done:
			return
		}
	}
}

// interrupt asks the program to stop.
func interrupt(stop chan<- int) {
	stop <- 1
}
