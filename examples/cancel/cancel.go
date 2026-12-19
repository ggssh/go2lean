// Package cancel is a worker pool that the environment can stop at any
// point, for step 2 of docs/design/tla.md.
package cancel

import "sync"

// Run gives two jobs to two workers. The interrupt goroutine is the
// environment: it asks the program to stop, at any point of the run.
//
// The proofs: for each schedule and each point of the stop, no deadlock and
// no panic (Run.safe). The check at the end panics if a job that a worker
// took has no result, so no job is lost. And the results are never more than
// the jobs (Run.always_1).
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
			results <- j * 2
		case <-done:
			return
		}
	}
}

// interrupt asks the program to stop.
func interrupt(stop chan<- int) {
	stop <- 1
}
