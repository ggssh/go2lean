package rwmutex

import "sync"

//lean:system
func OverlappingReaders() {
	mu := new(sync.RWMutex)
	done := make(chan int)
	mu.RLock()
	go func() {
		mu.RLock()
		mu.RUnlock()
		done <- 1
	}()
	<-done
	mu.RUnlock()
}

// The second RLock can deadlock if a writer has already reserved the lock.
//
//lean:system
func PendingWriter() {
	mu := &sync.RWMutex{}
	done := make(chan int)
	mu.RLock()
	go func() {
		mu.Lock()
		mu.Unlock()
		done <- 1
	}()
	mu.RLock()
	mu.RUnlock()
	mu.RUnlock()
	<-done
}

//lean:system
func WriteUnlockOfReadLock() {
	var mu sync.RWMutex
	mu.RLock()
	mu.Unlock()
}

//lean:system
func ReadUnlockOfWriteLock() {
	var mu sync.RWMutex
	mu.Lock()
	mu.RUnlock()
}

//lean:system
func MissingReadLock() {
	var mu sync.RWMutex
	var value int
	done := make(chan int)
	go func() {
		mu.Lock()
		value = 1
		mu.Unlock()
		done <- 1
	}()
	if value != 0 {
		<-done
		return
	}
	<-done
}

//lean:system
func DeferredReceiver() {
	var first, second sync.RWMutex
	mu := &first
	mu.RLock()
	defer mu.RUnlock()
	mu = &second
	deferIfReadLocked(mu, false)
}

func deferIfReadLocked(mu *sync.RWMutex, read bool) {
	if read {
		mu.RLock()
		defer mu.RUnlock()
	}
}
