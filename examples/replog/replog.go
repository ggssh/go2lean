// Package replog is a replicated log with three nodes: a leader and two
// followers. It is step 4 of docs/design/tla.md: the state has values that
// are not integers (a slice for each log, an array of them, and messages
// that are structs), and the invariants have a forall.
//
// The leader appends each command to its log and sends it to the
// followers. An entry is committed when a majority has it: the leader and
// one follower. A follower learns the commit index from the next message.
package replog

import "sync"

// commands is the number of commands: the bound of each log. The proofs are
// for 1. With 2 the program has 6029 states: `go2lean explore` checks them,
// and finds the bug of a leader that counts a late ack
// (internal/explore/testdata/replogbad).
const commands = 1

// msg is an entry from the leader: the value at index (from 1), and the
// commit index of the leader.
type msg struct {
	index  int
	value  int
	commit int
}

// ack says that the follower from has the entries up to index.
type ack struct {
	from  int
	index int
}

// cluster is the state of the three nodes. Node 0 is the leader.
type cluster struct {
	mu     sync.Mutex
	logs   [3][]int
	commit [3]int
}

// leader replicates the commands 1, 2, ... and commits each one when a
// follower has it.
func leader(c *cluster, to1, to2 chan msg, acks chan ack, wg *sync.WaitGroup) {
	defer wg.Done()
	for v := 1; v <= commands; v++ {
		c.mu.Lock()
		c.logs[0] = append(c.logs[0], v)
		index := len(c.logs[0])
		commit := c.commit[0]
		c.mu.Unlock()
		m := msg{index: index, value: v, commit: commit}
		to1 <- m
		to2 <- m
		// Wait for an ack of this entry. An ack of an entry before it,
		// from the slower follower, does not count.
		for {
			a := <-acks
			if a.index >= index {
				break
			}
		}
		c.mu.Lock()
		c.commit[0] = index
		c.mu.Unlock()
	}
	close(to1)
	close(to2)
}

// follower appends each entry to its log and acks it.
func follower(c *cluster, id int, in chan msg, acks chan ack, wg *sync.WaitGroup) {
	defer wg.Done()
	for m := range in {
		c.mu.Lock()
		c.logs[id] = append(c.logs[id], m.value)
		if m.commit > c.commit[id] {
			c.commit[id] = m.commit
		}
		index := len(c.logs[id])
		c.mu.Unlock()
		acks <- ack{from: id, index: index}
	}
}

// Run starts the three nodes and waits for them.
//
// A node commits only what it has, and no log is longer than the bound:
//
// Two nodes agree on the entries that both have committed:
//
// An entry that the leader has committed is in the log of a follower too:
//
//lean:always forall i < 3 :: c.commit[i] <= len(c.logs[i]) && len(c.logs[i]) <= commands
//lean:always forall i < 3 :: forall j < 3 :: forall k < c.commit[i] :: k >= c.commit[j] || c.logs[i][k] == c.logs[j][k]
//lean:always forall k < c.commit[0] :: len(c.logs[1]) > k || len(c.logs[2]) > k
//lean:system
func Run() {
	c := &cluster{}
	to1 := make(chan msg, commands)
	to2 := make(chan msg, commands)
	acks := make(chan ack, 2*commands)
	var wg sync.WaitGroup
	wg.Add(3)
	go leader(c, to1, to2, acks, &wg)
	go follower(c, 1, to1, acks, &wg)
	go follower(c, 2, to2, acks, &wg)
	wg.Wait()
}
