// Package b uses a type that the model of package a leaves out.
package b

import "example.com/multipkg/a"

// Client holds a connection.
type Client struct {
	conn a.Conn
}

// Count gives the count of the connection.
//
//lean:ensures result == result
func (c Client) Count() int { return c.conn.N() }
