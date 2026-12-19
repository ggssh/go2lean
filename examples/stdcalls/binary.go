package stdcalls

import "encoding/binary"

// RoundTrip16 writes v in big endian order and reads it back.
//
//lean:ensures result == v
func RoundTrip16(v uint16) uint16 {
	b := make([]byte, 2)
	binary.BigEndian.PutUint16(b, v)
	return binary.BigEndian.Uint16(b)
}

// RoundTrip32 writes v in little endian order after a byte and reads it
// back: the byte stays.
//
//lean:ensures result == v
func RoundTrip32(v uint32) uint32 {
	b := make([]byte, 4)
	binary.LittleEndian.PutUint32(b, v)
	return binary.LittleEndian.Uint32(b)
}

// RoundTrip64 writes v in little endian order and reads it back.
//
//lean:ensures result == v
func RoundTrip64(v uint64) uint64 {
	b := make([]byte, 8)
	binary.LittleEndian.PutUint64(b, v)
	return binary.LittleEndian.Uint64(b)
}

// Frame puts the length of the payload before it, in 4 bytes.
//
//lean:requires len(payload) < 1000000
//lean:ensures len(result) == len(payload) + 4
func Frame(payload []byte) []byte {
	var out []byte
	out = binary.BigEndian.AppendUint32(out, uint32(len(payload)))
	out = append(out, payload...)
	return out
}

// FrameLen reads the length of a frame.
//
//lean:requires len(b) >= 4
func FrameLen(b []byte) uint32 {
	return binary.BigEndian.Uint32(b)
}

// Read16 reads two bytes in each order. It panics if b has fewer than two,
// as Go does.
//
//lean:may_panic
func Read16(b []byte) (uint16, uint16) {
	return binary.BigEndian.Uint16(b), binary.LittleEndian.Uint16(b)
}

// Write64 writes v in big endian order into b. It panics if b has fewer
// than eight bytes.
//
//lean:may_panic
func Write64(b []byte, v uint64) []byte {
	binary.BigEndian.PutUint64(b, v)
	return b
}
