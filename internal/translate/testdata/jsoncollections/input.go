package jsoncollections

import "encoding/json"

func DecodeSlice(data []byte) (int, string, bool) {
	var dst []string
	bad := false
	if err := json.Unmarshal(data, &dst); err != nil {
		bad = true
	}
	var last string
	for _, s := range dst {
		last = s
	}
	return len(dst), last, bad
}

func DecodeMap(data []byte) (string, string, bool, bool) {
	dst := map[string]string{"keep": "old"}
	err := json.Unmarshal(data, &dst)
	return dst["x"], dst["keep"], dst == nil, err != nil
}

func EncodeMap(m map[string]string) ([]byte, error) {
	return json.Marshal(m)
}
