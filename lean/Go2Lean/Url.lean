/-
Models of `net/url` (issue #70): `url.Parse`, `URL.String`, `URL.Redacted`, `URL.Hostname`,
`URL.Port`, `URL.EscapedPath`, `Userinfo`, `url.QueryEscape`,
`url.QueryUnescape`, `url.PathEscape` and `url.PathUnescape`.

The models are a port of the algorithms of Go 1.24 (`net/url/url.go`) on the
bytes of the strings. The specs determine the results of the port. Agreement
with Go still depends on the port, checked by differential tests in
`examples/urls` and `internal/diff`. Parse errors preserve a single cause.
The concrete Go error types remain outside the model. Error messages use
the Unicode tables of `strconv.Quote` (see `docs/trust.md`).

| Go | Model |
|---|---|
| `url.Parse(s)` | `Std.urlParse` (a `*url.URL`, which is an `Option URL`, and an error) |
| `u.ResolveReference(ref)`, `u.JoinPath(elem...)` | `Std.urlResolveReference`, `Std.urlJoinPath` |
| `u.String()`, `u.Redacted()` | `Std.urlString`, `Std.urlRedacted` |
| `u.Hostname()`, `u.Port()`, `u.EscapedPath()` | `Std.urlHostname`, `urlPort`, `urlEscapedPath` |
| `u.IsAbs()` | `Std.urlIsAbs` |
| `url.QueryEscape(s)`, `url.PathEscape(s)` | `Std.urlQueryEscape`, `urlPathEscape` |
| `url.QueryUnescape(s)`, `url.PathUnescape(s)` | `Std.urlQueryUnescape`, `urlPathUnescape` |
| `url.User(name)`, `url.UserPassword(name, pw)` | `Std.urlUser`, `urlUserPassword` |
| `ui.Username()`, `ui.Password()`, `ui.String()` | `Std.urlUsername`, `urlPassword`, `urlUserinfoString` |

`Go2Lean.UrlValues` models the map of string slices for Query and ParseQuery.
Translator dispatch requires exclusive writeback of both the map and its slices.
-/
import Go2Lean.Monad
import Go2Lean.Int
import Go2Lean.Str
import Go2Lean.Strings
import Go2Lean.Errors
import Go2Lean.Ptr
import Go2Lean.Path
import Go2Lean.Funcs

open Std.WP

namespace Go2Lean

/-- The user name and the password of a URL (the pointer is an `Option`).
[Go 1.24.11, net/url/url.go:408–412](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L408-L412) -/
structure Userinfo where
  username : GoString := default
  password : GoString := default
  passwordSet : Bool := false
  deriving DecidableEq, Inhabited

/-- A `url.URL`.
[Go 1.24.11, net/url/url.go:372–384](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L372-L384) -/
structure URL where
  Scheme : GoString := default
  Opaque : GoString := default
  User : Option Userinfo := none
  Host : GoString := default
  Path : GoString := default
  RawPath : GoString := default
  OmitHost : Bool := false
  ForceQuery : Bool := false
  RawQuery : GoString := default
  Fragment : GoString := default
  RawFragment : GoString := default
  deriving DecidableEq, Inhabited

instance : GoShow Userinfo := ⟨fun _ => "{}"⟩
instance : GoShow URL := ⟨fun _ => "{}"⟩

namespace Url

/-- The places where a string is escaped (`encoding` in Go). -/
inductive Mode where
  | path | pathSegment | host | zone | userPassword | queryComponent | fragment
  deriving DecidableEq

abbrev B := List UInt8

def byte (c : Char) : UInt8 := c.toNat.toUInt8

def inChars (b : UInt8) (cs : String) : Bool := cs.toList.any (fun c => byte c == b)

def isAlpha (b : UInt8) : Bool := (97 ≤ b && b ≤ 122) || (65 ≤ b && b ≤ 90)
def isDigit (b : UInt8) : Bool := 48 ≤ b && b ≤ 57
def isHex (b : UInt8) : Bool := isDigit b || (97 ≤ b && b ≤ 102) || (65 ≤ b && b ≤ 70)
def unhex (b : UInt8) : UInt8 :=
  if isDigit b then b - 48 else if 97 ≤ b && b ≤ 102 then b - 97 + 10 else b - 65 + 10
def hexUpper (n : UInt8) : UInt8 := if n < 10 then 48 + n else 55 + n

/-- Go `shouldEscape(c, mode)`.
[Go 1.24.11, net/url/url.go:104–179](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L104-L179) -/
def shouldEscape (c : UInt8) (m : Mode) : Bool :=
  if isAlpha c || isDigit c then false
  else if (m == .host || m == .zone) && inChars c "!$&'()*+,;=:[]<>\"" then false
  else if inChars c "-_.~" then false
  else if inChars c "$&+,/:;=?@" then
    match m with
    | .path => c == byte '?'
    | .pathSegment => c == byte '/' || c == byte ';' || c == byte ',' || c == byte '?'
    | .userPassword => c == byte '@' || c == byte '/' || c == byte '?' || c == byte ':'
    | .queryComponent => true
    | .fragment => false
    | _ => true
  else if m == .fragment && inChars c "!()*" then false
  else true

/-- Go `escape(s, mode)`.
[Go 1.24.11, net/url/url.go:288–342](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L288-L342) -/
def escape (s : B) (m : Mode) : B :=
  s.flatMap fun c =>
    if c == 32 && m == .queryComponent then [43]
    else if shouldEscape c m then [37, hexUpper (c >>> 4), hexUpper (c &&& 15)]
    else [c]

def quoted (s : B) : B :=
  Strconv.quote s.toArray 34 false false

def msg (s : String) : B := s.toUTF8.toList

/-- Go `unescape(s, mode)`: the bytes, or the text of the error.
[Go 1.24.11, net/url/url.go:203–274](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L203-L274) -/
def unescape (m : Mode) : B → Except B B
  | [] => .ok []
  | c :: rest =>
    if c == byte '%' then
      match rest with
      | h1 :: h2 :: tl =>
        if isHex h1 && isHex h2 then
          let v := unhex h1 <<< 4 ||| unhex h2
          let tok := [c, h1, h2]
          if m == .host && unhex h1 < 8 && tok != [37, 50, 53] then
            .error (msg "invalid URL escape " ++ quoted tok)
          else if m == .zone && tok != [37, 50, 53] && v != 32 && shouldEscape v .host then
            .error (msg "invalid URL escape " ++ quoted tok)
          else
            match unescape m tl with
            | .ok r => .ok (v :: r)
            | .error e => .error e
        else .error (msg "invalid URL escape " ++ quoted (c :: h1 :: h2 :: []))
      | _ => .error (msg "invalid URL escape " ++ quoted (c :: rest.take 2))
    else if c == byte '+' then
      match unescape m rest with
      | .ok r => .ok ((if m == .queryComponent then 32 else 43) :: r)
      | .error e => .error e
    else if (m == .host || m == .zone) && c < 128 && shouldEscape c m then
      .error (msg "invalid character " ++ quoted [c] ++ msg " in host name")
    else
      match unescape m rest with
      | .ok r => .ok (c :: r)
      | .error e => .error e

def indexOf (b : UInt8) (s : B) : Option Nat := s.findIdx? (· == b)

def lastIndexOf (b : UInt8) (s : B) : Option Nat :=
  (s.zipIdx.filter (fun p => p.1 == b)).getLast?.map (·.2)

/-- Go `strings.Cut(s, sep)` for one byte. -/
def cut (b : UInt8) (s : B) : B × B × Bool :=
  match indexOf b s with
  | some i => (s.take i, s.drop (i + 1), true)
  | none => (s, [], false)

def hasPrefix (p s : B) : Bool := s.take p.length == p

def validOptionalPort (p : B) : Bool :=
  match p with
  | [] => true
  | c :: rest => c == byte ':' && rest.all isDigit

def validUserinfo (s : B) : Bool :=
  s.all fun c => isAlpha c || isDigit c || inChars c "-._:~!$&'()*+,;=%@"

/-- Go `getScheme`: the scheme and the rest, or an error. -/
def getScheme (s : B) : Except B (B × B) :=
  let rec go : Nat → B → Except B (B × B)
    | _, [] => .ok ([], s)
    | i, c :: rest =>
      if isAlpha c then go (i + 1) rest
      else if isDigit c || c == byte '+' || c == byte '-' || c == byte '.' then
        if i == 0 then .ok ([], s) else go (i + 1) rest
      else if c == byte ':' then
        if i == 0 then .error (msg "missing protocol scheme") else .ok (s.take i, s.drop (i + 1))
      else .ok ([], s)
  go 0 s

/-- Go `parseHost`.
[Go 1.24.11, net/url/url.go:626–694](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L626-L694) -/
def parseHost (host : B) : Except B B :=
  let checked : Except B B → Except B B := id
  if hasPrefix [byte '['] host then
    match lastIndexOf (byte ']') host with
    | none => .error (msg "missing ']' in host")
    | some i =>
      let colonPort := host.drop (i + 1)
      if !validOptionalPort colonPort then
        .error (msg "invalid port " ++ quoted colonPort ++ msg " after host")
      else
        let head := host.take i
        let zone := (List.range (head.length)).find? (fun j => (head.drop j).take 3 == [37, 50, 53])
        match zone with
        | some z =>
          match unescape .host (host.take z), unescape .zone (host.drop z |>.take (i - z)), unescape .host (host.drop i) with
          | .ok a, .ok b, .ok c => .ok (a ++ b ++ c)
          | .error e, _, _ => .error e
          | _, .error e, _ => .error e
          | _, _, .error e => .error e
        | none => checked (unescape .host host)
  else
    match lastIndexOf (byte ':') host with
    | some i =>
      let colonPort := host.drop i
      if !validOptionalPort colonPort then
        .error (msg "invalid port " ++ quoted colonPort ++ msg " after host")
      else unescape .host host
    | none => unescape .host host

/-- Go `parseAuthority`.
[Go 1.24.11, net/url/url.go:589–622](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L589-L622) -/
def parseAuthority (authority : B) : Except B (Option Userinfo × B) :=
  match lastIndexOf (byte '@') authority with
  | none =>
    match parseHost authority with
    | .ok h => .ok (none, h)
    | .error e => .error e
  | some i =>
    match parseHost (authority.drop (i + 1)) with
    | .error e => .error e
    | .ok h =>
      let ui := authority.take i
      if !validUserinfo ui then .error (msg "net/url: invalid userinfo")
      else if !(ui.contains (byte ':')) then
        match unescape .userPassword ui with
        | .error e => .error e
        | .ok u => .ok (some ⟨GoString.ofBytes u, default, false⟩, h)
      else
        let (u, p, _) := cut (byte ':') ui
        match unescape .userPassword u, unescape .userPassword p with
        | .ok u', .ok p' => .ok (some ⟨GoString.ofBytes u', GoString.ofBytes p', true⟩, h)
        | .error e, _ => .error e
        | _, .error e => .error e

/-- Go `url.setPath`: `Path` and `RawPath`. -/
def setPath (p : B) : Except B (B × B) :=
  match unescape .path p with
  | .error e => .error e
  | .ok path => .ok (path, if p == escape path .path then [] else p)

def lower (b : UInt8) : UInt8 := if 65 ≤ b && b ≤ 90 then b + 32 else b

/-- Go `parse(rawURL, false)`.
[Go 1.24.11, net/url/url.go:509–587](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L509-L587) -/
def parse (raw : B) : Except B URL :=
  if raw.any (fun c => c < 32 || c == 127) then .error (msg "net/url: invalid control character in URL")
  else if raw == [byte '*'] then .ok { Path := GoString.ofBytes [byte '*'] }
  else
    match getScheme raw with
    | .error e => .error e
    | .ok (scheme, rest0) =>
      let scheme := scheme.map lower
      let (rest1, rawQuery, forceQuery) :=
        if rest0.getLast? == some (byte '?') && rest0.count (byte '?') == 1 then
          (rest0.dropLast, ([] : B), true)
        else
          let (a, b, _) := cut (byte '?') rest0
          (a, b, false)
      let u : URL := { Scheme := GoString.ofBytes scheme, RawQuery := GoString.ofBytes rawQuery, ForceQuery := forceQuery }
      if !hasPrefix [byte '/'] rest1 && scheme != [] then
        .ok { u with Opaque := GoString.ofBytes rest1 }
      else if !hasPrefix [byte '/'] rest1 && (cut (byte '/') rest1).1.contains (byte ':') then
        .error (msg "first path segment in URL cannot contain colon")
      else
        let auth : Except B (URL × B) :=
          if (scheme != [] || !hasPrefix (msg "///") rest1) && hasPrefix (msg "//") rest1 then
            let a := rest1.drop 2
            let (authority, rest2) :=
              match indexOf (byte '/') a with
              | some i => (a.take i, a.drop i)
              | none => (a, [])
            match parseAuthority authority with
            | .error e => .error e
            | .ok (user, host) => .ok ({ u with User := user, Host := GoString.ofBytes host }, rest2)
          else if scheme != [] && hasPrefix [byte '/'] rest1 then .ok ({ u with OmitHost := true }, rest1)
          else .ok (u, rest1)
        match auth with
        | .error e => .error e
        | .ok (u, rest) =>
          match setPath rest with
          | .error e => .error e
          | .ok (path, rawPath) => .ok { u with Path := GoString.ofBytes path, RawPath := GoString.ofBytes rawPath }

/-- [Go 1.24.11, net/url/url.go:32–33](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L32-L33).
A parse failure wraps one non-nil leaf error. Keep its own message
separately from the operation and the quoted input. -/
def urlError (u : B) (e : B) : Err :=
  .wrap (GoString.ofBytes (msg "parse " ++ quoted u ++ msg ": " ++ e))
    (some (.new none (GoString.ofBytes e)))

theorem urlError_unwrap (u e : B) :
    errorsUnwrap (some (urlError u e)) = some (.new none (GoString.ofBytes e)) ∧
    errorsUnwrap (errorsUnwrap (some (urlError u e))) = none :=
  ⟨rfl, rfl⟩

/-- Go `url.Parse(rawURL)`. -/
def parseURL (raw : GoString) : Except Err URL :=
  let (u, frag, _) := cut (byte '#') raw.data.toList
  match parse u with
  | .error e => .error (urlError u e)
  | .ok url =>
    if frag == [] then .ok url
    else
      match unescape .fragment frag with
      | .error e => .error (urlError raw.data.toList e)
      | .ok f =>
        .ok { url with Fragment := GoString.ofBytes f,
                       RawFragment := if frag == escape f .fragment then default else GoString.ofBytes frag }

/-- Failure before the fragment quotes the prefix. A fragment failure
quotes the entire input. Either way the cause can be unwrapped once. -/
theorem parseURL_failure (s : GoString) (e : Err) (h : parseURL s = .error e) :
    ∃ u cause, (u = (cut (byte '#') s.data.toList).1 ∨ u = s.data.toList) ∧
      e = urlError u cause ∧
      errorsUnwrap (some e) = some (.new none (GoString.ofBytes cause)) ∧
      errorsUnwrap (errorsUnwrap (some e)) = none := by
  unfold parseURL at h
  generalize cut (byte '#') s.data.toList = c at *
  rcases c with ⟨u, frag, b⟩
  simp only at h
  split at h
  · rename_i cause _
    cases h
    exact ⟨u, cause, Or.inl rfl, rfl, urlError_unwrap _ _⟩
  · split at h
    · cases h
    · split at h
      · rename_i cause _
        cases h
        exact ⟨s.data.toList, cause, Or.inr rfl, rfl, urlError_unwrap _ _⟩
      · cases h

def validEncoded (s : B) (m : Mode) : Bool :=
  s.all fun c => if inChars c "!$&'()*+,;=:@[]%" then true else !shouldEscape c m

/-- Go `u.EscapedPath()`. -/
def escapedPath (u : URL) : B :=
  let rp := u.RawPath.data.toList
  let p := u.Path.data.toList
  if rp != [] && validEncoded rp .path && (match unescape .path rp with | .ok q => q == p | .error _ => false) then rp
  else if p == [byte '*'] then p
  else escape p .path

/-- Go `u.EscapedFragment()`. -/
def escapedFragment (u : URL) : B :=
  let rf := u.RawFragment.data.toList
  let f := u.Fragment.data.toList
  if rf != [] && validEncoded rf .fragment && (match unescape .fragment rf with | .ok q => q == f | .error _ => false) then rf
  else escape f .fragment

def userinfoString (ui : Userinfo) : B :=
  escape ui.username.data.toList .userPassword ++
    (if ui.passwordSet then byte ':' :: escape ui.password.data.toList .userPassword else [])

/-- Go `u.String()`. -/
def toBytes (u : URL) : B :=
  let scheme := u.Scheme.data.toList
  let host := u.Host.data.toList
  let a : B := if scheme != [] then scheme ++ [byte ':'] else []
  let rest : B :=
    if u.Opaque.data.toList != [] then u.Opaque.data.toList
    else
      let auth : B :=
        if scheme != [] || host != [] || u.User.isSome then
          if u.OmitHost && host == [] && u.User.isNone then []
          else
            (if host != [] || u.Path.data.toList != [] || u.User.isSome then msg "//" else []) ++
            (match u.User with | some ui => userinfoString ui ++ [byte '@'] | none => []) ++
            (if host != [] then escape host .host else [])
        else []
      let path := escapedPath u
      let slash : B := if path != [] && path.head? != some (byte '/') && host != [] then [byte '/'] else []
      let dot : B := if a ++ auth ++ slash == [] && (cut (byte '/') path).1.contains (byte ':') then msg "./" else []
      auth ++ slash ++ dot ++ path
  let q : B := if u.ForceQuery || u.RawQuery.data.toList != [] then byte '?' :: u.RawQuery.data.toList else []
  let fr : B := if u.Fragment.data.toList != [] then byte '#' :: escapedFragment u else []
  a ++ rest ++ q ++ fr

/-- Go `splitHostPort`.
[Go 1.24.11, net/url/url.go:1221–1234](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L1221-L1234) -/
def splitHostPort (hp : B) : B × B :=
  let (host, port) :=
    match lastIndexOf (byte ':') hp with
    | some c => if validOptionalPort (hp.drop c) then (hp.take c, hp.drop (c + 1)) else (hp, [])
    | none => (hp, [])
  if hasPrefix [byte '['] host && host.getLast? == some (byte ']') then (host.drop 1 |>.dropLast, port)
  else (host, port)

/-- Mask a present password, including an explicitly empty one, before rendering. -/
def redacted (u : URL) : URL :=
  match u.User with
  | some ui =>
    if ui.passwordSet then
      { u with User := some { ui with password := GoString.ofBytes (msg "xxxxx") } }
    else u
  | none => u

/-- Remove dot segments on escaped bytes. Keep empty segments because
`ResolveReference` preserves repeated slashes, unlike `JoinPath`.
[Go 1.24.11, net/url/url.go:1047–1109](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L1047-L1109) -/
def resolvePath (base ref : B) : B :=
  let full := if ref.isEmpty then base else if ref.head? == some Path.slash then ref
    else base.take (((lastIndexOf Path.slash base).map (· + 1)).getD 0) ++ ref
  if full.isEmpty then [] else
  let parts := Path.segs full
  let rev := parts.foldl (fun (acc : List B) part =>
    if part == [Path.dot] then (if acc.isEmpty then [[]] else acc)
    else if part == [Path.dot, Path.dot] then acc.drop 1
    else part :: acc) []
  let last := parts.getLast?.getD []
  let body := List.intercalate [Path.slash] rev.reverse ++
    (if last == [Path.dot] || last == [Path.dot, Path.dot] then [Path.slash] else [])
  if body.head? == some Path.slash then body else Path.slash :: body

/-- Both methods ignore a setPath error, leaving the original path intact. -/
def withPath (u : URL) (p : B) : URL :=
  match setPath p with
  | .error _ => u
  | .ok (path, raw) => { u with Path := GoString.ofBytes path, RawPath := GoString.ofBytes raw }

/-- Resolve a reference against a base, inheriting only the components
selected by Go. A reference with its own scheme never reads the base.
[Go 1.24.11, net/url/url.go:1134–1171](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L1134-L1171) -/
def resolveReference (base ref : URL) : URL :=
  let u := if ref.Scheme.size == 0 then { ref with Scheme := base.Scheme } else ref
  if ref.Scheme.size != 0 || ref.Host.size != 0 || ref.User.isSome then
    withPath u (resolvePath (escapedPath ref) [])
  else if ref.Opaque.size != 0 then { u with User := none, Host := default, Path := default }
  else
    let u := if ref.Path.size == 0 && !ref.ForceQuery && ref.RawQuery.size == 0 then
        let q := { u with RawQuery := base.RawQuery }
        if ref.Fragment.size == 0 then
          { q with Fragment := base.Fragment, RawFragment := base.RawFragment }
        else q
      else u
    if ref.Path.size == 0 && base.Opaque.size != 0 then
      { u with Opaque := base.Opaque, User := none, Host := default, Path := default }
    else withPath { u with Host := base.Host, User := base.User }
      (resolvePath (escapedPath base) (escapedPath ref))

/-- Join escaped elements after temporarily rooting relative paths, so
leading parent segments cannot escape the root. Restore a trailing slash.
[Go 1.24.11, net/url/url.go:1259–1278](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L1259-L1278) -/
def joinPath (u : URL) (elem : Slice GoString) : URL :=
  let base := escapedPath u
  let rooted := base.head? == some Path.slash
  let parts := (if rooted then base else Path.slash :: base) :: elem.data.toList.map (·.data.toList)
  let clean := Path.cleanBytes (List.intercalate [Path.slash] parts)
  let p := if rooted then clean else clean.drop 1
  let trailing := (parts.getLast?.getD []).getLast? == some Path.slash
  withPath u (if trailing && p.getLast? != some Path.slash then p ++ [Path.slash] else p)

/-- A repeated element takes one slot in the slice but contributes its
full length every time. Count all separators and allow a leading and a
trailing slash. Re-escaping a decoded path in setPath can triple its size.
[Go 1.24.11, net/url/url.go:1259–1278](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L1259-L1278) -/
def joinPathBound (baseLen count total : Nat) : Nat :=
  3 * (baseLen + count + total + 2)

def joinPathSize (u : URL) (elem : Slice GoString) : Nat :=
  joinPathBound (escapedPath u).length elem.size (Strings.sizes elem.data.toList)

/-- An escaped byte contributes at most one percent sign and two hex digits. -/
theorem escape_length_le (s : B) (m : Mode) : (escape s m).length ≤ 3 * s.length := by
  unfold escape
  induction s with
  | nil => simp
  | cons c xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    split <;> repeat' first | split | (simp only [List.length_cons, List.length_nil]; omega)

/-- Each decoded byte consumes at least one input byte. -/
theorem unescape_length_le (m : Mode) (s r : B) (h : unescape m s = .ok r) :
    r.length ≤ s.length := by
  fun_induction unescape m s generalizing r <;>
    simp_all only [Except.ok.injEq, reduceCtorEq, List.length_cons]
  all_goals grind

private theorem scheme_suffix (s t scheme rest : B) (i : Nat)
    (h : getScheme.go s i t = .ok (scheme, rest)) : rest.length ≤ s.length := by
  induction t generalizing i with
  | nil => simp [getScheme.go] at h; rw [← h.2]; exact Nat.le_refl _
  | cons c t ih =>
    rw [getScheme.go] at h
    repeat' first | split at h | (exact ih _ h) | (cases h <;> simp)

private theorem cut_prefix (b : UInt8) (s : B) : (cut b s).1.length ≤ s.length := by
  unfold cut
  split <;> simp <;> omega

private theorem ofBytes_size_le (s : B) : (GoString.ofBytes s).size ≤ s.length := by
  unfold GoString.ofBytes
  split
  · simp [GoString.size]
  · exact Nat.zero_le _

private theorem setPath_lengths (s p rp : B) (h : setPath s = .ok (p, rp)) :
    p.length ≤ s.length ∧ rp.length ≤ s.length := by
  unfold setPath at h
  split at h
  · cases h
  · rename_i path he
    cases h
    exact ⟨unescape_length_le _ _ _ he, by split <;> simp⟩

private theorem parse_lengths (s : B) (u : URL) (h : parse s = .ok u) :
    u.Path.size ≤ s.length ∧ u.RawPath.size ≤ s.length := by
  unfold parse at h
  split at h
  · cases h
  split at h
  · rename_i hs
    simp only [beq_iff_eq] at hs
    cases h
    rw [hs]
    decide
  split at h
  · cases h
  rename_i scheme rest0 hscheme
  have h₀ := scheme_suffix s s scheme rest0 0 hscheme
  generalize hq : (if rest0.getLast? == some (byte '?') && rest0.count (byte '?') == 1 then
          (rest0.dropLast, ([] : B), true)
        else
          let (a, b, _) := cut (byte '?') rest0
          (a, b, false)) = q at h
  rcases q with ⟨rest1, query, force⟩
  have h₁ : rest1.length ≤ s.length := by
    split at hq
    · cases hq; rw [List.length_dropLast]; omega
    · simp only at hq
      cases hq
      exact Nat.le_trans (cut_prefix _ _) h₀
  simp only at h
  split at h
  · cases h; exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  split at h
  · cases h
  split at h
  · cases h
  rename_i base rest ha
  have hrest : rest.length ≤ s.length := by
    split at ha
    · split at ha
      · cases ha
      · cases ha
        split <;> simp only [List.length_drop, List.length_nil] <;> omega
    · split at ha <;> cases ha <;> exact h₁
  split at h
  · cases h
  rename_i p rp hp
  cases h
  have ⟨a, b⟩ := setPath_lengths _ _ _ hp
  exact ⟨Nat.le_trans (ofBytes_size_le p) (Nat.le_trans a hrest),
    Nat.le_trans (ofBytes_size_le rp) (Nat.le_trans b hrest)⟩

/-- For a URL literal account for both possible sources of EscapedPath.
A valid RawPath can be longer than the decoded path. -/
theorem escapedPath_length_le (u : URL) :
    (escapedPath u).length ≤ max u.RawPath.size (3 * u.Path.size) := by
  unfold escapedPath
  have h := escape_length_le u.Path.data.toList .path
  simp only [GoString.size, Array.length_toList] at *
  repeat' first | split | (simp only [Array.length_toList]; omega) | omega

/-- Removing the scheme, authority, query and fragment only shortens
the path. A successful percent decoding cannot increase its length. -/
theorem parseURL_path_lengths (s : GoString) (u : URL) (h : parseURL s = .ok u) :
    u.Path.size ≤ s.size ∧ u.RawPath.size ≤ s.size := by
  have ht := cut_prefix (byte '#') s.data.toList
  unfold parseURL at h
  generalize cut (byte '#') s.data.toList = c at *
  rcases c with ⟨raw, frag, b⟩
  simp only [Array.length_toList] at ht h
  split at h
  · cases h
  rename_i v hv
  have ⟨hp, hr⟩ := parse_lengths raw v hv
  have hl : v.Path.size ≤ s.size ∧ v.RawPath.size ≤ s.size :=
    ⟨Nat.le_trans hp ht, Nat.le_trans hr ht⟩
  split at h
  · cases h; exact hl
  · split at h
    · cases h
    · cases h; exact hl

/-- A successful parse bounds the escaped path by three times the input size. -/
theorem parseURL_escapedPath_length_le (s : GoString) (u : URL) (h : parseURL s = .ok u) :
    (escapedPath u).length ≤ 3 * s.size := by
  have := parseURL_path_lengths s u h
  have := escapedPath_length_le u
  omega

/-- Bound JoinPath for a constructed URL without evaluating the escape loop. -/
theorem joinPathSize_le (u : URL) (elem : Slice GoString) :
    joinPathSize u elem ≤ 3 * (max u.RawPath.size (3 * u.Path.size) + elem.size +
      Strings.sizes elem.data.toList + 2) := by
  unfold joinPathSize joinPathBound
  have := escapedPath_length_le u
  omega

/-- For a parsed URL, only the original input length and the path elements
are needed to discharge the JoinPath size condition. -/
theorem joinPathSize_le_of_parseURL (s : GoString) (u : URL) (elem : Slice GoString)
    (h : parseURL s = .ok u) :
    joinPathSize u elem ≤ 3 * (3 * s.size + elem.size + Strings.sizes elem.data.toList + 2) := by
  unfold joinPathSize joinPathBound
  have := parseURL_escapedPath_length_le s u h
  omega

/-- For extreme lengths the initial append, path.Join or re-escaping
can panic. Retain the full inputs and the possibility of a panic. -/
opaque extremeJoinPath : URL → Slice GoString → GoM (Option URL) :=
  fun a0 a1 => placeholderOn "extremeJoinPath" (a0, a1) fun _ => .ok none

@[spec] theorem extremeJoinPath_spec (u : URL) (elem : Slice GoString) :
    ⦃ True ⦄ extremeJoinPath u elem ⦃ fun _ => True; fun _ => True ⦄ :=
  GoM.triple_true _

end Url

namespace Std

/-- Go `url.Parse(rawURL)`.
[Go 1.24.11, net/url/url.go:476–490](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L476-L490) -/
def urlParse (s : GoString) : GoM (Option URL × Option Err) :=
  match Url.parseURL s with
  | .ok u => pure (some u, none)
  | .error e => pure (none, some e)

/-- The exact parsed fields or full error, in addition to the shape
property used for automatic verification. -/
theorem urlParse_eq (s : GoString) :
    urlParse s = .ok (match Url.parseURL s with
      | .ok u => (some u, none)
      | .error e => (none, some e)) := by
  unfold urlParse
  cases Url.parseURL s <;> rfl

@[spec] theorem urlParse_spec (s : GoString) :
    ⦃ True ⦄ urlParse s ⦃ fun (u, e) =>
      (u = none ↔ e ≠ none) ∧ (u ≠ none ↔ e = none) ∧
      (Url.escapedPath (u.getD default)).length ≤ 3 * s.size ⦄ := by
  refine Std.triple_of fun _ => ?_
  rw [urlParse_eq]
  cases h : Url.parseURL s with
  | ok u =>
    exact ⟨_, rfl, by simp, by simp, Url.parseURL_escapedPath_length_le s u h⟩
  | error e =>
    exact ⟨_, rfl, by simp, by simp, Nat.zero_le _⟩

/-- Go `u.String()`.
[Go 1.24.11, net/url/url.go:852–919](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L852-L919) -/
def urlString (u : URL) : GoM GoString := pure (GoString.ofBytes (Url.toBytes u))

@[spec] theorem urlString_spec (u : URL) :
    ⦃ True ⦄ urlString u ⦃ fun r => r = GoString.ofBytes (Url.toBytes u) ⦄ := by
  vcgen [urlString]

/-- Go `u.Redacted()` returns the empty string for a nil receiver.
[Go 1.24.11, net/url/url.go:923–933](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L923-L933) -/
def urlRedacted (u : Option URL) : GoM GoString :=
  match u with
  | none => pure default
  | some v => urlString (Url.redacted v)

@[spec] theorem urlRedacted_spec (u : Option URL) :
    ⦃ True ⦄ urlRedacted u ⦃ fun r => r = match u with
      | none => default
      | some v => GoString.ofBytes (Url.toBytes (Url.redacted v)) ⦄ := by
  cases u <;> vcgen [urlRedacted] <;> assumption

/-- If only the password changes, the redacted URL stays the same. -/
theorem urlRedacted_password (u : URL) (name p q : GoString) :
    urlRedacted (some { u with User := some ⟨name, p, true⟩ }) =
    urlRedacted (some { u with User := some ⟨name, q, true⟩ }) := by
  rfl

/-- Go `u.EscapedPath()`.
[Go 1.24.11, net/url/url.go:741–752](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L741-L752) -/
def urlEscapedPath (u : URL) : GoM GoString := pure (GoString.ofBytes (Url.escapedPath u))

@[spec] theorem urlEscapedPath_spec (u : URL) :
    ⦃ True ⦄ urlEscapedPath u ⦃ fun r => r = GoString.ofBytes (Url.escapedPath u) ⦄ := by
  vcgen [urlEscapedPath]

/-- Go `u.Hostname()`.
[Go 1.24.11, net/url/url.go:1205–1208](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L1205-L1208) -/
def urlHostname (u : URL) : GoM GoString := pure (GoString.ofBytes (Url.splitHostPort u.Host.data.toList).1)

/-- Go `u.Port()`.
[Go 1.24.11, net/url/url.go:1213–1216](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L1213-L1216) -/
def urlPort (u : URL) : GoM GoString := pure (GoString.ofBytes (Url.splitHostPort u.Host.data.toList).2)

@[spec] theorem urlHostname_spec (u : URL) :
    ⦃ True ⦄ urlHostname u ⦃ fun r => r = GoString.ofBytes (Url.splitHostPort u.Host.data.toList).1 ⦄ := by
  vcgen [urlHostname]

@[spec] theorem urlPort_spec (u : URL) :
    ⦃ True ⦄ urlPort u ⦃ fun r => r = GoString.ofBytes (Url.splitHostPort u.Host.data.toList).2 ⦄ := by
  vcgen [urlPort]

/-- Go `u.IsAbs()`: the scheme is not empty.
[Go 1.24.11, net/url/url.go:1113–1115](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L1113-L1115) -/
def urlIsAbs (u : URL) : GoM Bool := pure (u.Scheme.data.size != 0)

@[spec] theorem urlIsAbs_spec (u : URL) :
    ⦃ True ⦄ urlIsAbs u ⦃ fun r => (r = true ↔ u.Scheme.data.size ≠ 0) ⦄ := by
  vcgen [urlIsAbs]
  simp

/-- Go `url.QueryEscape(s)`.
[Go 1.24.11, net/url/url.go:278–280](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L278-L280) -/
def urlQueryEscape (s : GoString) : GoM GoString := pure (GoString.ofBytes (Url.escape s.data.toList .queryComponent))

/-- Go `url.PathEscape(s)`.
[Go 1.24.11, net/url/url.go:284–286](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L284-L286) -/
def urlPathEscape (s : GoString) : GoM GoString := pure (GoString.ofBytes (Url.escape s.data.toList .pathSegment))

@[spec] theorem urlQueryEscape_spec (s : GoString) :
    ⦃ True ⦄ urlQueryEscape s ⦃ fun r => r = GoString.ofBytes (Url.escape s.data.toList .queryComponent) ⦄ := by
  vcgen [urlQueryEscape]

@[spec] theorem urlPathEscape_spec (s : GoString) :
    ⦃ True ⦄ urlPathEscape s ⦃ fun r => r = GoString.ofBytes (Url.escape s.data.toList .pathSegment) ⦄ := by
  vcgen [urlPathEscape]

/-- Go `url.QueryUnescape(s)`.
[Go 1.24.11, net/url/url.go:186–188](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L186-L188) -/
def urlQueryUnescape (s : GoString) : GoM (GoString × Option Err) :=
  match Url.unescape .queryComponent s.data.toList with
  | .ok r => pure (GoString.ofBytes r, none)
  | .error e => pure (default, some (.new none (GoString.ofBytes e)))

/-- Go `url.PathUnescape(s)`.
[Go 1.24.11, net/url/url.go:197–199](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L197-L199) -/
def urlPathUnescape (s : GoString) : GoM (GoString × Option Err) :=
  match Url.unescape .pathSegment s.data.toList with
  | .ok r => pure (GoString.ofBytes r, none)
  | .error e => pure (default, some (.new none (GoString.ofBytes e)))

theorem urlQueryUnescape_eq (s : GoString) :
    urlQueryUnescape s = .ok (match Url.unescape .queryComponent s.data.toList with
      | .ok bs => (GoString.ofBytes bs, none)
      | .error msg => (default, some (.new none (GoString.ofBytes msg)))) := by
  unfold urlQueryUnescape
  cases Url.unescape .queryComponent s.data.toList <;> rfl

@[spec] theorem urlQueryUnescape_spec (s : GoString) :
    ⦃ True ⦄ urlQueryUnescape s ⦃ fun (r, e) => (e = none ∨ r = default) ⦄ := by
  vcgen [urlQueryUnescape]
  all_goals simp

theorem urlPathUnescape_eq (s : GoString) :
    urlPathUnescape s = .ok (match Url.unescape .pathSegment s.data.toList with
      | .ok bs => (GoString.ofBytes bs, none)
      | .error msg => (default, some (.new none (GoString.ofBytes msg)))) := by
  unfold urlPathUnescape
  cases Url.unescape .pathSegment s.data.toList <;> rfl

@[spec] theorem urlPathUnescape_spec (s : GoString) :
    ⦃ True ⦄ urlPathUnescape s ⦃ fun (r, e) => (e = none ∨ r = default) ⦄ := by
  vcgen [urlPathUnescape]
  all_goals simp

/-- Go `url.User(name)`.
[Go 1.24.11, net/url/url.go:388–390](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L388-L390) -/
def urlUser (name : GoString) : GoM (Option Userinfo) := pure (some ⟨name, default, false⟩)

/-- Go `url.UserPassword(name, password)`.
[Go 1.24.11, net/url/url.go:400–402](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L400-L402) -/
def urlUserPassword (name password : GoString) : GoM (Option Userinfo) := pure (some ⟨name, password, true⟩)

@[spec] theorem urlUser_spec (name : GoString) :
    ⦃ True ⦄ urlUser name ⦃ fun r => r = some ⟨name, default, false⟩ ⦄ := by
  vcgen [urlUser]

@[spec] theorem urlUserPassword_spec (name password : GoString) :
    ⦃ True ⦄ urlUserPassword name password ⦃ fun r => r = some ⟨name, password, true⟩ ⦄ := by
  vcgen [urlUserPassword]

/-- Go `ui.Username()`: "" for a nil `*Userinfo`.
[Go 1.24.11, net/url/url.go:415–420](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L415-L420) -/
def urlUsername (ui : Option Userinfo) : GoM GoString := pure ((ui.map (·.username)).getD default)

/-- Go `ui.Password()`: ("", false) for a nil `*Userinfo`.
[Go 1.24.11, net/url/url.go:423–428](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L423-L428) -/
def urlPassword (ui : Option Userinfo) : GoM (GoString × Bool) :=
  pure (match ui with | some u => (u.password, u.passwordSet) | none => (default, false))

/-- Go `ui.String()` returns the empty string for a nil receiver.
[Go 1.24.11, net/url/url.go:432–441](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L432-L441) -/
def urlUserinfoString (ui : Option Userinfo) : GoM GoString :=
  pure (match ui with
    | some u => GoString.ofBytes (Url.userinfoString u)
    | none => default)

@[spec] theorem urlUsername_spec (ui : Option Userinfo) :
    ⦃ True ⦄ urlUsername ui ⦃ fun r => (ui = none → r = default) ∧ ∀ u, ui = some u → r = u.username ⦄ := by
  vcgen [urlUsername]
  all_goals (intros; simp_all)

@[spec] theorem urlPassword_spec (ui : Option Userinfo) :
    ⦃ True ⦄ urlPassword ui ⦃ fun (p, ok) => (ui = none → p = default ∧ ok = false) ∧
      ∀ u, ui = some u → p = u.password ∧ ok = u.passwordSet ⦄ := by
  vcgen [urlPassword]
  all_goals (intros; simp_all)

@[spec] theorem urlUserinfoString_spec (ui : Option Userinfo) :
    ⦃ True ⦄ urlUserinfoString ui ⦃ fun r => r = match ui with
      | some u => GoString.ofBytes (Url.userinfoString u)
      | none => default ⦄ := by
  cases ui <;> vcgen [urlUserinfoString]

/-- Go `u.ResolveReference(ref)`. A nil receiver panics only when the
reference must inherit its scheme.
[Go 1.24.11, net/url/url.go:1134–1171](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L1134-L1171) -/
def urlResolveReference (u ref : Option URL) : GoM (Option URL) :=
  match ref with
  | none => throw (.panic "invalid memory address or nil pointer dereference")
  | some r =>
    if u = none ∧ r.Scheme.size = 0 then
      throw (.panic "invalid memory address or nil pointer dereference")
    else pure (some (Url.resolveReference (u.getD default) r))

@[spec] theorem urlResolveReference_spec (u ref : Option URL) :
    ⦃ ref ≠ none ∧ (u ≠ none ∨ (ref.getD default).Scheme.size ≠ 0) ⦄ urlResolveReference u ref
    ⦃ fun r => r = some (Url.resolveReference (u.getD default) (ref.getD default)) ⦄ := by
  cases ref <;> vcgen [urlResolveReference] <;> simp_all

/-- Go `u.JoinPath(elem...)`, with a copied URL as the result.
[Go 1.24.11, net/url/url.go:1259–1278](https://github.com/golang/go/blob/go1.24.11/src/net/url/url.go#L1259-L1278) -/
def urlJoinPath (u : Option URL) (elem : Slice GoString) : GoM (Option URL) :=
  match u with
  | none => throw (.panic "invalid memory address or nil pointer dereference")
  | some v =>
    if Url.joinPathSize v elem < 2^63 then pure (some (Url.joinPath v elem))
    else Url.extremeJoinPath v elem

theorem urlJoinPath_extreme (u : URL) (elem : Slice GoString) (h : 2^63 ≤ Url.joinPathSize u elem) :
    urlJoinPath (some u) elem = Url.extremeJoinPath u elem := by
  simp [urlJoinPath, Nat.not_lt.mpr h]

@[spec] theorem urlJoinPath_spec (u : Option URL) (elem : Slice GoString) :
    ⦃ u ≠ none ∧ Url.joinPathSize (u.getD default) elem < 2^63 ⦄ urlJoinPath u elem
    ⦃ fun r => r = some (Url.joinPath (u.getD default) elem) ⦄ := by
  cases u <;> vcgen [urlJoinPath] <;> simp_all

end Std

end Go2Lean
