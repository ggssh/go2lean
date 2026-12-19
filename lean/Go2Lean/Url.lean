/-
Models of `net/url` (issue #70): `url.Parse`, `URL.String`, `URL.Redacted`, `URL.Hostname`,
`URL.Port`, `URL.EscapedPath`, `Userinfo`, `url.QueryEscape`,
`url.QueryUnescape`, `url.PathEscape` and `url.PathUnescape`.

The models are a port of the algorithms of Go 1.24 (`net/url/url.go`) on the
bytes of the strings, so the compiled model gives what Go gives, and the
differential test checks it on many inputs (`examples/urls`). The functions are
trusted: the proofs are shallow (see `docs/trust.md`). The text of an error
puts `quoteText` in place of `strconv.Quote`, as the `strconv` errors do.

| Go | Model |
|---|---|
| `url.Parse(s)` | `Std.urlParse` (a `*url.URL`, which is an `Option URL`, and an error) |
| `u.String()`, `u.Redacted()` | `Std.urlString`, `Std.urlRedacted` |
| `u.Hostname()`, `u.Port()`, `u.EscapedPath()` | `Std.urlHostname`, `urlPort`, `urlEscapedPath` |
| `u.IsAbs()`, `u.RequestURI()` | `Std.urlIsAbs`, `urlRequestURI` |
| `url.QueryEscape(s)`, `url.PathEscape(s)` | `Std.urlQueryEscape`, `urlPathEscape` |
| `url.QueryUnescape(s)`, `url.PathUnescape(s)` | `Std.urlQueryUnescape`, `urlPathUnescape` |
| `url.User(name)`, `url.UserPassword(name, pw)` | `Std.urlUser`, `urlUserPassword` |
| `ui.Username()`, `ui.Password()`, `ui.String()` | `Std.urlUsername`, `urlPassword`, `urlUserinfoString` |

`url.Values` (`u.Query()`, `url.ParseQuery`) is not modelled: it is a
`map[string][]string`, a map of slices, which the translator rejects.
-/
import Go2Lean.Monad
import Go2Lean.Int
import Go2Lean.Str
import Go2Lean.Strings
import Go2Lean.Errors
import Go2Lean.Ptr

open Std.WP

namespace Go2Lean

/-- The user name and the password of a URL (`*url.Userinfo`; the pointer is an `Option`). -/
structure Userinfo where
  username : GoString := default
  password : GoString := default
  passwordSet : Bool := false
  deriving DecidableEq, Inhabited

/-- A `url.URL`. -/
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

/-- Go `shouldEscape(c, mode)`. -/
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

/-- Go `escape(s, mode)`. -/
def escape (s : B) (m : Mode) : B :=
  s.flatMap fun c =>
    if c == 32 && m == .queryComponent then [43]
    else if shouldEscape c m then [37, hexUpper (c >>> 4), hexUpper (c &&& 15)]
    else [c]

def quoted (s : B) : B :=
  (GoString.append (GoString.ofString "\"") (GoString.append (quoteText (GoString.ofBytes s)) (GoString.ofString "\""))).data.toList

def msg (s : String) : B := s.toUTF8.toList

/-- Go `unescape(s, mode)`: the bytes, or the text of the error. -/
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

/-- Go `parseHost`. -/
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

/-- Go `parseAuthority`. -/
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

/-- Go `parse(rawURL, false)`. -/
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

/-- The `*url.Error` for `url` and the text of the inner error. -/
def urlError (u : B) (e : B) : Err :=
  .new none (GoString.ofBytes (msg "parse " ++ quoted u ++ msg ": " ++ e))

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

/-- Go `splitHostPort`. -/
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

end Url

namespace Std

/-- Go `url.Parse(rawURL)`. -/
def urlParse (s : GoString) : GoM (Option URL × Option Err) :=
  match Url.parseURL s with
  | .ok u => pure (some u, none)
  | .error e => pure (none, some e)

@[spec] theorem urlParse_spec (s : GoString) :
    ⦃ True ⦄ urlParse s ⦃ fun (u, e) => (u = none ↔ e ≠ none) ∧ (u ≠ none ↔ e = none) ⦄ := by
  vcgen [urlParse]
  all_goals simp

/-- Go `u.String()`. -/
def urlString (u : URL) : GoM GoString := pure (GoString.ofBytes (Url.toBytes u))

@[spec] theorem urlString_spec (u : URL) :
    ⦃ True ⦄ urlString u ⦃ fun r => r = GoString.ofBytes (Url.toBytes u) ⦄ := by
  vcgen [urlString]

/-- Go `u.Redacted()` returns the empty string for a nil receiver. -/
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

/-- Go `u.EscapedPath()`. -/
def urlEscapedPath (u : URL) : GoM GoString := pure (GoString.ofBytes (Url.escapedPath u))

@[spec] theorem urlEscapedPath_spec (u : URL) :
    ⦃ True ⦄ urlEscapedPath u ⦃ fun r => r = GoString.ofBytes (Url.escapedPath u) ⦄ := by
  vcgen [urlEscapedPath]

/-- Go `u.Hostname()`. -/
def urlHostname (u : URL) : GoM GoString := pure (GoString.ofBytes (Url.splitHostPort u.Host.data.toList).1)

/-- Go `u.Port()`. -/
def urlPort (u : URL) : GoM GoString := pure (GoString.ofBytes (Url.splitHostPort u.Host.data.toList).2)

@[spec] theorem urlHostname_spec (u : URL) :
    ⦃ True ⦄ urlHostname u ⦃ fun r => r = GoString.ofBytes (Url.splitHostPort u.Host.data.toList).1 ⦄ := by
  vcgen [urlHostname]

@[spec] theorem urlPort_spec (u : URL) :
    ⦃ True ⦄ urlPort u ⦃ fun r => r = GoString.ofBytes (Url.splitHostPort u.Host.data.toList).2 ⦄ := by
  vcgen [urlPort]

/-- Go `u.IsAbs()`: the scheme is not empty. -/
def urlIsAbs (u : URL) : GoM Bool := pure (u.Scheme.data.size != 0)

@[spec] theorem urlIsAbs_spec (u : URL) :
    ⦃ True ⦄ urlIsAbs u ⦃ fun r => (r = true ↔ u.Scheme.data.size ≠ 0) ⦄ := by
  vcgen [urlIsAbs]
  simp

/-- Go `url.QueryEscape(s)`. -/
def urlQueryEscape (s : GoString) : GoM GoString := pure (GoString.ofBytes (Url.escape s.data.toList .queryComponent))

/-- Go `url.PathEscape(s)`. -/
def urlPathEscape (s : GoString) : GoM GoString := pure (GoString.ofBytes (Url.escape s.data.toList .pathSegment))

@[spec] theorem urlQueryEscape_spec (s : GoString) :
    ⦃ True ⦄ urlQueryEscape s ⦃ fun r => r = GoString.ofBytes (Url.escape s.data.toList .queryComponent) ⦄ := by
  vcgen [urlQueryEscape]

@[spec] theorem urlPathEscape_spec (s : GoString) :
    ⦃ True ⦄ urlPathEscape s ⦃ fun r => r = GoString.ofBytes (Url.escape s.data.toList .pathSegment) ⦄ := by
  vcgen [urlPathEscape]

/-- Go `url.QueryUnescape(s)`. -/
def urlQueryUnescape (s : GoString) : GoM (GoString × Option Err) :=
  match Url.unescape .queryComponent s.data.toList with
  | .ok r => pure (GoString.ofBytes r, none)
  | .error e => pure (default, some (.new none (GoString.ofBytes e)))

/-- Go `url.PathUnescape(s)`. -/
def urlPathUnescape (s : GoString) : GoM (GoString × Option Err) :=
  match Url.unescape .pathSegment s.data.toList with
  | .ok r => pure (GoString.ofBytes r, none)
  | .error e => pure (default, some (.new none (GoString.ofBytes e)))

@[spec] theorem urlQueryUnescape_spec (s : GoString) :
    ⦃ True ⦄ urlQueryUnescape s ⦃ fun (r, e) => (e = none ∨ r = default) ⦄ := by
  vcgen [urlQueryUnescape]
  all_goals simp

@[spec] theorem urlPathUnescape_spec (s : GoString) :
    ⦃ True ⦄ urlPathUnescape s ⦃ fun (r, e) => (e = none ∨ r = default) ⦄ := by
  vcgen [urlPathUnescape]
  all_goals simp

/-- Go `url.User(name)`. -/
def urlUser (name : GoString) : GoM (Option Userinfo) := pure (some ⟨name, default, false⟩)

/-- Go `url.UserPassword(name, password)`. -/
def urlUserPassword (name password : GoString) : GoM (Option Userinfo) := pure (some ⟨name, password, true⟩)

@[spec] theorem urlUser_spec (name : GoString) :
    ⦃ True ⦄ urlUser name ⦃ fun r => r = some ⟨name, default, false⟩ ⦄ := by
  vcgen [urlUser]

@[spec] theorem urlUserPassword_spec (name password : GoString) :
    ⦃ True ⦄ urlUserPassword name password ⦃ fun r => r = some ⟨name, password, true⟩ ⦄ := by
  vcgen [urlUserPassword]

/-- Go `ui.Username()`: "" for a nil `*Userinfo`. -/
def urlUsername (ui : Option Userinfo) : GoM GoString := pure ((ui.map (·.username)).getD default)

/-- Go `ui.Password()`: ("", false) for a nil `*Userinfo`. -/
def urlPassword (ui : Option Userinfo) : GoM (GoString × Bool) :=
  pure (match ui with | some u => (u.password, u.passwordSet) | none => (default, false))

/-- Go `ui.String()`: it panics for a nil `*Userinfo`. -/
def urlUserinfoString (ui : Option Userinfo) : GoM GoString :=
  match ui with
  | some u => pure (GoString.ofBytes (Url.userinfoString u))
  | none => throw (.panic "invalid memory address or nil pointer dereference")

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
    ⦃ ui ≠ none ⦄ urlUserinfoString ui ⦃ fun _ => True ⦄ := by
  vcgen [urlUserinfoString]
  all_goals simp_all

end Std

end Go2Lean
