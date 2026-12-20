/-
Proofs of the contracts in Readers.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.readers.readers_gen

open Go2Lean Std.WP

namespace examples.readers

theorem Total.correct : Total.spec := by
  intro r
  go_verify [Total]
go_spec Total.correct

theorem ReadAllString.correct : ReadAllString.spec := by
  intro s
  go_verify [ReadAllString]
go_spec ReadAllString.correct

theorem Drain.correct : Drain.spec := by
  intro b
  go_verify [Drain]
go_spec Drain.correct

theorem Pop.correct : Pop.spec := by
  intro b
  go_verify [Pop]
go_spec Pop.correct

theorem FirstLine.correct : FirstLine.spec := by
  intro s
  go_verify [FirstLine]
go_spec FirstLine.correct

theorem Take.correct : Take.spec := by
  intro s n
  go_verify [Take]
go_spec Take.correct

theorem Cut.correct : Cut.spec := by
  intro b n
  go_verify [Cut]
go_spec Cut.correct

theorem FirstRune.correct : FirstRune.spec := by
  intro s
  go_verify [FirstRune]
go_spec FirstRune.correct

theorem CountRunes.correct : CountRunes.spec := by
  intro s
  go_verify [CountRunes]
go_spec CountRunes.correct

theorem Fill.correct : Fill.spec := by
  intro r p
  go_verify [Fill]
go_spec Fill.correct

theorem Remaining.correct : Remaining.spec := by
  intro r
  go_verify [Remaining]
go_spec Remaining.correct

theorem Owned.correct : Owned.spec := by
  intro s
  go_verify [Owned]
go_spec Owned.correct

theorem Slurp.correct : Slurp.spec := by
  intro b
  go_verify [Slurp]
go_spec Slurp.correct

theorem Send.correct : Send.spec := by
  intro w b
  go_verify [Send]
go_spec Send.correct

theorem SendTo.correct : SendTo.spec := by
  intro w b
  go_verify [SendTo]
go_spec SendTo.correct

theorem Peek.correct : Peek.spec := by
  intro s
  go_verify [Peek]
go_spec Peek.correct

theorem Replay.correct : Replay.spec := by
  intro s ops
  go_verify [Replay]
go_spec Replay.correct

theorem Flush.correct : Flush.spec := by
  intro w s
  go_verify [Flush]
go_spec Flush.correct

theorem ReplayReader.correct : ReplayReader.spec := by
  intro s ops
  go_verify [ReplayReader]
go_spec ReplayReader.correct

theorem ReplayBytes.correct : ReplayBytes.spec := by
  intro s ops
  go_verify [ReplayBytes]
go_spec ReplayBytes.correct

theorem Window.correct : Window.spec := by
  intro w s off n t
  go_verify [Window]
go_spec Window.correct

theorem ReadAtBytes.correct : ReadAtBytes.spec := by
  intro w s off n
  go_verify [ReadAtBytes]
go_spec ReadAtBytes.correct

theorem At.correct : At.spec := by
  intro s off n asBytes
  go_verify [At]
go_spec At.correct

end examples.readers
