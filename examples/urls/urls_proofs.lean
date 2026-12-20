/-
Proofs of the contracts in Urls.

go2lean made this file. `go2lean gen` adds a proof for each new
function; it does not change the proofs that are here.
-/
import examples.urls.urls_gen

open Go2Lean Std.WP

namespace examples.urls

theorem Valid.correct : Valid.spec := by
  intro raw
  go_verify [Valid]
go_spec Valid.correct

theorem Host.correct : Host.spec := by
  intro raw
  go_verify [Host]
go_spec Host.correct

theorem Port.correct : Port.spec := by
  intro raw
  go_verify [Port]
go_spec Port.correct

theorem Scheme.correct : Scheme.spec := by
  intro raw
  go_verify [Scheme]
go_spec Scheme.correct

theorem Fields.correct : Fields.spec := by
  intro raw
  go_verify [Fields]
go_spec Fields.correct

theorem Strip.correct : Strip.spec := by
  intro raw
  go_verify [Strip]
go_spec Strip.correct

theorem Again.correct : Again.spec := by
  intro raw
  go_verify [Again]
go_spec Again.correct

theorem UserName.correct : UserName.spec := by
  intro raw
  go_verify [UserName]
go_spec UserName.correct

theorem Secret.correct : Secret.spec := by
  intro raw
  go_verify [Secret]
go_spec Secret.correct

theorem WithUser.correct : WithUser.spec := by
  intro raw name password
  go_verify [WithUser]
go_spec WithUser.correct

theorem Hidden.correct : Hidden.spec := by
  intro raw
  go_verify [Hidden]
go_spec Hidden.correct

theorem Build.correct : Build.spec := by
  intro scheme host path
  go_verify [Build]
go_spec Build.correct

theorem QueryEscape.correct : QueryEscape.spec := by
  intro s
  go_verify [QueryEscape]
go_spec QueryEscape.correct

theorem PathEscape.correct : PathEscape.spec := by
  intro s
  go_verify [PathEscape]
go_spec PathEscape.correct

theorem Unescape.correct : Unescape.spec := by
  intro s
  go_verify [Unescape]
go_spec Unescape.correct

theorem UnescapePath.correct : UnescapePath.spec := by
  intro s
  go_verify [UnescapePath]
go_spec UnescapePath.correct

theorem IsAbs.correct : IsAbs.spec := by
  intro raw
  go_verify [IsAbs]
go_spec IsAbs.correct

theorem Path.correct : Path.spec := by
  intro raw
  go_verify [Path]
go_spec Path.correct

theorem Redacted.correct : Redacted.spec := by
  intro raw
  go_verify [Redacted]
go_spec Redacted.correct

theorem RedactUser.correct : RedactUser.spec := by
  intro name password hasPassword
  vcgen [RedactUser] <;> simp_all [Url.redacted]
go_spec RedactUser.correct

theorem Resolve.correct : Resolve.spec := by
  intro base ref
  go_verify [Resolve]
go_spec Resolve.correct

end examples.urls
