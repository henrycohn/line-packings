module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box08.Bounds

/-! # Gram checks for row 18909 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_8_gram20_right.bind (run row18909Orientation.signs 29 0x76317621632121303210219661946493729361937253915363925391639032104395719593759253215390535491539195319031937591539351))).map Grid.toRows)
private def box18909_8_gram44_run0 : Option (Grid 12) := box18909_8_gram44_run0Rows.map Grid.ofRows
private theorem box18909_8_gram44_run0_eq : (box18909_8_gram20_right.bind (run row18909Orientation.signs 29 0x76317621632121303210219661946493729361937253915363925391639032104395719593759253215390535491539195319031937591539351)) = box18909_8_gram44_run0 := by decide +kernel

private theorem box18909_8_gram44_run : box18909_8_gram20_right.bind (run row18909Orientation.signs 29 0x76317621632121303210219661946493729361937253915363925391639032104395719593759253215390535491539195319031937591539351) = box18909_8_gram44_run0 :=
  box18909_8_gram44_run0_eq

def box18909_8_gram44 : Tree 12 := .close 29 0x76317621632121303210219661946493729361937253915363925391639032104395719593759253215390535491539195319031937591539351
theorem box18909_8_gram44_checked : box18909_8_gram44.checkToFrom row18909Orientation.signs (fun _ => false) box18909_8_gram20_right = true :=
  Tree.checkToFrom_close_eq box18909_8_gram44_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
