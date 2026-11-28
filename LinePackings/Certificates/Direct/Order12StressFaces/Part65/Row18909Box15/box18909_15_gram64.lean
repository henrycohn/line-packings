module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box15.Bounds

/-! # Gram checks for row 18909 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram30_right.bind (run row18909Orientation.signs 32 0x6352653263915391321093756594619465936493215363925491539154714371435195316390213032107495719593759175925321539053609275915491539190519375917592537591539195719351))).map Grid.toRows)
private def box18909_15_gram64_run0 : Option (Grid 12) := box18909_15_gram64_run0Rows.map Grid.ofRows
private theorem box18909_15_gram64_run0_eq : (box18909_15_gram30_right.bind (run row18909Orientation.signs 32 0x6352653263915391321093756594619465936493215363925491539154714371435195316390213032107495719593759175925321539053609275915491539190519375917592537591539195719351)) = box18909_15_gram64_run0 := by decide +kernel

private def box18909_15_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_15_gram64_run0.bind (run row18909Orientation.signs 8 0x63526532639153913210937565946194))).map Grid.toRows)
private def box18909_15_gram64_run32 : Option (Grid 12) := box18909_15_gram64_run32Rows.map Grid.ofRows
private theorem box18909_15_gram64_run32_eq : (box18909_15_gram64_run0.bind (run row18909Orientation.signs 8 0x63526532639153913210937565946194)) = box18909_15_gram64_run32 := by decide +kernel

private theorem box18909_15_gram64_run : box18909_15_gram30_right.bind (run row18909Orientation.signs 40 0x6352653263915391321093756594619465936493215363925491539154714371435195316390213032107495719593759175925321539053609275915491539190519375917592537591539195719351) = box18909_15_gram64_run32 :=
  run_from_eq row18909Orientation.signs 32 8 0x6352653263915391321093756594619465936493215363925491539154714371435195316390213032107495719593759175925321539053609275915491539190519375917592537591539195719351 box18909_15_gram64_run0_eq (box18909_15_gram64_run32_eq)

def box18909_15_gram64 : Tree 12 := .close 40 0x6352653263915391321093756594619465936493215363925491539154714371435195316390213032107495719593759175925321539053609275915491539190519375917592537591539195719351
theorem box18909_15_gram64_checked : box18909_15_gram64.checkToFrom row18909Orientation.signs (fun _ => false) box18909_15_gram30_right = true :=
  Tree.checkToFrom_close_eq box18909_15_gram64_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
