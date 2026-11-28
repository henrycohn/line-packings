module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box13.Bounds

/-! # Gram checks for row 27029 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_13_gram64_left.bind (run row27029Orientation.signs 27 0xa143a4b0a130a3b4a0b4a153b043b431a4b0a3b0b4a0b310a0b4a053b043b051a051b4315021a4b0a3b8a0b521b3b483b153b043b431))).map Grid.toRows)
private def box27029_13_gram65_run0 : Option (Grid 12) := box27029_13_gram65_run0Rows.map Grid.ofRows
private theorem box27029_13_gram65_run0_eq : (box27029_13_gram64_left.bind (run row27029Orientation.signs 27 0xa143a4b0a130a3b4a0b4a153b043b431a4b0a3b0b4a0b310a0b4a053b043b051a051b4315021a4b0a3b8a0b521b3b483b153b043b431)) = box27029_13_gram65_run0 := by decide +kernel

private theorem box27029_13_gram65_run : box27029_13_gram64_left.bind (run row27029Orientation.signs 27 0xa143a4b0a130a3b4a0b4a153b043b431a4b0a3b0b4a0b310a0b4a053b043b051a051b4315021a4b0a3b8a0b521b3b483b153b043b431) = box27029_13_gram65_run0 :=
  box27029_13_gram65_run0_eq

def box27029_13_gram65 : Tree 12 := .close 27 0xa143a4b0a130a3b4a0b4a153b043b431a4b0a3b0b4a0b310a0b4a053b043b051a051b4315021a4b0a3b8a0b521b3b483b153b043b431
theorem box27029_13_gram65_checked : box27029_13_gram65.checkToFrom row27029Orientation.signs (fun _ => false) box27029_13_gram64_left = true :=
  Tree.checkToFrom_close_eq box27029_13_gram65_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
