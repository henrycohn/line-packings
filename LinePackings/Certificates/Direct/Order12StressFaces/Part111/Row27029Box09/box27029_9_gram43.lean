module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box09.Bounds

/-! # Gram checks for row 27029 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram42_left.bind (run row27029Orientation.signs 32 0xa341a140a410a143a341a4b0a140a0b4a153b043a341b431a4b0a153b143b043a341b041b431a4b0b4a0a175a0b4b143b043a051b431a4b0b43071b5a153a053b143b043b051b431a3b8b483b153))).map Grid.toRows)
private def box27029_9_gram43_run0 : Option (Grid 12) := box27029_9_gram43_run0Rows.map Grid.ofRows
private theorem box27029_9_gram43_run0_eq : (box27029_9_gram42_left.bind (run row27029Orientation.signs 32 0xa341a140a410a143a341a4b0a140a0b4a153b043a341b431a4b0a153b143b043a341b041b431a4b0b4a0a175a0b4b143b043a051b431a4b0b43071b5a153a053b143b043b051b431a3b8b483b153)) = box27029_9_gram43_run0 := by decide +kernel

private def box27029_9_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_9_gram43_run0.bind (run row27029Orientation.signs 7 0xa341a140a410a143a341a4b0a140))).map Grid.toRows)
private def box27029_9_gram43_run32 : Option (Grid 12) := box27029_9_gram43_run32Rows.map Grid.ofRows
private theorem box27029_9_gram43_run32_eq : (box27029_9_gram43_run0.bind (run row27029Orientation.signs 7 0xa341a140a410a143a341a4b0a140)) = box27029_9_gram43_run32 := by decide +kernel

private theorem box27029_9_gram43_run : box27029_9_gram42_left.bind (run row27029Orientation.signs 39 0xa341a140a410a143a341a4b0a140a0b4a153b043a341b431a4b0a153b143b043a341b041b431a4b0b4a0a175a0b4b143b043a051b431a4b0b43071b5a153a053b143b043b051b431a3b8b483b153) = box27029_9_gram43_run32 :=
  run_from_eq row27029Orientation.signs 32 7 0xa341a140a410a143a341a4b0a140a0b4a153b043a341b431a4b0a153b143b043a341b041b431a4b0b4a0a175a0b4b143b043a051b431a4b0b43071b5a153a053b143b043b051b431a3b8b483b153 box27029_9_gram43_run0_eq (box27029_9_gram43_run32_eq)

def box27029_9_gram43 : Tree 12 := .close 39 0xa341a140a410a143a341a4b0a140a0b4a153b043a341b431a4b0a153b143b043a341b041b431a4b0b4a0a175a0b4b143b043a051b431a4b0b43071b5a153a053b143b043b051b431a3b8b483b153
theorem box27029_9_gram43_checked : box27029_9_gram43.checkToFrom row27029Orientation.signs (fun _ => false) box27029_9_gram42_left = true :=
  Tree.checkToFrom_close_eq box27029_9_gram43_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
