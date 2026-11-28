module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box07.Bounds

/-! # Gram checks for row 27029 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_7_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram34_left.bind (run row27029Orientation.signs 32 0xa341a431a140a410a3b8a0b4ba43a143b043a341b431a4b0b4a0a153b143b043a341b431a4b0b310b143b043b041b431b4a0b310b043b431b143b041b4a0a0b4b043b051a051b431a4b0a153a053b143b043b431a3b8a3b5b483))).map Grid.toRows)
private def box27029_7_gram35_run0 : Option (Grid 12) := box27029_7_gram35_run0Rows.map Grid.ofRows
private theorem box27029_7_gram35_run0_eq : (box27029_7_gram34_left.bind (run row27029Orientation.signs 32 0xa341a431a140a410a3b8a0b4ba43a143b043a341b431a4b0b4a0a153b143b043a341b431a4b0b310b143b043b041b431b4a0b310b043b431b143b041b4a0a0b4b043b051a051b431a4b0a153a053b143b043b431a3b8a3b5b483)) = box27029_7_gram35_run0 := by decide +kernel

private def box27029_7_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_7_gram35_run0.bind (run row27029Orientation.signs 13 0xa341a431a140a410a3b8a0b4ba43a143b043a341b431a4b0b4a0))).map Grid.toRows)
private def box27029_7_gram35_run32 : Option (Grid 12) := box27029_7_gram35_run32Rows.map Grid.ofRows
private theorem box27029_7_gram35_run32_eq : (box27029_7_gram35_run0.bind (run row27029Orientation.signs 13 0xa341a431a140a410a3b8a0b4ba43a143b043a341b431a4b0b4a0)) = box27029_7_gram35_run32 := by decide +kernel

private theorem box27029_7_gram35_run : box27029_7_gram34_left.bind (run row27029Orientation.signs 45 0xa341a431a140a410a3b8a0b4ba43a143b043a341b431a4b0b4a0a153b143b043a341b431a4b0b310b143b043b041b431b4a0b310b043b431b143b041b4a0a0b4b043b051a051b431a4b0a153a053b143b043b431a3b8a3b5b483) = box27029_7_gram35_run32 :=
  run_from_eq row27029Orientation.signs 32 13 0xa341a431a140a410a3b8a0b4ba43a143b043a341b431a4b0b4a0a153b143b043a341b431a4b0b310b143b043b041b431b4a0b310b043b431b143b041b4a0a0b4b043b051a051b431a4b0a153a053b143b043b431a3b8a3b5b483 box27029_7_gram35_run0_eq (box27029_7_gram35_run32_eq)

def box27029_7_gram35 : Tree 12 := .close 45 0xa341a431a140a410a3b8a0b4ba43a143b043a341b431a4b0b4a0a153b143b043a341b431a4b0b310b143b043b041b431b4a0b310b043b431b143b041b4a0a0b4b043b051a051b431a4b0a153a053b143b043b431a3b8a3b5b483
theorem box27029_7_gram35_checked : box27029_7_gram35.checkToFrom row27029Orientation.signs (fun _ => false) box27029_7_gram34_left = true :=
  Tree.checkToFrom_close_eq box27029_7_gram35_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
