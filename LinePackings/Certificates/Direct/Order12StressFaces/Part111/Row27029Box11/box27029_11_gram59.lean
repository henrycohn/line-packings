module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box11.Bounds

/-! # Gram checks for row 27029 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_11_gram58_left.bind (run row27029Orientation.signs 32 0xa210a143a341a140a0b4a153b043a341b431a4b0b4a0a175a0b4a153b143b043a341b431a4b0b43071b5a175a153a053b143b043b051b431a3b871b5b483b153))).map Grid.toRows)
private def box27029_11_gram59_run0 : Option (Grid 12) := box27029_11_gram59_run0Rows.map Grid.ofRows
private theorem box27029_11_gram59_run0_eq : (box27029_11_gram58_left.bind (run row27029Orientation.signs 32 0xa210a143a341a140a0b4a153b043a341b431a4b0b4a0a175a0b4a153b143b043a341b431a4b0b43071b5a175a153a053b143b043b051b431a3b871b5b483b153)) = box27029_11_gram59_run0 := by decide +kernel

private theorem box27029_11_gram59_run : box27029_11_gram58_left.bind (run row27029Orientation.signs 32 0xa210a143a341a140a0b4a153b043a341b431a4b0b4a0a175a0b4a153b143b043a341b431a4b0b43071b5a175a153a053b143b043b051b431a3b871b5b483b153) = box27029_11_gram59_run0 :=
  box27029_11_gram59_run0_eq

def box27029_11_gram59 : Tree 12 := .close 32 0xa210a143a341a140a0b4a153b043a341b431a4b0b4a0a175a0b4a153b143b043a341b431a4b0b43071b5a175a153a053b143b043b051b431a3b871b5b483b153
theorem box27029_11_gram59_checked : box27029_11_gram59.checkToFrom row27029Orientation.signs (fun _ => false) box27029_11_gram58_left = true :=
  Tree.checkToFrom_close_eq box27029_11_gram59_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
