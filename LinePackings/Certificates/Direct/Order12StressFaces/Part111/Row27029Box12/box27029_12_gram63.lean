module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27029Box12.Bounds

/-! # Gram checks for row 27029 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27029_12_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram62_left.bind (run row27029Orientation.signs 32 0xa143a4b0a130a3b4a0b4a053b043b351a3415341b431a4b0b4a0a140b31054a774a5a0b4b143b0435471b051b4317431a4b0b4a0a0b47483a153a053b143b043b431a4b0b430a3b873b871b5a0b584b3b153b043b431))).map Grid.toRows)
private def box27029_12_gram63_run0 : Option (Grid 12) := box27029_12_gram63_run0Rows.map Grid.ofRows
private theorem box27029_12_gram63_run0_eq : (box27029_12_gram62_left.bind (run row27029Orientation.signs 32 0xa143a4b0a130a3b4a0b4a053b043b351a3415341b431a4b0b4a0a140b31054a774a5a0b4b143b0435471b051b4317431a4b0b4a0a0b47483a153a053b143b043b431a4b0b430a3b873b871b5a0b584b3b153b043b431)) = box27029_12_gram63_run0 := by decide +kernel

private def box27029_12_gram63_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27029_12_gram63_run0.bind (run row27029Orientation.signs 11 0xa143a4b0a130a3b4a0b4a053b043b351a3415341b431))).map Grid.toRows)
private def box27029_12_gram63_run32 : Option (Grid 12) := box27029_12_gram63_run32Rows.map Grid.ofRows
private theorem box27029_12_gram63_run32_eq : (box27029_12_gram63_run0.bind (run row27029Orientation.signs 11 0xa143a4b0a130a3b4a0b4a053b043b351a3415341b431)) = box27029_12_gram63_run32 := by decide +kernel

private theorem box27029_12_gram63_run : box27029_12_gram62_left.bind (run row27029Orientation.signs 43 0xa143a4b0a130a3b4a0b4a053b043b351a3415341b431a4b0b4a0a140b31054a774a5a0b4b143b0435471b051b4317431a4b0b4a0a0b47483a153a053b143b043b431a4b0b430a3b873b871b5a0b584b3b153b043b431) = box27029_12_gram63_run32 :=
  run_from_eq row27029Orientation.signs 32 11 0xa143a4b0a130a3b4a0b4a053b043b351a3415341b431a4b0b4a0a140b31054a774a5a0b4b143b0435471b051b4317431a4b0b4a0a0b47483a153a053b143b043b431a4b0b430a3b873b871b5a0b584b3b153b043b431 box27029_12_gram63_run0_eq (box27029_12_gram63_run32_eq)

def box27029_12_gram63 : Tree 12 := .close 43 0xa143a4b0a130a3b4a0b4a053b043b351a3415341b431a4b0b4a0a140b31054a774a5a0b4b143b0435471b051b4317431a4b0b4a0a0b47483a153a053b143b043b431a4b0b430a3b873b871b5a0b584b3b153b043b431
theorem box27029_12_gram63_checked : box27029_12_gram63.checkToFrom row27029Orientation.signs (fun _ => false) box27029_12_gram62_left = true :=
  Tree.checkToFrom_close_eq box27029_12_gram63_run (by decide +kernel)

end LinePackings.DirectSubgraphs.Order12StressFaces
