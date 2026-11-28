module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box12.Bounds

/-! # Gram checks for row 27919 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_12_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram0_right.bind (run row27919Orientation.signs 6 0x321071322130321021303275))).map Grid.toRows)
private def box27919_12_gram158_run0 : Option (Grid 12) := box27919_12_gram158_run0Rows.map Grid.ofRows
private theorem box27919_12_gram158_run0_eq : (box27919_12_gram0_right.bind (run row27919Orientation.signs 6 0x321071322130321021303275)) = box27919_12_gram158_run0 := by decide +kernel

private theorem box27919_12_gram158_run : box27919_12_gram0_right.bind (run row27919Orientation.signs 6 0x321071322130321021303275) = box27919_12_gram158_run0 :=
  box27919_12_gram158_run0_eq

private def box27919_12_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram158_run0 0 0 1 7 (-71475538939709) false).map Grid.toRows)
private def box27919_12_gram158_left : Option (Grid 12) := box27919_12_gram158_leftRows.map Grid.ofRows
private theorem box27919_12_gram158_left_eq : splitChild? row27919Orientation.signs box27919_12_gram158_run0 0 0 1 7 (-71475538939709) false = box27919_12_gram158_left := by decide +kernel

private def box27919_12_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_12_gram158_run0 0 0 1 7 (-71475538939709) true).map Grid.toRows)
private def box27919_12_gram158_right : Option (Grid 12) := box27919_12_gram158_rightRows.map Grid.ofRows
private theorem box27919_12_gram158_right_eq : splitChild? row27919Orientation.signs box27919_12_gram158_run0 0 0 1 7 (-71475538939709) true = box27919_12_gram158_right := by decide +kernel

private def box27919_12_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram158_left.bind (run row27919Orientation.signs 4 0x3210217332717321))).map Grid.toRows)
private def box27919_12_gram159_run0 : Option (Grid 12) := box27919_12_gram159_run0Rows.map Grid.ofRows
private theorem box27919_12_gram159_run0_eq : (box27919_12_gram158_left.bind (run row27919Orientation.signs 4 0x3210217332717321)) = box27919_12_gram159_run0 := by decide +kernel

private theorem box27919_12_gram159_run : box27919_12_gram158_left.bind (run row27919Orientation.signs 4 0x3210217332717321) = box27919_12_gram159_run0 :=
  box27919_12_gram159_run0_eq

def box27919_12_gram159 : Tree 12 := .close 4 0x3210217332717321
private theorem box27919_12_gram159_checked : box27919_12_gram159.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram158_left = true :=
  Tree.checkToFrom_close_eq box27919_12_gram159_run (by decide +kernel)

private def box27919_12_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_12_gram158_right.bind (run row27919Orientation.signs 6 0x715454717154547171545471))).map Grid.toRows)
private def box27919_12_gram160_run0 : Option (Grid 12) := box27919_12_gram160_run0Rows.map Grid.ofRows
private theorem box27919_12_gram160_run0_eq : (box27919_12_gram158_right.bind (run row27919Orientation.signs 6 0x715454717154547171545471)) = box27919_12_gram160_run0 := by decide +kernel

private theorem box27919_12_gram160_run : box27919_12_gram158_right.bind (run row27919Orientation.signs 6 0x715454717154547171545471) = box27919_12_gram160_run0 :=
  box27919_12_gram160_run0_eq

def box27919_12_gram160 : Tree 12 := .close 6 0x715454717154547171545471
private theorem box27919_12_gram160_checked : box27919_12_gram160.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram158_right = true :=
  Tree.checkToFrom_close_eq box27919_12_gram160_run (by decide +kernel)

def box27919_12_gram158 : Tree 12 := .split 6 0x321071322130321021303275 1 7 (-71475538939709) box27919_12_gram159 box27919_12_gram160
theorem box27919_12_gram158_checked : box27919_12_gram158.checkToFrom row27919Orientation.signs (fun _ => false) box27919_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27919_12_gram158_run box27919_12_gram158_left_eq box27919_12_gram158_right_eq box27919_12_gram159_checked box27919_12_gram160_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
