module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram1212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1211_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_24_gram1212_run0 : Option (Grid 12) := box27686_24_gram1212_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1212_run0_eq : (box27686_24_gram1211_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_24_gram1212_run0 := by decide +kernel

private theorem box27686_24_gram1212_run : box27686_24_gram1211_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_24_gram1212_run0 :=
  box27686_24_gram1212_run0_eq

private def box27686_24_gram1212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1212_run0 0 0 1 10 (49315370295797) false).map Grid.toRows)
private def box27686_24_gram1212_left : Option (Grid 12) := box27686_24_gram1212_leftRows.map Grid.ofRows
private theorem box27686_24_gram1212_left_eq : splitChild? row27686Orientation.signs box27686_24_gram1212_run0 0 0 1 10 (49315370295797) false = box27686_24_gram1212_left := by decide +kernel

private def box27686_24_gram1212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram1212_run0 0 0 1 10 (49315370295797) true).map Grid.toRows)
private def box27686_24_gram1212_right : Option (Grid 12) := box27686_24_gram1212_rightRows.map Grid.ofRows
private theorem box27686_24_gram1212_right_eq : splitChild? row27686Orientation.signs box27686_24_gram1212_run0 0 0 1 10 (49315370295797) true = box27686_24_gram1212_right := by decide +kernel

private def box27686_24_gram1213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1212_left.bind (run row27686Orientation.signs 8 0x81748490984084a78173807387a1a471))).map Grid.toRows)
private def box27686_24_gram1213_run0 : Option (Grid 12) := box27686_24_gram1213_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1213_run0_eq : (box27686_24_gram1212_left.bind (run row27686Orientation.signs 8 0x81748490984084a78173807387a1a471)) = box27686_24_gram1213_run0 := by decide +kernel

private theorem box27686_24_gram1213_run : box27686_24_gram1212_left.bind (run row27686Orientation.signs 8 0x81748490984084a78173807387a1a471) = box27686_24_gram1213_run0 :=
  box27686_24_gram1213_run0_eq

def box27686_24_gram1213 : Tree 12 := .close 8 0x81748490984084a78173807387a1a471
private theorem box27686_24_gram1213_checked : box27686_24_gram1213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1212_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1213_run (by decide +kernel)

private def box27686_24_gram1214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram1212_right.bind (run row27686Orientation.signs 17 0x8174817387a184909840817487a184a1a48140818490983084a78173807387a1a471))).map Grid.toRows)
private def box27686_24_gram1214_run0 : Option (Grid 12) := box27686_24_gram1214_run0Rows.map Grid.ofRows
private theorem box27686_24_gram1214_run0_eq : (box27686_24_gram1212_right.bind (run row27686Orientation.signs 17 0x8174817387a184909840817487a184a1a48140818490983084a78173807387a1a471)) = box27686_24_gram1214_run0 := by decide +kernel

private theorem box27686_24_gram1214_run : box27686_24_gram1212_right.bind (run row27686Orientation.signs 17 0x8174817387a184909840817487a184a1a48140818490983084a78173807387a1a471) = box27686_24_gram1214_run0 :=
  box27686_24_gram1214_run0_eq

def box27686_24_gram1214 : Tree 12 := .close 17 0x8174817387a184909840817487a184a1a48140818490983084a78173807387a1a471
private theorem box27686_24_gram1214_checked : box27686_24_gram1214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1212_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram1214_run (by decide +kernel)

def box27686_24_gram1212 : Tree 12 := .split 2 0x84717031 1 10 (49315370295797) box27686_24_gram1213 box27686_24_gram1214
theorem box27686_24_gram1212_checked : box27686_24_gram1212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram1211_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram1212_run box27686_24_gram1212_left_eq box27686_24_gram1212_right_eq box27686_24_gram1213_checked box27686_24_gram1214_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
