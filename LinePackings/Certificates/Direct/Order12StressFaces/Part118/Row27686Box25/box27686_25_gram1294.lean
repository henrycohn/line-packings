module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram1294_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1293_left.bind (run row27686Orientation.signs 3 0x847187317031))).map Grid.toRows)
private def box27686_25_gram1294_run0 : Option (Grid 12) := box27686_25_gram1294_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1294_run0_eq : (box27686_25_gram1293_left.bind (run row27686Orientation.signs 3 0x847187317031)) = box27686_25_gram1294_run0 := by decide +kernel

private theorem box27686_25_gram1294_run : box27686_25_gram1293_left.bind (run row27686Orientation.signs 3 0x847187317031) = box27686_25_gram1294_run0 :=
  box27686_25_gram1294_run0_eq

private def box27686_25_gram1294_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1294_run0 0 0 1 10 (49816930048273) false).map Grid.toRows)
private def box27686_25_gram1294_left : Option (Grid 12) := box27686_25_gram1294_leftRows.map Grid.ofRows
private theorem box27686_25_gram1294_left_eq : splitChild? row27686Orientation.signs box27686_25_gram1294_run0 0 0 1 10 (49816930048273) false = box27686_25_gram1294_left := by decide +kernel

private def box27686_25_gram1294_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram1294_run0 0 0 1 10 (49816930048273) true).map Grid.toRows)
private def box27686_25_gram1294_right : Option (Grid 12) := box27686_25_gram1294_rightRows.map Grid.ofRows
private theorem box27686_25_gram1294_right_eq : splitChild? row27686Orientation.signs box27686_25_gram1294_run0 0 0 1 10 (49816930048273) true = box27686_25_gram1294_right := by decide +kernel

private def box27686_25_gram1295_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1294_left.bind (run row27686Orientation.signs 8 0x81748490984084a78173807387a1a471))).map Grid.toRows)
private def box27686_25_gram1295_run0 : Option (Grid 12) := box27686_25_gram1295_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1295_run0_eq : (box27686_25_gram1294_left.bind (run row27686Orientation.signs 8 0x81748490984084a78173807387a1a471)) = box27686_25_gram1295_run0 := by decide +kernel

private theorem box27686_25_gram1295_run : box27686_25_gram1294_left.bind (run row27686Orientation.signs 8 0x81748490984084a78173807387a1a471) = box27686_25_gram1295_run0 :=
  box27686_25_gram1295_run0_eq

def box27686_25_gram1295 : Tree 12 := .close 8 0x81748490984084a78173807387a1a471
private theorem box27686_25_gram1295_checked : box27686_25_gram1295.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1294_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1295_run (by decide +kernel)

private def box27686_25_gram1296_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram1294_right.bind (run row27686Orientation.signs 16 0x8174817387a184909840817487a184a140818490983084a78173807387a1a471))).map Grid.toRows)
private def box27686_25_gram1296_run0 : Option (Grid 12) := box27686_25_gram1296_run0Rows.map Grid.ofRows
private theorem box27686_25_gram1296_run0_eq : (box27686_25_gram1294_right.bind (run row27686Orientation.signs 16 0x8174817387a184909840817487a184a140818490983084a78173807387a1a471)) = box27686_25_gram1296_run0 := by decide +kernel

private theorem box27686_25_gram1296_run : box27686_25_gram1294_right.bind (run row27686Orientation.signs 16 0x8174817387a184909840817487a184a140818490983084a78173807387a1a471) = box27686_25_gram1296_run0 :=
  box27686_25_gram1296_run0_eq

def box27686_25_gram1296 : Tree 12 := .close 16 0x8174817387a184909840817487a184a140818490983084a78173807387a1a471
private theorem box27686_25_gram1296_checked : box27686_25_gram1296.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1294_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram1296_run (by decide +kernel)

def box27686_25_gram1294 : Tree 12 := .split 3 0x847187317031 1 10 (49816930048273) box27686_25_gram1295 box27686_25_gram1296
theorem box27686_25_gram1294_checked : box27686_25_gram1294.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram1293_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram1294_run box27686_25_gram1294_left_eq box27686_25_gram1294_right_eq box27686_25_gram1295_checked box27686_25_gram1296_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
