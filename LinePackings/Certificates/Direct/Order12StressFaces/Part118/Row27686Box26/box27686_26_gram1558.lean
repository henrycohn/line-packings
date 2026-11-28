module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_26_gram1558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1557_left.bind (run row27686Orientation.signs 6 0xa2732130a471a37132718731))).map Grid.toRows)
private def box27686_26_gram1558_run0 : Option (Grid 12) := box27686_26_gram1558_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1558_run0_eq : (box27686_26_gram1557_left.bind (run row27686Orientation.signs 6 0xa2732130a471a37132718731)) = box27686_26_gram1558_run0 := by decide +kernel

private theorem box27686_26_gram1558_run : box27686_26_gram1557_left.bind (run row27686Orientation.signs 6 0xa2732130a471a37132718731) = box27686_26_gram1558_run0 :=
  box27686_26_gram1558_run0_eq

private def box27686_26_gram1558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1558_run0 0 0 3 7 (102649413516536) false).map Grid.toRows)
private def box27686_26_gram1558_left : Option (Grid 12) := box27686_26_gram1558_leftRows.map Grid.ofRows
private theorem box27686_26_gram1558_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1558_run0 0 0 3 7 (102649413516536) false = box27686_26_gram1558_left := by decide +kernel

private def box27686_26_gram1558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1558_run0 0 0 3 7 (102649413516536) true).map Grid.toRows)
private def box27686_26_gram1558_right : Option (Grid 12) := box27686_26_gram1558_rightRows.map Grid.ofRows
private theorem box27686_26_gram1558_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1558_run0 0 0 3 7 (102649413516536) true = box27686_26_gram1558_right := by decide +kernel

private def box27686_26_gram1559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1558_left.bind (run row27686Orientation.signs 22 0x87a1879197417194917497839183817387a18731819391739174978387a198308173807387a187a3a3717031))).map Grid.toRows)
private def box27686_26_gram1559_run0 : Option (Grid 12) := box27686_26_gram1559_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1559_run0_eq : (box27686_26_gram1558_left.bind (run row27686Orientation.signs 22 0x87a1879197417194917497839183817387a18731819391739174978387a198308173807387a187a3a3717031)) = box27686_26_gram1559_run0 := by decide +kernel

private theorem box27686_26_gram1559_run : box27686_26_gram1558_left.bind (run row27686Orientation.signs 22 0x87a1879197417194917497839183817387a18731819391739174978387a198308173807387a187a3a3717031) = box27686_26_gram1559_run0 :=
  box27686_26_gram1559_run0_eq

def box27686_26_gram1559 : Tree 12 := .close 22 0x87a1879197417194917497839183817387a18731819391739174978387a198308173807387a187a3a3717031
private theorem box27686_26_gram1559_checked : box27686_26_gram1559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1558_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1559_run (by decide +kernel)

private def box27686_26_gram1560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1558_right.bind (run row27686Orientation.signs 32 0x8174817387a18490984081939031917497839183817387a1408184718490983084a78173807387a187a282a1a27121303210827321303210213032109173327187317031))).map Grid.toRows)
private def box27686_26_gram1560_run0 : Option (Grid 12) := box27686_26_gram1560_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1560_run0_eq : (box27686_26_gram1558_right.bind (run row27686Orientation.signs 32 0x8174817387a18490984081939031917497839183817387a1408184718490983084a78173807387a187a282a1a27121303210827321303210213032109173327187317031)) = box27686_26_gram1560_run0 := by decide +kernel

private def box27686_26_gram1560_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1560_run0.bind (run row27686Orientation.signs 2 0x81748173))).map Grid.toRows)
private def box27686_26_gram1560_run32 : Option (Grid 12) := box27686_26_gram1560_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1560_run32_eq : (box27686_26_gram1560_run0.bind (run row27686Orientation.signs 2 0x81748173)) = box27686_26_gram1560_run32 := by decide +kernel

private theorem box27686_26_gram1560_run : box27686_26_gram1558_right.bind (run row27686Orientation.signs 34 0x8174817387a18490984081939031917497839183817387a1408184718490983084a78173807387a187a282a1a27121303210827321303210213032109173327187317031) = box27686_26_gram1560_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x8174817387a18490984081939031917497839183817387a1408184718490983084a78173807387a187a282a1a27121303210827321303210213032109173327187317031 box27686_26_gram1560_run0_eq (box27686_26_gram1560_run32_eq)

def box27686_26_gram1560 : Tree 12 := .close 34 0x8174817387a18490984081939031917497839183817387a1408184718490983084a78173807387a187a282a1a27121303210827321303210213032109173327187317031
private theorem box27686_26_gram1560_checked : box27686_26_gram1560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1558_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1560_run (by decide +kernel)

def box27686_26_gram1558 : Tree 12 := .split 6 0xa2732130a471a37132718731 3 7 (102649413516536) box27686_26_gram1559 box27686_26_gram1560
theorem box27686_26_gram1558_checked : box27686_26_gram1558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1557_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1558_run box27686_26_gram1558_left_eq box27686_26_gram1558_right_eq box27686_26_gram1559_checked box27686_26_gram1560_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
