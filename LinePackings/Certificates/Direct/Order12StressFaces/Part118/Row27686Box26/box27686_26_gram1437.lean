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
private theorem box27686_26_gram1437_run : box27686_26_gram1436_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram1436_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram1436_left

private def box27686_26_gram1437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1436_left 0 0 3 7 (79065890324188) false).map Grid.toRows)
private def box27686_26_gram1437_left : Option (Grid 12) := box27686_26_gram1437_leftRows.map Grid.ofRows
private theorem box27686_26_gram1437_left_eq : splitChild? row27686Orientation.signs box27686_26_gram1436_left 0 0 3 7 (79065890324188) false = box27686_26_gram1437_left := by decide +kernel

private def box27686_26_gram1437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram1436_left 0 0 3 7 (79065890324188) true).map Grid.toRows)
private def box27686_26_gram1437_right : Option (Grid 12) := box27686_26_gram1437_rightRows.map Grid.ofRows
private theorem box27686_26_gram1437_right_eq : splitChild? row27686Orientation.signs box27686_26_gram1436_left 0 0 3 7 (79065890324188) true = box27686_26_gram1437_right := by decide +kernel

private def box27686_26_gram1438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1437_left.bind (run row27686Orientation.signs 32 0x81977194917497839183817387a19731873171949174819397839873917387a19871973191748193978387a198718193917397319810917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_26_gram1438_run0 : Option (Grid 12) := box27686_26_gram1438_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1438_run0_eq : (box27686_26_gram1437_left.bind (run row27686Orientation.signs 32 0x81977194917497839183817387a19731873171949174819397839873917387a19871973191748193978387a198718193917397319810917497839830807387a187a3a3717031)) = box27686_26_gram1438_run0 := by decide +kernel

private def box27686_26_gram1438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1438_run0.bind (run row27686Orientation.signs 3 0x819771949174))).map Grid.toRows)
private def box27686_26_gram1438_run32 : Option (Grid 12) := box27686_26_gram1438_run32Rows.map Grid.ofRows
private theorem box27686_26_gram1438_run32_eq : (box27686_26_gram1438_run0.bind (run row27686Orientation.signs 3 0x819771949174)) = box27686_26_gram1438_run32 := by decide +kernel

private theorem box27686_26_gram1438_run : box27686_26_gram1437_left.bind (run row27686Orientation.signs 35 0x81977194917497839183817387a19731873171949174819397839873917387a19871973191748193978387a198718193917397319810917497839830807387a187a3a3717031) = box27686_26_gram1438_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x81977194917497839183817387a19731873171949174819397839873917387a19871973191748193978387a198718193917397319810917497839830807387a187a3a3717031 box27686_26_gram1438_run0_eq (box27686_26_gram1438_run32_eq)

def box27686_26_gram1438 : Tree 12 := .close 35 0x81977194917497839183817387a19731873171949174819397839873917387a19871973191748193978387a198718193917397319810917497839830807387a187a3a3717031
private theorem box27686_26_gram1438_checked : box27686_26_gram1438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1437_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1438_run (by decide +kernel)

private def box27686_26_gram1439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram1437_right.bind (run row27686Orientation.signs 25 0x81748493817387a1439143717194917497839183817387a198718731819391739731917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_26_gram1439_run0 : Option (Grid 12) := box27686_26_gram1439_run0Rows.map Grid.ofRows
private theorem box27686_26_gram1439_run0_eq : (box27686_26_gram1437_right.bind (run row27686Orientation.signs 25 0x81748493817387a1439143717194917497839183817387a198718731819391739731917497839830807387a187a3a3717031)) = box27686_26_gram1439_run0 := by decide +kernel

private theorem box27686_26_gram1439_run : box27686_26_gram1437_right.bind (run row27686Orientation.signs 25 0x81748493817387a1439143717194917497839183817387a198718731819391739731917497839830807387a187a3a3717031) = box27686_26_gram1439_run0 :=
  box27686_26_gram1439_run0_eq

def box27686_26_gram1439 : Tree 12 := .close 25 0x81748493817387a1439143717194917497839183817387a198718731819391739731917497839830807387a187a3a3717031
private theorem box27686_26_gram1439_checked : box27686_26_gram1439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1437_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram1439_run (by decide +kernel)

def box27686_26_gram1437 : Tree 12 := .split 0 0x0 3 7 (79065890324188) box27686_26_gram1438 box27686_26_gram1439
theorem box27686_26_gram1437_checked : box27686_26_gram1437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram1436_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram1437_run box27686_26_gram1437_left_eq box27686_26_gram1437_right_eq box27686_26_gram1438_checked box27686_26_gram1439_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
