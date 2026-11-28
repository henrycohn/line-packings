module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_27_gram1495_run : box27686_27_gram1494_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram1494_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram1494_left

private def box27686_27_gram1495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1494_left 0 0 3 7 (79414942789378) false).map Grid.toRows)
private def box27686_27_gram1495_left : Option (Grid 12) := box27686_27_gram1495_leftRows.map Grid.ofRows
private theorem box27686_27_gram1495_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1494_left 0 0 3 7 (79414942789378) false = box27686_27_gram1495_left := by decide +kernel

private def box27686_27_gram1495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1494_left 0 0 3 7 (79414942789378) true).map Grid.toRows)
private def box27686_27_gram1495_right : Option (Grid 12) := box27686_27_gram1495_rightRows.map Grid.ofRows
private theorem box27686_27_gram1495_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1494_left 0 0 3 7 (79414942789378) true = box27686_27_gram1495_right := by decide +kernel

private def box27686_27_gram1496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1495_left.bind (run row27686Orientation.signs 32 0x87a187919781973171949174819397839183817387a187319810719491748193978391738173807387a198109174819397839173807387a1987197319174819397839173987197319180917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_27_gram1496_run0 : Option (Grid 12) := box27686_27_gram1496_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1496_run0_eq : (box27686_27_gram1495_left.bind (run row27686Orientation.signs 32 0x87a187919781973171949174819397839183817387a187319810719491748193978391738173807387a198109174819397839173807387a1987197319174819397839173987197319180917497839830807387a187a3a3717031)) = box27686_27_gram1496_run0 := by decide +kernel

private def box27686_27_gram1496_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1496_run0.bind (run row27686Orientation.signs 13 0x87a187919781973171949174819397839183817387a187319810))).map Grid.toRows)
private def box27686_27_gram1496_run32 : Option (Grid 12) := box27686_27_gram1496_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1496_run32_eq : (box27686_27_gram1496_run0.bind (run row27686Orientation.signs 13 0x87a187919781973171949174819397839183817387a187319810)) = box27686_27_gram1496_run32 := by decide +kernel

private theorem box27686_27_gram1496_run : box27686_27_gram1495_left.bind (run row27686Orientation.signs 45 0x87a187919781973171949174819397839183817387a187319810719491748193978391738173807387a198109174819397839173807387a1987197319174819397839173987197319180917497839830807387a187a3a3717031) = box27686_27_gram1496_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x87a187919781973171949174819397839183817387a187319810719491748193978391738173807387a198109174819397839173807387a1987197319174819397839173987197319180917497839830807387a187a3a3717031 box27686_27_gram1496_run0_eq (box27686_27_gram1496_run32_eq)

def box27686_27_gram1496 : Tree 12 := .close 45 0x87a187919781973171949174819397839183817387a187319810719491748193978391738173807387a198109174819397839173807387a1987197319174819397839173987197319180917497839830807387a187a3a3717031
private theorem box27686_27_gram1496_checked : box27686_27_gram1496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1495_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1496_run (by decide +kernel)

private def box27686_27_gram1497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1495_right.bind (run row27686Orientation.signs 18 0x87318193719391739174978387a1873181939173917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_27_gram1497_run0 : Option (Grid 12) := box27686_27_gram1497_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1497_run0_eq : (box27686_27_gram1495_right.bind (run row27686Orientation.signs 18 0x87318193719391739174978387a1873181939173917497839830807387a187a3a3717031)) = box27686_27_gram1497_run0 := by decide +kernel

private theorem box27686_27_gram1497_run : box27686_27_gram1495_right.bind (run row27686Orientation.signs 18 0x87318193719391739174978387a1873181939173917497839830807387a187a3a3717031) = box27686_27_gram1497_run0 :=
  box27686_27_gram1497_run0_eq

def box27686_27_gram1497 : Tree 12 := .close 18 0x87318193719391739174978387a1873181939173917497839830807387a187a3a3717031
private theorem box27686_27_gram1497_checked : box27686_27_gram1497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1495_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1497_run (by decide +kernel)

def box27686_27_gram1495 : Tree 12 := .split 0 0x0 3 7 (79414942789378) box27686_27_gram1496 box27686_27_gram1497
theorem box27686_27_gram1495_checked : box27686_27_gram1495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1494_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1495_run box27686_27_gram1495_left_eq box27686_27_gram1495_right_eq box27686_27_gram1496_checked box27686_27_gram1497_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
