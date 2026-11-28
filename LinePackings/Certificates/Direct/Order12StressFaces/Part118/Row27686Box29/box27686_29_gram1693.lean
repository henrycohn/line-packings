module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_29_gram1693_run : box27686_29_gram1692_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1692_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1692_left

private def box27686_29_gram1693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1692_left 0 0 3 7 (80115272322727) false).map Grid.toRows)
private def box27686_29_gram1693_left : Option (Grid 12) := box27686_29_gram1693_leftRows.map Grid.ofRows
private theorem box27686_29_gram1693_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1692_left 0 0 3 7 (80115272322727) false = box27686_29_gram1693_left := by decide +kernel

private def box27686_29_gram1693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1692_left 0 0 3 7 (80115272322727) true).map Grid.toRows)
private def box27686_29_gram1693_right : Option (Grid 12) := box27686_29_gram1693_rightRows.map Grid.ofRows
private theorem box27686_29_gram1693_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1692_left 0 0 3 7 (80115272322727) true = box27686_29_gram1693_right := by decide +kernel

private def box27686_29_gram1694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1693_left.bind (run row27686Orientation.signs 32 0x81a7819791749783718387a19731873171949174819397839173817387a198717194917481939783917387a1917481939783917387a19871973191748193978387a19871819391739731917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_29_gram1694_run0 : Option (Grid 12) := box27686_29_gram1694_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1694_run0_eq : (box27686_29_gram1693_left.bind (run row27686Orientation.signs 32 0x81a7819791749783718387a19731873171949174819397839173817387a198717194917481939783917387a1917481939783917387a19871973191748193978387a19871819391739731917497839830807387a187a3a3717031)) = box27686_29_gram1694_run0 := by decide +kernel

private def box27686_29_gram1694_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1694_run0.bind (run row27686Orientation.signs 13 0x81a7819791749783718387a19731873171949174819397839173))).map Grid.toRows)
private def box27686_29_gram1694_run32 : Option (Grid 12) := box27686_29_gram1694_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1694_run32_eq : (box27686_29_gram1694_run0.bind (run row27686Orientation.signs 13 0x81a7819791749783718387a19731873171949174819397839173)) = box27686_29_gram1694_run32 := by decide +kernel

private theorem box27686_29_gram1694_run : box27686_29_gram1693_left.bind (run row27686Orientation.signs 45 0x81a7819791749783718387a19731873171949174819397839173817387a198717194917481939783917387a1917481939783917387a19871973191748193978387a19871819391739731917497839830807387a187a3a3717031) = box27686_29_gram1694_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x81a7819791749783718387a19731873171949174819397839173817387a198717194917481939783917387a1917481939783917387a19871973191748193978387a19871819391739731917497839830807387a187a3a3717031 box27686_29_gram1694_run0_eq (box27686_29_gram1694_run32_eq)

def box27686_29_gram1694 : Tree 12 := .close 45 0x81a7819791749783718387a19731873171949174819397839173817387a198717194917481939783917387a1917481939783917387a19871973191748193978387a19871819391739731917497839830807387a187a3a3717031
private theorem box27686_29_gram1694_checked : box27686_29_gram1694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1693_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1694_run (by decide +kernel)

private def box27686_29_gram1695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1693_right.bind (run row27686Orientation.signs 22 0xa187718387a1873171948193917381739174978387a1873181939173917497839830807387a187a3a3717031))).map Grid.toRows)
private def box27686_29_gram1695_run0 : Option (Grid 12) := box27686_29_gram1695_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1695_run0_eq : (box27686_29_gram1693_right.bind (run row27686Orientation.signs 22 0xa187718387a1873171948193917381739174978387a1873181939173917497839830807387a187a3a3717031)) = box27686_29_gram1695_run0 := by decide +kernel

private theorem box27686_29_gram1695_run : box27686_29_gram1693_right.bind (run row27686Orientation.signs 22 0xa187718387a1873171948193917381739174978387a1873181939173917497839830807387a187a3a3717031) = box27686_29_gram1695_run0 :=
  box27686_29_gram1695_run0_eq

def box27686_29_gram1695 : Tree 12 := .close 22 0xa187718387a1873171948193917381739174978387a1873181939173917497839830807387a187a3a3717031
private theorem box27686_29_gram1695_checked : box27686_29_gram1695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1693_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1695_run (by decide +kernel)

def box27686_29_gram1693 : Tree 12 := .split 0 0x0 3 7 (80115272322727) box27686_29_gram1694 box27686_29_gram1695
theorem box27686_29_gram1693_checked : box27686_29_gram1693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1692_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1693_run box27686_29_gram1693_left_eq box27686_29_gram1693_right_eq box27686_29_gram1694_checked box27686_29_gram1695_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
