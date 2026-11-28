module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part122.Row27788Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27788 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27788_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27788Pattern row27788Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box27788_2_start : Option (Grid 12) := box27788_2_startRows.map Grid.ofRows
private theorem box27788_2_start_eq : (some (angleStart row27788Pattern row27788Cuts (204526754952379, 204896190859312))) = box27788_2_start := by decide +kernel

private def box27788_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_2_start.bind (run row27788Orientation.signs 7 0x2130321021303210b18343902130))).map Grid.toRows)
private def box27788_2_gram0_run0 : Option (Grid 12) := box27788_2_gram0_run0Rows.map Grid.ofRows
private theorem box27788_2_gram0_run0_eq : (box27788_2_start.bind (run row27788Orientation.signs 7 0x2130321021303210b18343902130)) = box27788_2_gram0_run0 := by decide +kernel

private theorem box27788_2_gram0_run : box27788_2_start.bind (run row27788Orientation.signs 7 0x2130321021303210b18343902130) = box27788_2_gram0_run0 :=
  box27788_2_gram0_run0_eq

private def box27788_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_2_gram0_run0 0 0 4 8 (-107402359462357) false).map Grid.toRows)
private def box27788_2_gram0_left : Option (Grid 12) := box27788_2_gram0_leftRows.map Grid.ofRows
private theorem box27788_2_gram0_left_eq : splitChild? row27788Orientation.signs box27788_2_gram0_run0 0 0 4 8 (-107402359462357) false = box27788_2_gram0_left := by decide +kernel

private def box27788_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_2_gram0_run0 0 0 4 8 (-107402359462357) true).map Grid.toRows)
private def box27788_2_gram0_right : Option (Grid 12) := box27788_2_gram0_rightRows.map Grid.ofRows
private theorem box27788_2_gram0_right_eq : splitChild? row27788Orientation.signs box27788_2_gram0_run0 0 0 4 8 (-107402359462357) true = box27788_2_gram0_right := by decide +kernel

private def box27788_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_2_gram0_left.bind (run row27788Orientation.signs 16 0x92b79742b28143219240213092313240b19491434321923021303240b4984381))).map Grid.toRows)
private def box27788_2_gram1_run0 : Option (Grid 12) := box27788_2_gram1_run0Rows.map Grid.ofRows
private theorem box27788_2_gram1_run0_eq : (box27788_2_gram0_left.bind (run row27788Orientation.signs 16 0x92b79742b28143219240213092313240b19491434321923021303240b4984381)) = box27788_2_gram1_run0 := by decide +kernel

private theorem box27788_2_gram1_run : box27788_2_gram0_left.bind (run row27788Orientation.signs 16 0x92b79742b28143219240213092313240b19491434321923021303240b4984381) = box27788_2_gram1_run0 :=
  box27788_2_gram1_run0_eq

private def box27788_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_2_gram1_run0 0 0 3 4 (88213531697873) false).map Grid.toRows)
private def box27788_2_gram1_left : Option (Grid 12) := box27788_2_gram1_leftRows.map Grid.ofRows
private theorem box27788_2_gram1_left_eq : splitChild? row27788Orientation.signs box27788_2_gram1_run0 0 0 3 4 (88213531697873) false = box27788_2_gram1_left := by decide +kernel

private def box27788_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_2_gram1_run0 0 0 3 4 (88213531697873) true).map Grid.toRows)
private def box27788_2_gram1_right : Option (Grid 12) := box27788_2_gram1_rightRows.map Grid.ofRows
private theorem box27788_2_gram1_right_eq : splitChild? row27788Orientation.signs box27788_2_gram1_run0 0 0 3 4 (88213531697873) true = box27788_2_gram1_right := by decide +kernel

private def box27788_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_2_gram1_left.bind (run row27788Orientation.signs 23 0x40b9b07270424290b42092b7b09470949043b0729742b28182714031439092402130b19470949143974240313240))).map Grid.toRows)
private def box27788_2_gram2_run0 : Option (Grid 12) := box27788_2_gram2_run0Rows.map Grid.ofRows
private theorem box27788_2_gram2_run0_eq : (box27788_2_gram1_left.bind (run row27788Orientation.signs 23 0x40b9b07270424290b42092b7b09470949043b0729742b28182714031439092402130b19470949143974240313240)) = box27788_2_gram2_run0 := by decide +kernel

private theorem box27788_2_gram2_run : box27788_2_gram1_left.bind (run row27788Orientation.signs 23 0x40b9b07270424290b42092b7b09470949043b0729742b28182714031439092402130b19470949143974240313240) = box27788_2_gram2_run0 :=
  box27788_2_gram2_run0_eq

def box27788_2_gram2 : Tree 12 := .close 23 0x40b9b07270424290b42092b7b09470949043b0729742b28182714031439092402130b19470949143974240313240
private theorem box27788_2_gram2_checked : box27788_2_gram2.checkToFrom row27788Orientation.signs (fun _ => false) box27788_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box27788_2_gram2_run (by decide +kernel)

private def box27788_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_2_gram1_right.bind (run row27788Orientation.signs 12 0x429092b79742b28182714231924021302143423140313240))).map Grid.toRows)
private def box27788_2_gram3_run0 : Option (Grid 12) := box27788_2_gram3_run0Rows.map Grid.ofRows
private theorem box27788_2_gram3_run0_eq : (box27788_2_gram1_right.bind (run row27788Orientation.signs 12 0x429092b79742b28182714231924021302143423140313240)) = box27788_2_gram3_run0 := by decide +kernel

private theorem box27788_2_gram3_run : box27788_2_gram1_right.bind (run row27788Orientation.signs 12 0x429092b79742b28182714231924021302143423140313240) = box27788_2_gram3_run0 :=
  box27788_2_gram3_run0_eq

def box27788_2_gram3 : Tree 12 := .close 12 0x429092b79742b28182714231924021302143423140313240
private theorem box27788_2_gram3_checked : box27788_2_gram3.checkToFrom row27788Orientation.signs (fun _ => false) box27788_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box27788_2_gram3_run (by decide +kernel)

def box27788_2_gram1 : Tree 12 := .split 16 0x92b79742b28143219240213092313240b19491434321923021303240b4984381 3 4 (88213531697873) box27788_2_gram2 box27788_2_gram3
private theorem box27788_2_gram1_checked : box27788_2_gram1.checkToFrom row27788Orientation.signs (fun _ => false) box27788_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box27788_2_gram1_run box27788_2_gram1_left_eq box27788_2_gram1_right_eq box27788_2_gram2_checked box27788_2_gram3_checked

private def box27788_2_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_2_gram0_right.bind (run row27788Orientation.signs 1 0xb487))).map Grid.toRows)
private def box27788_2_gram4_run0 : Option (Grid 12) := box27788_2_gram4_run0Rows.map Grid.ofRows
private theorem box27788_2_gram4_run0_eq : (box27788_2_gram0_right.bind (run row27788Orientation.signs 1 0xb487)) = box27788_2_gram4_run0 := by decide +kernel

private theorem box27788_2_gram4_run : box27788_2_gram0_right.bind (run row27788Orientation.signs 1 0xb487) = box27788_2_gram4_run0 :=
  box27788_2_gram4_run0_eq

private def box27788_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_2_gram4_run0 0 0 3 4 (123574500143394) false).map Grid.toRows)
private def box27788_2_gram4_left : Option (Grid 12) := box27788_2_gram4_leftRows.map Grid.ofRows
private theorem box27788_2_gram4_left_eq : splitChild? row27788Orientation.signs box27788_2_gram4_run0 0 0 3 4 (123574500143394) false = box27788_2_gram4_left := by decide +kernel

private def box27788_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_2_gram4_run0 0 0 3 4 (123574500143394) true).map Grid.toRows)
private def box27788_2_gram4_right : Option (Grid 12) := box27788_2_gram4_rightRows.map Grid.ofRows
private theorem box27788_2_gram4_right_eq : splitChild? row27788Orientation.signs box27788_2_gram4_run0 0 0 3 4 (123574500143394) true = box27788_2_gram4_right := by decide +kernel

private def box27788_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_2_gram4_left.bind (run row27788Orientation.signs 18 0x40b94092b072429092b7b2947094974292b797429240b281923192302130b19491433240))).map Grid.toRows)
private def box27788_2_gram5_run0 : Option (Grid 12) := box27788_2_gram5_run0Rows.map Grid.ofRows
private theorem box27788_2_gram5_run0_eq : (box27788_2_gram4_left.bind (run row27788Orientation.signs 18 0x40b94092b072429092b7b2947094974292b797429240b281923192302130b19491433240)) = box27788_2_gram5_run0 := by decide +kernel

private theorem box27788_2_gram5_run : box27788_2_gram4_left.bind (run row27788Orientation.signs 18 0x40b94092b072429092b7b2947094974292b797429240b281923192302130b19491433240) = box27788_2_gram5_run0 :=
  box27788_2_gram5_run0_eq

def box27788_2_gram5 : Tree 12 := .close 18 0x40b94092b072429092b7b2947094974292b797429240b281923192302130b19491433240
private theorem box27788_2_gram5_checked : box27788_2_gram5.checkToFrom row27788Orientation.signs (fun _ => false) box27788_2_gram4_left = true :=
  Tree.checkToFrom_close_eq box27788_2_gram5_run (by decide +kernel)

private theorem box27788_2_gram6_run : box27788_2_gram4_right.bind (run row27788Orientation.signs 0 0x0) = box27788_2_gram4_right :=
  run_from_zero row27788Orientation.signs 0 box27788_2_gram4_right

private def box27788_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_2_gram4_right 0 0 4 8 (-63944038409649) false).map Grid.toRows)
private def box27788_2_gram6_left : Option (Grid 12) := box27788_2_gram6_leftRows.map Grid.ofRows
private theorem box27788_2_gram6_left_eq : splitChild? row27788Orientation.signs box27788_2_gram4_right 0 0 4 8 (-63944038409649) false = box27788_2_gram6_left := by decide +kernel

private def box27788_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27788Orientation.signs box27788_2_gram4_right 0 0 4 8 (-63944038409649) true).map Grid.toRows)
private def box27788_2_gram6_right : Option (Grid 12) := box27788_2_gram6_rightRows.map Grid.ofRows
private theorem box27788_2_gram6_right_eq : splitChild? row27788Orientation.signs box27788_2_gram4_right 0 0 4 8 (-63944038409649) true = box27788_2_gram6_right := by decide +kernel

private def box27788_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_2_gram6_left.bind (run row27788Orientation.signs 18 0x40b9b0727042b2814231703121308274b173734232403210b19491402140403191434381))).map Grid.toRows)
private def box27788_2_gram7_run0 : Option (Grid 12) := box27788_2_gram7_run0Rows.map Grid.ofRows
private theorem box27788_2_gram7_run0_eq : (box27788_2_gram6_left.bind (run row27788Orientation.signs 18 0x40b9b0727042b2814231703121308274b173734232403210b19491402140403191434381)) = box27788_2_gram7_run0 := by decide +kernel

private theorem box27788_2_gram7_run : box27788_2_gram6_left.bind (run row27788Orientation.signs 18 0x40b9b0727042b2814231703121308274b173734232403210b19491402140403191434381) = box27788_2_gram7_run0 :=
  box27788_2_gram7_run0_eq

def box27788_2_gram7 : Tree 12 := .close 18 0x40b9b0727042b2814231703121308274b173734232403210b19491402140403191434381
private theorem box27788_2_gram7_checked : box27788_2_gram7.checkToFrom row27788Orientation.signs (fun _ => false) box27788_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box27788_2_gram7_run (by decide +kernel)

private def box27788_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27788_2_gram6_right.bind (run row27788Orientation.signs 7 0x43212130321043b9b48721848274))).map Grid.toRows)
private def box27788_2_gram8_run0 : Option (Grid 12) := box27788_2_gram8_run0Rows.map Grid.ofRows
private theorem box27788_2_gram8_run0_eq : (box27788_2_gram6_right.bind (run row27788Orientation.signs 7 0x43212130321043b9b48721848274)) = box27788_2_gram8_run0 := by decide +kernel

private theorem box27788_2_gram8_run : box27788_2_gram6_right.bind (run row27788Orientation.signs 7 0x43212130321043b9b48721848274) = box27788_2_gram8_run0 :=
  box27788_2_gram8_run0_eq

def box27788_2_gram8 : Tree 12 := .close 7 0x43212130321043b9b48721848274
private theorem box27788_2_gram8_checked : box27788_2_gram8.checkToFrom row27788Orientation.signs (fun _ => false) box27788_2_gram6_right = true :=
  Tree.checkToFrom_close_eq box27788_2_gram8_run (by decide +kernel)

def box27788_2_gram6 : Tree 12 := .split 0 0x0 4 8 (-63944038409649) box27788_2_gram7 box27788_2_gram8
private theorem box27788_2_gram6_checked : box27788_2_gram6.checkToFrom row27788Orientation.signs (fun _ => false) box27788_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box27788_2_gram6_run box27788_2_gram6_left_eq box27788_2_gram6_right_eq box27788_2_gram7_checked box27788_2_gram8_checked

def box27788_2_gram4 : Tree 12 := .split 1 0xb487 3 4 (123574500143394) box27788_2_gram5 box27788_2_gram6
private theorem box27788_2_gram4_checked : box27788_2_gram4.checkToFrom row27788Orientation.signs (fun _ => false) box27788_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27788_2_gram4_run box27788_2_gram4_left_eq box27788_2_gram4_right_eq box27788_2_gram5_checked box27788_2_gram6_checked

def box27788_2_gram0 : Tree 12 := .split 7 0x2130321021303210b18343902130 4 8 (-107402359462357) box27788_2_gram1 box27788_2_gram4
private theorem box27788_2_gram0_checked : box27788_2_gram0.checkToFrom row27788Orientation.signs (fun _ => false) box27788_2_start = true :=
  Tree.checkToFrom_split_eq box27788_2_gram0_run box27788_2_gram0_left_eq box27788_2_gram0_right_eq box27788_2_gram1_checked box27788_2_gram4_checked

def box27788_2 : CoherenceTree 12 := .box box27788_2_gram0

theorem box27788_2_checked : box27788_2.withAngles row27788Pattern row27788Orientation.signs row27788Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27788Pattern) (s := row27788Orientation.signs) (cuts := row27788Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box27788_2_gram0)
    box27788_2_start_eq box27788_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
