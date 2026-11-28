module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26394Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part108.Row26394Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26394 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26394_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26394Pattern row26394Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box26394_8_start : Option (Grid 12) := box26394_8_startRows.map Grid.ofRows
private theorem box26394_8_start_eq : (some (angleStart row26394Pattern row26394Cuts (209329421742506, 209698857649439))) = box26394_8_start := by decide +kernel

private def box26394_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_8_start.bind (run row26394Orientation.signs 8 0x8273807332107398216073a9a3989043))).map Grid.toRows)
private def box26394_8_gram0_run0 : Option (Grid 12) := box26394_8_gram0_run0Rows.map Grid.ofRows
private theorem box26394_8_gram0_run0_eq : (box26394_8_start.bind (run row26394Orientation.signs 8 0x8273807332107398216073a9a3989043)) = box26394_8_gram0_run0 := by decide +kernel

private theorem box26394_8_gram0_run : box26394_8_start.bind (run row26394Orientation.signs 8 0x8273807332107398216073a9a3989043) = box26394_8_gram0_run0 :=
  box26394_8_gram0_run0_eq

private def box26394_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_8_gram0_run0 0 0 4 8 (99692361451486) false).map Grid.toRows)
private def box26394_8_gram0_left : Option (Grid 12) := box26394_8_gram0_leftRows.map Grid.ofRows
private theorem box26394_8_gram0_left_eq : splitChild? row26394Orientation.signs box26394_8_gram0_run0 0 0 4 8 (99692361451486) false = box26394_8_gram0_left := by decide +kernel

private def box26394_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_8_gram0_run0 0 0 4 8 (99692361451486) true).map Grid.toRows)
private def box26394_8_gram0_right : Option (Grid 12) := box26394_8_gram0_rightRows.map Grid.ofRows
private theorem box26394_8_gram0_right_eq : splitChild? row26394Orientation.signs box26394_8_gram0_run0 0 0 4 8 (99692361451486) true = box26394_8_gram0_right := by decide +kernel

private def box26394_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_8_gram0_left.bind (run row26394Orientation.signs 18 0x82979281829792819184914090722130829792a332a07130a098a0879084908370838043))).map Grid.toRows)
private def box26394_8_gram1_run0 : Option (Grid 12) := box26394_8_gram1_run0Rows.map Grid.ofRows
private theorem box26394_8_gram1_run0_eq : (box26394_8_gram0_left.bind (run row26394Orientation.signs 18 0x82979281829792819184914090722130829792a332a07130a098a0879084908370838043)) = box26394_8_gram1_run0 := by decide +kernel

private theorem box26394_8_gram1_run : box26394_8_gram0_left.bind (run row26394Orientation.signs 18 0x82979281829792819184914090722130829792a332a07130a098a0879084908370838043) = box26394_8_gram1_run0 :=
  box26394_8_gram1_run0_eq

private def box26394_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_8_gram1_run0 0 0 4 8 (66723122514189) false).map Grid.toRows)
private def box26394_8_gram1_left : Option (Grid 12) := box26394_8_gram1_leftRows.map Grid.ofRows
private theorem box26394_8_gram1_left_eq : splitChild? row26394Orientation.signs box26394_8_gram1_run0 0 0 4 8 (66723122514189) false = box26394_8_gram1_left := by decide +kernel

private def box26394_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_8_gram1_run0 0 0 4 8 (66723122514189) true).map Grid.toRows)
private def box26394_8_gram1_right : Option (Grid 12) := box26394_8_gram1_rightRows.map Grid.ofRows
private theorem box26394_8_gram1_right_eq : splitChild? row26394Orientation.signs box26394_8_gram1_run0 0 0 4 8 (66723122514189) true = box26394_8_gram1_right := by decide +kernel

private def box26394_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_8_gram1_left.bind (run row26394Orientation.signs 5 0x80949084804390729281))).map Grid.toRows)
private def box26394_8_gram2_run0 : Option (Grid 12) := box26394_8_gram2_run0Rows.map Grid.ofRows
private theorem box26394_8_gram2_run0_eq : (box26394_8_gram1_left.bind (run row26394Orientation.signs 5 0x80949084804390729281)) = box26394_8_gram2_run0 := by decide +kernel

private theorem box26394_8_gram2_run : box26394_8_gram1_left.bind (run row26394Orientation.signs 5 0x80949084804390729281) = box26394_8_gram2_run0 :=
  box26394_8_gram2_run0_eq

def box26394_8_gram2 : Tree 12 := .close 5 0x80949084804390729281
private theorem box26394_8_gram2_checked : box26394_8_gram2.checkToFrom row26394Orientation.signs (fun _ => false) box26394_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box26394_8_gram2_run (by decide +kernel)

private def box26394_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_8_gram1_right.bind (run row26394Orientation.signs 13 0x8420429882978094907292814281827121807198219881438043))).map Grid.toRows)
private def box26394_8_gram3_run0 : Option (Grid 12) := box26394_8_gram3_run0Rows.map Grid.ofRows
private theorem box26394_8_gram3_run0_eq : (box26394_8_gram1_right.bind (run row26394Orientation.signs 13 0x8420429882978094907292814281827121807198219881438043)) = box26394_8_gram3_run0 := by decide +kernel

private theorem box26394_8_gram3_run : box26394_8_gram1_right.bind (run row26394Orientation.signs 13 0x8420429882978094907292814281827121807198219881438043) = box26394_8_gram3_run0 :=
  box26394_8_gram3_run0_eq

def box26394_8_gram3 : Tree 12 := .close 13 0x8420429882978094907292814281827121807198219881438043
private theorem box26394_8_gram3_checked : box26394_8_gram3.checkToFrom row26394Orientation.signs (fun _ => false) box26394_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box26394_8_gram3_run (by decide +kernel)

def box26394_8_gram1 : Tree 12 := .split 18 0x82979281829792819184914090722130829792a332a07130a098a0879084908370838043 4 8 (66723122514189) box26394_8_gram2 box26394_8_gram3
private theorem box26394_8_gram1_checked : box26394_8_gram1.checkToFrom row26394Orientation.signs (fun _ => false) box26394_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box26394_8_gram1_run box26394_8_gram1_left_eq box26394_8_gram1_right_eq box26394_8_gram2_checked box26394_8_gram3_checked

private def box26394_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_8_gram0_right.bind (run row26394Orientation.signs 2 0x90838043))).map Grid.toRows)
private def box26394_8_gram4_run0 : Option (Grid 12) := box26394_8_gram4_run0Rows.map Grid.ofRows
private theorem box26394_8_gram4_run0_eq : (box26394_8_gram0_right.bind (run row26394Orientation.signs 2 0x90838043)) = box26394_8_gram4_run0 := by decide +kernel

private theorem box26394_8_gram4_run : box26394_8_gram0_right.bind (run row26394Orientation.signs 2 0x90838043) = box26394_8_gram4_run0 :=
  box26394_8_gram4_run0_eq

private def box26394_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_8_gram4_run0 0 0 4 8 (131932980916225) false).map Grid.toRows)
private def box26394_8_gram4_left : Option (Grid 12) := box26394_8_gram4_leftRows.map Grid.ofRows
private theorem box26394_8_gram4_left_eq : splitChild? row26394Orientation.signs box26394_8_gram4_run0 0 0 4 8 (131932980916225) false = box26394_8_gram4_left := by decide +kernel

private def box26394_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_8_gram4_run0 0 0 4 8 (131932980916225) true).map Grid.toRows)
private def box26394_8_gram4_right : Option (Grid 12) := box26394_8_gram4_rightRows.map Grid.ofRows
private theorem box26394_8_gram4_right_eq : splitChild? row26394Orientation.signs box26394_8_gram4_run0 0 0 4 8 (131932980916225) true = box26394_8_gram4_right := by decide +kernel

private def box26394_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_8_gram4_left.bind (run row26394Orientation.signs 13 0x86b1b1a5ba81a182829792802180829792808297928081438043))).map Grid.toRows)
private def box26394_8_gram5_run0 : Option (Grid 12) := box26394_8_gram5_run0Rows.map Grid.ofRows
private theorem box26394_8_gram5_run0_eq : (box26394_8_gram4_left.bind (run row26394Orientation.signs 13 0x86b1b1a5ba81a182829792802180829792808297928081438043)) = box26394_8_gram5_run0 := by decide +kernel

private theorem box26394_8_gram5_run : box26394_8_gram4_left.bind (run row26394Orientation.signs 13 0x86b1b1a5ba81a182829792802180829792808297928081438043) = box26394_8_gram5_run0 :=
  box26394_8_gram5_run0_eq

private def box26394_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_8_gram5_run0 0 0 4 8 (115812671183855) false).map Grid.toRows)
private def box26394_8_gram5_left : Option (Grid 12) := box26394_8_gram5_leftRows.map Grid.ofRows
private theorem box26394_8_gram5_left_eq : splitChild? row26394Orientation.signs box26394_8_gram5_run0 0 0 4 8 (115812671183855) false = box26394_8_gram5_left := by decide +kernel

private def box26394_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26394Orientation.signs box26394_8_gram5_run0 0 0 4 8 (115812671183855) true).map Grid.toRows)
private def box26394_8_gram5_right : Option (Grid 12) := box26394_8_gram5_rightRows.map Grid.ofRows
private theorem box26394_8_gram5_right_eq : splitChild? row26394Orientation.signs box26394_8_gram5_run0 0 0 4 8 (115812671183855) true = box26394_8_gram5_right := by decide +kernel

private def box26394_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_8_gram5_left.bind (run row26394Orientation.signs 16 0x846286b1428186718271762121807198b1757194918471846184748381438043))).map Grid.toRows)
private def box26394_8_gram6_run0 : Option (Grid 12) := box26394_8_gram6_run0Rows.map Grid.ofRows
private theorem box26394_8_gram6_run0_eq : (box26394_8_gram5_left.bind (run row26394Orientation.signs 16 0x846286b1428186718271762121807198b1757194918471846184748381438043)) = box26394_8_gram6_run0 := by decide +kernel

private theorem box26394_8_gram6_run : box26394_8_gram5_left.bind (run row26394Orientation.signs 16 0x846286b1428186718271762121807198b1757194918471846184748381438043) = box26394_8_gram6_run0 :=
  box26394_8_gram6_run0_eq

def box26394_8_gram6 : Tree 12 := .close 16 0x846286b1428186718271762121807198b1757194918471846184748381438043
private theorem box26394_8_gram6_checked : box26394_8_gram6.checkToFrom row26394Orientation.signs (fun _ => false) box26394_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box26394_8_gram6_run (by decide +kernel)

private def box26394_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_8_gram5_right.bind (run row26394Orientation.signs 15 0x742042b6b481b2818271218071987098b175918471847483718381438043))).map Grid.toRows)
private def box26394_8_gram7_run0 : Option (Grid 12) := box26394_8_gram7_run0Rows.map Grid.ofRows
private theorem box26394_8_gram7_run0_eq : (box26394_8_gram5_right.bind (run row26394Orientation.signs 15 0x742042b6b481b2818271218071987098b175918471847483718381438043)) = box26394_8_gram7_run0 := by decide +kernel

private theorem box26394_8_gram7_run : box26394_8_gram5_right.bind (run row26394Orientation.signs 15 0x742042b6b481b2818271218071987098b175918471847483718381438043) = box26394_8_gram7_run0 :=
  box26394_8_gram7_run0_eq

def box26394_8_gram7 : Tree 12 := .close 15 0x742042b6b481b2818271218071987098b175918471847483718381438043
private theorem box26394_8_gram7_checked : box26394_8_gram7.checkToFrom row26394Orientation.signs (fun _ => false) box26394_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box26394_8_gram7_run (by decide +kernel)

def box26394_8_gram5 : Tree 12 := .split 13 0x86b1b1a5ba81a182829792802180829792808297928081438043 4 8 (115812671183855) box26394_8_gram6 box26394_8_gram7
private theorem box26394_8_gram5_checked : box26394_8_gram5.checkToFrom row26394Orientation.signs (fun _ => false) box26394_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box26394_8_gram5_run box26394_8_gram5_left_eq box26394_8_gram5_right_eq box26394_8_gram6_checked box26394_8_gram7_checked

private def box26394_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26394_8_gram4_right.bind (run row26394Orientation.signs 1 0x9084))).map Grid.toRows)
private def box26394_8_gram8_run0 : Option (Grid 12) := box26394_8_gram8_run0Rows.map Grid.ofRows
private theorem box26394_8_gram8_run0_eq : (box26394_8_gram4_right.bind (run row26394Orientation.signs 1 0x9084)) = box26394_8_gram8_run0 := by decide +kernel

private theorem box26394_8_gram8_run : box26394_8_gram4_right.bind (run row26394Orientation.signs 1 0x9084) = box26394_8_gram8_run0 :=
  box26394_8_gram8_run0_eq

def box26394_8_gram8 : Tree 12 := .close 1 0x9084
private theorem box26394_8_gram8_checked : box26394_8_gram8.checkToFrom row26394Orientation.signs (fun _ => false) box26394_8_gram4_right = true :=
  Tree.checkToFrom_close_eq box26394_8_gram8_run (by decide +kernel)

def box26394_8_gram4 : Tree 12 := .split 2 0x90838043 4 8 (131932980916225) box26394_8_gram5 box26394_8_gram8
private theorem box26394_8_gram4_checked : box26394_8_gram4.checkToFrom row26394Orientation.signs (fun _ => false) box26394_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box26394_8_gram4_run box26394_8_gram4_left_eq box26394_8_gram4_right_eq box26394_8_gram5_checked box26394_8_gram8_checked

def box26394_8_gram0 : Tree 12 := .split 8 0x8273807332107398216073a9a3989043 4 8 (99692361451486) box26394_8_gram1 box26394_8_gram4
private theorem box26394_8_gram0_checked : box26394_8_gram0.checkToFrom row26394Orientation.signs (fun _ => false) box26394_8_start = true :=
  Tree.checkToFrom_split_eq box26394_8_gram0_run box26394_8_gram0_left_eq box26394_8_gram0_right_eq box26394_8_gram1_checked box26394_8_gram4_checked

def box26394_8 : CoherenceTree 12 := .box box26394_8_gram0

theorem box26394_8_checked : box26394_8.withAngles row26394Pattern row26394Orientation.signs row26394Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26394Pattern) (s := row26394Orientation.signs) (cuts := row26394Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box26394_8_gram0)
    box26394_8_start_eq box26394_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
