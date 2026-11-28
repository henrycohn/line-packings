module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20986Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part75.Row20986Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 20986 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box20986_7_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row20986Pattern row20986Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box20986_7_start : Option (Grid 12) := box20986_7_startRows.map Grid.ofRows
private theorem box20986_7_start_eq : (some (angleStart row20986Pattern row20986Cuts (208959985835573, 209329421742506))) = box20986_7_start := by decide +kernel

private def box20986_7_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_7_start.bind (run row20986Orientation.signs 27 0x2153823021303210b0832153804384535481213032108453215354815471b4758475b375b17592734253715363403240614021306310))).map Grid.toRows)
private def box20986_7_gram0_run0 : Option (Grid 12) := box20986_7_gram0_run0Rows.map Grid.ofRows
private theorem box20986_7_gram0_run0_eq : (box20986_7_start.bind (run row20986Orientation.signs 27 0x2153823021303210b0832153804384535481213032108453215354815471b4758475b375b17592734253715363403240614021306310)) = box20986_7_gram0_run0 := by decide +kernel

private theorem box20986_7_gram0_run : box20986_7_start.bind (run row20986Orientation.signs 27 0x2153823021303210b0832153804384535481213032108453215354815471b4758475b375b17592734253715363403240614021306310) = box20986_7_gram0_run0 :=
  box20986_7_gram0_run0_eq

private def box20986_7_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_7_gram0_run0 0 0 0 11 (94576255662454) false).map Grid.toRows)
private def box20986_7_gram0_left : Option (Grid 12) := box20986_7_gram0_leftRows.map Grid.ofRows
private theorem box20986_7_gram0_left_eq : splitChild? row20986Orientation.signs box20986_7_gram0_run0 0 0 0 11 (94576255662454) false = box20986_7_gram0_left := by decide +kernel

private def box20986_7_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_7_gram0_run0 0 0 0 11 (94576255662454) true).map Grid.toRows)
private def box20986_7_gram0_right : Option (Grid 12) := box20986_7_gram0_rightRows.map Grid.ofRows
private theorem box20986_7_gram0_right_eq : splitChild? row20986Orientation.signs box20986_7_gram0_run0 0 0 0 11 (94576255662454) true = box20986_7_gram0_right := by decide +kernel

private def box20986_7_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_7_gram0_left.bind (run row20986Orientation.signs 19 0x703250213210215321303210b57321532130321073642153764221303210a0b8215321303210))).map Grid.toRows)
private def box20986_7_gram1_run0 : Option (Grid 12) := box20986_7_gram1_run0Rows.map Grid.ofRows
private theorem box20986_7_gram1_run0_eq : (box20986_7_gram0_left.bind (run row20986Orientation.signs 19 0x703250213210215321303210b57321532130321073642153764221303210a0b8215321303210)) = box20986_7_gram1_run0 := by decide +kernel

private theorem box20986_7_gram1_run : box20986_7_gram0_left.bind (run row20986Orientation.signs 19 0x703250213210215321303210b57321532130321073642153764221303210a0b8215321303210) = box20986_7_gram1_run0 :=
  box20986_7_gram1_run0_eq

private def box20986_7_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_7_gram1_run0 0 0 0 11 (37199672622428) false).map Grid.toRows)
private def box20986_7_gram1_left : Option (Grid 12) := box20986_7_gram1_leftRows.map Grid.ofRows
private theorem box20986_7_gram1_left_eq : splitChild? row20986Orientation.signs box20986_7_gram1_run0 0 0 0 11 (37199672622428) false = box20986_7_gram1_left := by decide +kernel

private def box20986_7_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_7_gram1_run0 0 0 0 11 (37199672622428) true).map Grid.toRows)
private def box20986_7_gram1_right : Option (Grid 12) := box20986_7_gram1_rightRows.map Grid.ofRows
private theorem box20986_7_gram1_right_eq : splitChild? row20986Orientation.signs box20986_7_gram1_run0 0 0 0 11 (37199672622428) true = box20986_7_gram1_right := by decide +kernel

private def box20986_7_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_7_gram1_left.bind (run row20986Orientation.signs 4 0xb593b540b340b430))).map Grid.toRows)
private def box20986_7_gram2_run0 : Option (Grid 12) := box20986_7_gram2_run0Rows.map Grid.ofRows
private theorem box20986_7_gram2_run0_eq : (box20986_7_gram1_left.bind (run row20986Orientation.signs 4 0xb593b540b340b430)) = box20986_7_gram2_run0 := by decide +kernel

private theorem box20986_7_gram2_run : box20986_7_gram1_left.bind (run row20986Orientation.signs 4 0xb593b540b340b430) = box20986_7_gram2_run0 :=
  box20986_7_gram2_run0_eq

def box20986_7_gram2 : Tree 12 := .close 4 0xb593b540b340b430
private theorem box20986_7_gram2_checked : box20986_7_gram2.checkToFrom row20986Orientation.signs (fun _ => false) box20986_7_gram1_left = true :=
  Tree.checkToFrom_close_eq box20986_7_gram2_run (by decide +kernel)

private def box20986_7_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_7_gram1_right.bind (run row20986Orientation.signs 20 0xa0b376b0b6a0b385a0b3b593a3b8b385b593b385b593a083a732a3b8b385b674b593b640b340b430))).map Grid.toRows)
private def box20986_7_gram3_run0 : Option (Grid 12) := box20986_7_gram3_run0Rows.map Grid.ofRows
private theorem box20986_7_gram3_run0_eq : (box20986_7_gram1_right.bind (run row20986Orientation.signs 20 0xa0b376b0b6a0b385a0b3b593a3b8b385b593b385b593a083a732a3b8b385b674b593b640b340b430)) = box20986_7_gram3_run0 := by decide +kernel

private theorem box20986_7_gram3_run : box20986_7_gram1_right.bind (run row20986Orientation.signs 20 0xa0b376b0b6a0b385a0b3b593a3b8b385b593b385b593a083a732a3b8b385b674b593b640b340b430) = box20986_7_gram3_run0 :=
  box20986_7_gram3_run0_eq

private def box20986_7_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_7_gram3_run0 0 0 0 7 (80763580617739) false).map Grid.toRows)
private def box20986_7_gram3_left : Option (Grid 12) := box20986_7_gram3_leftRows.map Grid.ofRows
private theorem box20986_7_gram3_left_eq : splitChild? row20986Orientation.signs box20986_7_gram3_run0 0 0 0 7 (80763580617739) false = box20986_7_gram3_left := by decide +kernel

private def box20986_7_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_7_gram3_run0 0 0 0 7 (80763580617739) true).map Grid.toRows)
private def box20986_7_gram3_right : Option (Grid 12) := box20986_7_gram3_rightRows.map Grid.ofRows
private theorem box20986_7_gram3_right_eq : splitChild? row20986Orientation.signs box20986_7_gram3_run0 0 0 0 7 (80763580617739) true = box20986_7_gram3_right := by decide +kernel

private def box20986_7_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_7_gram3_left.bind (run row20986Orientation.signs 2 0xb6707640))).map Grid.toRows)
private def box20986_7_gram4_run0 : Option (Grid 12) := box20986_7_gram4_run0Rows.map Grid.ofRows
private theorem box20986_7_gram4_run0_eq : (box20986_7_gram3_left.bind (run row20986Orientation.signs 2 0xb6707640)) = box20986_7_gram4_run0 := by decide +kernel

private theorem box20986_7_gram4_run : box20986_7_gram3_left.bind (run row20986Orientation.signs 2 0xb6707640) = box20986_7_gram4_run0 :=
  box20986_7_gram4_run0_eq

def box20986_7_gram4 : Tree 12 := .close 2 0xb6707640
private theorem box20986_7_gram4_checked : box20986_7_gram4.checkToFrom row20986Orientation.signs (fun _ => false) box20986_7_gram3_left = true :=
  Tree.checkToFrom_close_eq box20986_7_gram4_run (by decide +kernel)

private def box20986_7_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_7_gram3_right.bind (run row20986Orientation.signs 16 0xa074a7647062a7b076b0b6a0b670a46060baa0b6607276b0b6a0b67060bab670))).map Grid.toRows)
private def box20986_7_gram5_run0 : Option (Grid 12) := box20986_7_gram5_run0Rows.map Grid.ofRows
private theorem box20986_7_gram5_run0_eq : (box20986_7_gram3_right.bind (run row20986Orientation.signs 16 0xa074a7647062a7b076b0b6a0b670a46060baa0b6607276b0b6a0b67060bab670)) = box20986_7_gram5_run0 := by decide +kernel

private theorem box20986_7_gram5_run : box20986_7_gram3_right.bind (run row20986Orientation.signs 16 0xa074a7647062a7b076b0b6a0b670a46060baa0b6607276b0b6a0b67060bab670) = box20986_7_gram5_run0 :=
  box20986_7_gram5_run0_eq

def box20986_7_gram5 : Tree 12 := .close 16 0xa074a7647062a7b076b0b6a0b670a46060baa0b6607276b0b6a0b67060bab670
private theorem box20986_7_gram5_checked : box20986_7_gram5.checkToFrom row20986Orientation.signs (fun _ => false) box20986_7_gram3_right = true :=
  Tree.checkToFrom_close_eq box20986_7_gram5_run (by decide +kernel)

def box20986_7_gram3 : Tree 12 := .split 20 0xa0b376b0b6a0b385a0b3b593a3b8b385b593b385b593a083a732a3b8b385b674b593b640b340b430 0 7 (80763580617739) box20986_7_gram4 box20986_7_gram5
private theorem box20986_7_gram3_checked : box20986_7_gram3.checkToFrom row20986Orientation.signs (fun _ => false) box20986_7_gram1_right = true :=
  Tree.checkToFrom_split_eq box20986_7_gram3_run box20986_7_gram3_left_eq box20986_7_gram3_right_eq box20986_7_gram4_checked box20986_7_gram5_checked

def box20986_7_gram1 : Tree 12 := .split 19 0x703250213210215321303210b57321532130321073642153764221303210a0b8215321303210 0 11 (37199672622428) box20986_7_gram2 box20986_7_gram3
private theorem box20986_7_gram1_checked : box20986_7_gram1.checkToFrom row20986Orientation.signs (fun _ => false) box20986_7_gram0_left = true :=
  Tree.checkToFrom_split_eq box20986_7_gram1_run box20986_7_gram1_left_eq box20986_7_gram1_right_eq box20986_7_gram2_checked box20986_7_gram3_checked

private def box20986_7_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_7_gram0_right.bind (run row20986Orientation.signs 4 0x3210703221303210))).map Grid.toRows)
private def box20986_7_gram6_run0 : Option (Grid 12) := box20986_7_gram6_run0Rows.map Grid.ofRows
private theorem box20986_7_gram6_run0_eq : (box20986_7_gram0_right.bind (run row20986Orientation.signs 4 0x3210703221303210)) = box20986_7_gram6_run0 := by decide +kernel

private theorem box20986_7_gram6_run : box20986_7_gram0_right.bind (run row20986Orientation.signs 4 0x3210703221303210) = box20986_7_gram6_run0 :=
  box20986_7_gram6_run0_eq

private def box20986_7_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_7_gram6_run0 0 0 0 11 (151952838702480) false).map Grid.toRows)
private def box20986_7_gram6_left : Option (Grid 12) := box20986_7_gram6_leftRows.map Grid.ofRows
private theorem box20986_7_gram6_left_eq : splitChild? row20986Orientation.signs box20986_7_gram6_run0 0 0 0 11 (151952838702480) false = box20986_7_gram6_left := by decide +kernel

private def box20986_7_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_7_gram6_run0 0 0 0 11 (151952838702480) true).map Grid.toRows)
private def box20986_7_gram6_right : Option (Grid 12) := box20986_7_gram6_rightRows.map Grid.ofRows
private theorem box20986_7_gram6_right_eq : splitChild? row20986Orientation.signs box20986_7_gram6_run0 0 0 0 11 (151952838702480) true = box20986_7_gram6_right := by decide +kernel

private theorem box20986_7_gram7_run : box20986_7_gram6_left.bind (run row20986Orientation.signs 0 0x0) = box20986_7_gram6_left :=
  run_from_zero row20986Orientation.signs 0 box20986_7_gram6_left

private def box20986_7_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_7_gram6_left 0 0 0 7 (80763580617739) false).map Grid.toRows)
private def box20986_7_gram7_left : Option (Grid 12) := box20986_7_gram7_leftRows.map Grid.ofRows
private theorem box20986_7_gram7_left_eq : splitChild? row20986Orientation.signs box20986_7_gram6_left 0 0 0 7 (80763580617739) false = box20986_7_gram7_left := by decide +kernel

private def box20986_7_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_7_gram6_left 0 0 0 7 (80763580617739) true).map Grid.toRows)
private def box20986_7_gram7_right : Option (Grid 12) := box20986_7_gram7_rightRows.map Grid.ofRows
private theorem box20986_7_gram7_right_eq : splitChild? row20986Orientation.signs box20986_7_gram6_left 0 0 0 7 (80763580617739) true = box20986_7_gram7_right := by decide +kernel

private def box20986_7_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_7_gram7_left.bind (run row20986Orientation.signs 3 0x754171407130))).map Grid.toRows)
private def box20986_7_gram8_run0 : Option (Grid 12) := box20986_7_gram8_run0Rows.map Grid.ofRows
private theorem box20986_7_gram8_run0_eq : (box20986_7_gram7_left.bind (run row20986Orientation.signs 3 0x754171407130)) = box20986_7_gram8_run0 := by decide +kernel

private theorem box20986_7_gram8_run : box20986_7_gram7_left.bind (run row20986Orientation.signs 3 0x754171407130) = box20986_7_gram8_run0 :=
  box20986_7_gram8_run0_eq

def box20986_7_gram8 : Tree 12 := .close 3 0x754171407130
private theorem box20986_7_gram8_checked : box20986_7_gram8.checkToFrom row20986Orientation.signs (fun _ => false) box20986_7_gram7_left = true :=
  Tree.checkToFrom_close_eq box20986_7_gram8_run (by decide +kernel)

private def box20986_7_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_7_gram7_right.bind (run row20986Orientation.signs 2 0x73647640))).map Grid.toRows)
private def box20986_7_gram9_run0 : Option (Grid 12) := box20986_7_gram9_run0Rows.map Grid.ofRows
private theorem box20986_7_gram9_run0_eq : (box20986_7_gram7_right.bind (run row20986Orientation.signs 2 0x73647640)) = box20986_7_gram9_run0 := by decide +kernel

private theorem box20986_7_gram9_run : box20986_7_gram7_right.bind (run row20986Orientation.signs 2 0x73647640) = box20986_7_gram9_run0 :=
  box20986_7_gram9_run0_eq

private def box20986_7_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_7_gram9_run0 0 0 0 11 (123264547182467) false).map Grid.toRows)
private def box20986_7_gram9_left : Option (Grid 12) := box20986_7_gram9_leftRows.map Grid.ofRows
private theorem box20986_7_gram9_left_eq : splitChild? row20986Orientation.signs box20986_7_gram9_run0 0 0 0 11 (123264547182467) false = box20986_7_gram9_left := by decide +kernel

private def box20986_7_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_7_gram9_run0 0 0 0 11 (123264547182467) true).map Grid.toRows)
private def box20986_7_gram9_right : Option (Grid 12) := box20986_7_gram9_rightRows.map Grid.ofRows
private theorem box20986_7_gram9_right_eq : splitChild? row20986Orientation.signs box20986_7_gram9_run0 0 0 0 11 (123264547182467) true = box20986_7_gram9_right := by decide +kernel

private def box20986_7_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_7_gram9_left.bind (run row20986Orientation.signs 3 0xa0b8b672b270))).map Grid.toRows)
private def box20986_7_gram10_run0 : Option (Grid 12) := box20986_7_gram10_run0Rows.map Grid.ofRows
private theorem box20986_7_gram10_run0_eq : (box20986_7_gram9_left.bind (run row20986Orientation.signs 3 0xa0b8b672b270)) = box20986_7_gram10_run0 := by decide +kernel

private theorem box20986_7_gram10_run : box20986_7_gram9_left.bind (run row20986Orientation.signs 3 0xa0b8b672b270) = box20986_7_gram10_run0 :=
  box20986_7_gram10_run0_eq

private def box20986_7_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_7_gram10_run0 0 0 0 7 (104786611511271) false).map Grid.toRows)
private def box20986_7_gram10_left : Option (Grid 12) := box20986_7_gram10_leftRows.map Grid.ofRows
private theorem box20986_7_gram10_left_eq : splitChild? row20986Orientation.signs box20986_7_gram10_run0 0 0 0 7 (104786611511271) false = box20986_7_gram10_left := by decide +kernel

private def box20986_7_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_7_gram10_run0 0 0 0 7 (104786611511271) true).map Grid.toRows)
private def box20986_7_gram10_right : Option (Grid 12) := box20986_7_gram10_rightRows.map Grid.ofRows
private theorem box20986_7_gram10_right_eq : splitChild? row20986Orientation.signs box20986_7_gram10_run0 0 0 0 7 (104786611511271) true = box20986_7_gram10_right := by decide +kernel

private def box20986_7_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_7_gram10_left.bind (run row20986Orientation.signs 32 0xba54b593b573a573a763a46376325341a7b0a4b0b47054707540b430541063baa7b9a0b997b8a3b893b890b8a79880b787b5b3855074b593b57387535471537150717541b670b3707640734071407130))).map Grid.toRows)
private def box20986_7_gram11_run0 : Option (Grid 12) := box20986_7_gram11_run0Rows.map Grid.ofRows
private theorem box20986_7_gram11_run0_eq : (box20986_7_gram10_left.bind (run row20986Orientation.signs 32 0xba54b593b573a573a763a46376325341a7b0a4b0b47054707540b430541063baa7b9a0b997b8a3b893b890b8a79880b787b5b3855074b593b57387535471537150717541b670b3707640734071407130)) = box20986_7_gram11_run0 := by decide +kernel

private def box20986_7_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_7_gram11_run0.bind (run row20986Orientation.signs 8 0xba54b593b573a573a763a46376325341))).map Grid.toRows)
private def box20986_7_gram11_run32 : Option (Grid 12) := box20986_7_gram11_run32Rows.map Grid.ofRows
private theorem box20986_7_gram11_run32_eq : (box20986_7_gram11_run0.bind (run row20986Orientation.signs 8 0xba54b593b573a573a763a46376325341)) = box20986_7_gram11_run32 := by decide +kernel

private theorem box20986_7_gram11_run : box20986_7_gram10_left.bind (run row20986Orientation.signs 40 0xba54b593b573a573a763a46376325341a7b0a4b0b47054707540b430541063baa7b9a0b997b8a3b893b890b8a79880b787b5b3855074b593b57387535471537150717541b670b3707640734071407130) = box20986_7_gram11_run32 :=
  run_from_eq row20986Orientation.signs 32 8 0xba54b593b573a573a763a46376325341a7b0a4b0b47054707540b430541063baa7b9a0b997b8a3b893b890b8a79880b787b5b3855074b593b57387535471537150717541b670b3707640734071407130 box20986_7_gram11_run0_eq (box20986_7_gram11_run32_eq)

def box20986_7_gram11 : Tree 12 := .close 40 0xba54b593b573a573a763a46376325341a7b0a4b0b47054707540b430541063baa7b9a0b997b8a3b893b890b8a79880b787b5b3855074b593b57387535471537150717541b670b3707640734071407130
private theorem box20986_7_gram11_checked : box20986_7_gram11.checkToFrom row20986Orientation.signs (fun _ => false) box20986_7_gram10_left = true :=
  Tree.checkToFrom_close_eq box20986_7_gram11_run (by decide +kernel)

private def box20986_7_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_7_gram10_right.bind (run row20986Orientation.signs 15 0xa0b6b6a0b670a0b3a083703232b0b270a3b8b385b593b5736072b3707640))).map Grid.toRows)
private def box20986_7_gram12_run0 : Option (Grid 12) := box20986_7_gram12_run0Rows.map Grid.ofRows
private theorem box20986_7_gram12_run0_eq : (box20986_7_gram10_right.bind (run row20986Orientation.signs 15 0xa0b6b6a0b670a0b3a083703232b0b270a3b8b385b593b5736072b3707640)) = box20986_7_gram12_run0 := by decide +kernel

private theorem box20986_7_gram12_run : box20986_7_gram10_right.bind (run row20986Orientation.signs 15 0xa0b6b6a0b670a0b3a083703232b0b270a3b8b385b593b5736072b3707640) = box20986_7_gram12_run0 :=
  box20986_7_gram12_run0_eq

def box20986_7_gram12 : Tree 12 := .close 15 0xa0b6b6a0b670a0b3a083703232b0b270a3b8b385b593b5736072b3707640
private theorem box20986_7_gram12_checked : box20986_7_gram12.checkToFrom row20986Orientation.signs (fun _ => false) box20986_7_gram10_right = true :=
  Tree.checkToFrom_close_eq box20986_7_gram12_run (by decide +kernel)

def box20986_7_gram10 : Tree 12 := .split 3 0xa0b8b672b270 0 7 (104786611511271) box20986_7_gram11 box20986_7_gram12
private theorem box20986_7_gram10_checked : box20986_7_gram10.checkToFrom row20986Orientation.signs (fun _ => false) box20986_7_gram9_left = true :=
  Tree.checkToFrom_split_eq box20986_7_gram10_run box20986_7_gram10_left_eq box20986_7_gram10_right_eq box20986_7_gram11_checked box20986_7_gram12_checked

private def box20986_7_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_7_gram9_right.bind (run row20986Orientation.signs 4 0xb130b672b270b640))).map Grid.toRows)
private def box20986_7_gram13_run0 : Option (Grid 12) := box20986_7_gram13_run0Rows.map Grid.ofRows
private theorem box20986_7_gram13_run0_eq : (box20986_7_gram9_right.bind (run row20986Orientation.signs 4 0xb130b672b270b640)) = box20986_7_gram13_run0 := by decide +kernel

private theorem box20986_7_gram13_run : box20986_7_gram9_right.bind (run row20986Orientation.signs 4 0xb130b672b270b640) = box20986_7_gram13_run0 :=
  box20986_7_gram13_run0_eq

private def box20986_7_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_7_gram13_run0 0 0 0 7 (104786611511271) false).map Grid.toRows)
private def box20986_7_gram13_left : Option (Grid 12) := box20986_7_gram13_leftRows.map Grid.ofRows
private theorem box20986_7_gram13_left_eq : splitChild? row20986Orientation.signs box20986_7_gram13_run0 0 0 0 7 (104786611511271) false = box20986_7_gram13_left := by decide +kernel

private def box20986_7_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_7_gram13_run0 0 0 0 7 (104786611511271) true).map Grid.toRows)
private def box20986_7_gram13_right : Option (Grid 12) := box20986_7_gram13_rightRows.map Grid.ofRows
private theorem box20986_7_gram13_right_eq : splitChild? row20986Orientation.signs box20986_7_gram13_run0 0 0 0 7 (104786611511271) true = box20986_7_gram13_right := by decide +kernel

private def box20986_7_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_7_gram13_left.bind (run row20986Orientation.signs 10 0xb07373b8b3858753b5717541b370734071407130))).map Grid.toRows)
private def box20986_7_gram14_run0 : Option (Grid 12) := box20986_7_gram14_run0Rows.map Grid.ofRows
private theorem box20986_7_gram14_run0_eq : (box20986_7_gram13_left.bind (run row20986Orientation.signs 10 0xb07373b8b3858753b5717541b370734071407130)) = box20986_7_gram14_run0 := by decide +kernel

private theorem box20986_7_gram14_run : box20986_7_gram13_left.bind (run row20986Orientation.signs 10 0xb07373b8b3858753b5717541b370734071407130) = box20986_7_gram14_run0 :=
  box20986_7_gram14_run0_eq

def box20986_7_gram14 : Tree 12 := .close 10 0xb07373b8b3858753b5717541b370734071407130
private theorem box20986_7_gram14_checked : box20986_7_gram14.checkToFrom row20986Orientation.signs (fun _ => false) box20986_7_gram13_left = true :=
  Tree.checkToFrom_close_eq box20986_7_gram14_run (by decide +kernel)

private def box20986_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_7_gram13_right.bind (run row20986Orientation.signs 32 0xa1b8b160b6a1a5b9a1b9a1b8b5739173b160b32097b8703287b1b6a1b2703270b160b1302130b320a1b9a1b89173875375327032b6a1b2703270b1607140b130b32097b88753825375327032b6a1b2703270a1b9a1b8917397b887537532703287b132707140b130b3207364b670b270634061406072703287b0327076407320))).map Grid.toRows)
private def box20986_7_gram15_run0 : Option (Grid 12) := box20986_7_gram15_run0Rows.map Grid.ofRows
private theorem box20986_7_gram15_run0_eq : (box20986_7_gram13_right.bind (run row20986Orientation.signs 32 0xa1b8b160b6a1a5b9a1b9a1b8b5739173b160b32097b8703287b1b6a1b2703270b160b1302130b320a1b9a1b89173875375327032b6a1b2703270b1607140b130b32097b88753825375327032b6a1b2703270a1b9a1b8917397b887537532703287b132707140b130b3207364b670b270634061406072703287b0327076407320)) = box20986_7_gram15_run0 := by decide +kernel

private def box20986_7_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_7_gram15_run0.bind (run row20986Orientation.signs 32 0xa1b8b160b6a1a5b9a1b9a1b8b5739173b160b32097b8703287b1b6a1b2703270b160b1302130b320a1b9a1b89173875375327032b6a1b2703270b1607140b130))).map Grid.toRows)
private def box20986_7_gram15_run32 : Option (Grid 12) := box20986_7_gram15_run32Rows.map Grid.ofRows
private theorem box20986_7_gram15_run32_eq : (box20986_7_gram15_run0.bind (run row20986Orientation.signs 32 0xa1b8b160b6a1a5b9a1b9a1b8b5739173b160b32097b8703287b1b6a1b2703270b160b1302130b320a1b9a1b89173875375327032b6a1b2703270b1607140b130)) = box20986_7_gram15_run32 := by decide +kernel

private theorem box20986_7_gram15_run : box20986_7_gram13_right.bind (run row20986Orientation.signs 64 0xa1b8b160b6a1a5b9a1b9a1b8b5739173b160b32097b8703287b1b6a1b2703270b160b1302130b320a1b9a1b89173875375327032b6a1b2703270b1607140b130b32097b88753825375327032b6a1b2703270a1b9a1b8917397b887537532703287b132707140b130b3207364b670b270634061406072703287b0327076407320) = box20986_7_gram15_run32 :=
  run_from_eq row20986Orientation.signs 32 32 0xa1b8b160b6a1a5b9a1b9a1b8b5739173b160b32097b8703287b1b6a1b2703270b160b1302130b320a1b9a1b89173875375327032b6a1b2703270b1607140b130b32097b88753825375327032b6a1b2703270a1b9a1b8917397b887537532703287b132707140b130b3207364b670b270634061406072703287b0327076407320 box20986_7_gram15_run0_eq (box20986_7_gram15_run32_eq)

private def box20986_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_7_gram15_run32 0 0 0 11 (137608692942473) false).map Grid.toRows)
private def box20986_7_gram15_left : Option (Grid 12) := box20986_7_gram15_leftRows.map Grid.ofRows
private theorem box20986_7_gram15_left_eq : splitChild? row20986Orientation.signs box20986_7_gram15_run32 0 0 0 11 (137608692942473) false = box20986_7_gram15_left := by decide +kernel

private def box20986_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_7_gram15_run32 0 0 0 11 (137608692942473) true).map Grid.toRows)
private def box20986_7_gram15_right : Option (Grid 12) := box20986_7_gram15_rightRows.map Grid.ofRows
private theorem box20986_7_gram15_right_eq : splitChild? row20986Orientation.signs box20986_7_gram15_run32 0 0 0 11 (137608692942473) true = box20986_7_gram15_right := by decide +kernel

private def box20986_7_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_7_gram15_left.bind (run row20986Orientation.signs 10 0xb1a8a1b6b1a6a1b5b593b38282b0b670b270b160))).map Grid.toRows)
private def box20986_7_gram16_run0 : Option (Grid 12) := box20986_7_gram16_run0Rows.map Grid.ofRows
private theorem box20986_7_gram16_run0_eq : (box20986_7_gram15_left.bind (run row20986Orientation.signs 10 0xb1a8a1b6b1a6a1b5b593b38282b0b670b270b160)) = box20986_7_gram16_run0 := by decide +kernel

private theorem box20986_7_gram16_run : box20986_7_gram15_left.bind (run row20986Orientation.signs 10 0xb1a8a1b6b1a6a1b5b593b38282b0b670b270b160) = box20986_7_gram16_run0 :=
  box20986_7_gram16_run0_eq

def box20986_7_gram16 : Tree 12 := .close 10 0xb1a8a1b6b1a6a1b5b593b38282b0b670b270b160
private theorem box20986_7_gram16_checked : box20986_7_gram16.checkToFrom row20986Orientation.signs (fun _ => false) box20986_7_gram15_left = true :=
  Tree.checkToFrom_close_eq box20986_7_gram16_run (by decide +kernel)

private def box20986_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_7_gram15_right.bind (run row20986Orientation.signs 13 0xb1a8a1b6b1a6a1b5b593b38282b182b032b0b270b340b130b320))).map Grid.toRows)
private def box20986_7_gram17_run0 : Option (Grid 12) := box20986_7_gram17_run0Rows.map Grid.ofRows
private theorem box20986_7_gram17_run0_eq : (box20986_7_gram15_right.bind (run row20986Orientation.signs 13 0xb1a8a1b6b1a6a1b5b593b38282b182b032b0b270b340b130b320)) = box20986_7_gram17_run0 := by decide +kernel

private theorem box20986_7_gram17_run : box20986_7_gram15_right.bind (run row20986Orientation.signs 13 0xb1a8a1b6b1a6a1b5b593b38282b182b032b0b270b340b130b320) = box20986_7_gram17_run0 :=
  box20986_7_gram17_run0_eq

def box20986_7_gram17 : Tree 12 := .close 13 0xb1a8a1b6b1a6a1b5b593b38282b182b032b0b270b340b130b320
private theorem box20986_7_gram17_checked : box20986_7_gram17.checkToFrom row20986Orientation.signs (fun _ => false) box20986_7_gram15_right = true :=
  Tree.checkToFrom_close_eq box20986_7_gram17_run (by decide +kernel)

def box20986_7_gram15 : Tree 12 := .split 64 0xa1b8b160b6a1a5b9a1b9a1b8b5739173b160b32097b8703287b1b6a1b2703270b160b1302130b320a1b9a1b89173875375327032b6a1b2703270b1607140b130b32097b88753825375327032b6a1b2703270a1b9a1b8917397b887537532703287b132707140b130b3207364b670b270634061406072703287b0327076407320 0 11 (137608692942473) box20986_7_gram16 box20986_7_gram17
private theorem box20986_7_gram15_checked : box20986_7_gram15.checkToFrom row20986Orientation.signs (fun _ => false) box20986_7_gram13_right = true :=
  Tree.checkToFrom_split_eq box20986_7_gram15_run box20986_7_gram15_left_eq box20986_7_gram15_right_eq box20986_7_gram16_checked box20986_7_gram17_checked

def box20986_7_gram13 : Tree 12 := .split 4 0xb130b672b270b640 0 7 (104786611511271) box20986_7_gram14 box20986_7_gram15
private theorem box20986_7_gram13_checked : box20986_7_gram13.checkToFrom row20986Orientation.signs (fun _ => false) box20986_7_gram9_right = true :=
  Tree.checkToFrom_split_eq box20986_7_gram13_run box20986_7_gram13_left_eq box20986_7_gram13_right_eq box20986_7_gram14_checked box20986_7_gram15_checked

def box20986_7_gram9 : Tree 12 := .split 2 0x73647640 0 11 (123264547182467) box20986_7_gram10 box20986_7_gram13
private theorem box20986_7_gram9_checked : box20986_7_gram9.checkToFrom row20986Orientation.signs (fun _ => false) box20986_7_gram7_right = true :=
  Tree.checkToFrom_split_eq box20986_7_gram9_run box20986_7_gram9_left_eq box20986_7_gram9_right_eq box20986_7_gram10_checked box20986_7_gram13_checked

def box20986_7_gram7 : Tree 12 := .split 0 0x0 0 7 (80763580617739) box20986_7_gram8 box20986_7_gram9
private theorem box20986_7_gram7_checked : box20986_7_gram7.checkToFrom row20986Orientation.signs (fun _ => false) box20986_7_gram6_left = true :=
  Tree.checkToFrom_split_eq box20986_7_gram7_run box20986_7_gram7_left_eq box20986_7_gram7_right_eq box20986_7_gram8_checked box20986_7_gram9_checked

private theorem box20986_7_gram18_run : box20986_7_gram6_right.bind (run row20986Orientation.signs 0 0x0) = box20986_7_gram6_right :=
  run_from_zero row20986Orientation.signs 0 box20986_7_gram6_right

private def box20986_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_7_gram6_right 0 0 0 7 (80763580617739) false).map Grid.toRows)
private def box20986_7_gram18_left : Option (Grid 12) := box20986_7_gram18_leftRows.map Grid.ofRows
private theorem box20986_7_gram18_left_eq : splitChild? row20986Orientation.signs box20986_7_gram6_right 0 0 0 7 (80763580617739) false = box20986_7_gram18_left := by decide +kernel

private def box20986_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_7_gram6_right 0 0 0 7 (80763580617739) true).map Grid.toRows)
private def box20986_7_gram18_right : Option (Grid 12) := box20986_7_gram18_rightRows.map Grid.ofRows
private theorem box20986_7_gram18_right_eq : splitChild? row20986Orientation.signs box20986_7_gram6_right 0 0 0 7 (80763580617739) true = box20986_7_gram18_right := by decide +kernel

private def box20986_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_7_gram18_left.bind (run row20986Orientation.signs 3 0x754171407130))).map Grid.toRows)
private def box20986_7_gram19_run0 : Option (Grid 12) := box20986_7_gram19_run0Rows.map Grid.ofRows
private theorem box20986_7_gram19_run0_eq : (box20986_7_gram18_left.bind (run row20986Orientation.signs 3 0x754171407130)) = box20986_7_gram19_run0 := by decide +kernel

private theorem box20986_7_gram19_run : box20986_7_gram18_left.bind (run row20986Orientation.signs 3 0x754171407130) = box20986_7_gram19_run0 :=
  box20986_7_gram19_run0_eq

def box20986_7_gram19 : Tree 12 := .close 3 0x754171407130
private theorem box20986_7_gram19_checked : box20986_7_gram19.checkToFrom row20986Orientation.signs (fun _ => false) box20986_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box20986_7_gram19_run (by decide +kernel)

private def box20986_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_7_gram18_right.bind (run row20986Orientation.signs 2 0x73647640))).map Grid.toRows)
private def box20986_7_gram20_run0 : Option (Grid 12) := box20986_7_gram20_run0Rows.map Grid.ofRows
private theorem box20986_7_gram20_run0_eq : (box20986_7_gram18_right.bind (run row20986Orientation.signs 2 0x73647640)) = box20986_7_gram20_run0 := by decide +kernel

private theorem box20986_7_gram20_run : box20986_7_gram18_right.bind (run row20986Orientation.signs 2 0x73647640) = box20986_7_gram20_run0 :=
  box20986_7_gram20_run0_eq

private def box20986_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_7_gram20_run0 0 0 0 11 (180641130222493) false).map Grid.toRows)
private def box20986_7_gram20_left : Option (Grid 12) := box20986_7_gram20_leftRows.map Grid.ofRows
private theorem box20986_7_gram20_left_eq : splitChild? row20986Orientation.signs box20986_7_gram20_run0 0 0 0 11 (180641130222493) false = box20986_7_gram20_left := by decide +kernel

private def box20986_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_7_gram20_run0 0 0 0 11 (180641130222493) true).map Grid.toRows)
private def box20986_7_gram20_right : Option (Grid 12) := box20986_7_gram20_rightRows.map Grid.ofRows
private theorem box20986_7_gram20_right_eq : splitChild? row20986Orientation.signs box20986_7_gram20_run0 0 0 0 11 (180641130222493) true = box20986_7_gram20_right := by decide +kernel

private def box20986_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_7_gram20_left.bind (run row20986Orientation.signs 2 0xb672b270))).map Grid.toRows)
private def box20986_7_gram21_run0 : Option (Grid 12) := box20986_7_gram21_run0Rows.map Grid.ofRows
private theorem box20986_7_gram21_run0_eq : (box20986_7_gram20_left.bind (run row20986Orientation.signs 2 0xb672b270)) = box20986_7_gram21_run0 := by decide +kernel

private theorem box20986_7_gram21_run : box20986_7_gram20_left.bind (run row20986Orientation.signs 2 0xb672b270) = box20986_7_gram21_run0 :=
  box20986_7_gram21_run0_eq

private def box20986_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_7_gram21_run0 0 0 0 7 (104786611511271) false).map Grid.toRows)
private def box20986_7_gram21_left : Option (Grid 12) := box20986_7_gram21_leftRows.map Grid.ofRows
private theorem box20986_7_gram21_left_eq : splitChild? row20986Orientation.signs box20986_7_gram21_run0 0 0 0 7 (104786611511271) false = box20986_7_gram21_left := by decide +kernel

private def box20986_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row20986Orientation.signs box20986_7_gram21_run0 0 0 0 7 (104786611511271) true).map Grid.toRows)
private def box20986_7_gram21_right : Option (Grid 12) := box20986_7_gram21_rightRows.map Grid.ofRows
private theorem box20986_7_gram21_right_eq : splitChild? row20986Orientation.signs box20986_7_gram21_run0 0 0 0 7 (104786611511271) true = box20986_7_gram21_right := by decide +kernel

private def box20986_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_7_gram21_left.bind (run row20986Orientation.signs 7 0x73b887537541b370734071407130))).map Grid.toRows)
private def box20986_7_gram22_run0 : Option (Grid 12) := box20986_7_gram22_run0Rows.map Grid.ofRows
private theorem box20986_7_gram22_run0_eq : (box20986_7_gram21_left.bind (run row20986Orientation.signs 7 0x73b887537541b370734071407130)) = box20986_7_gram22_run0 := by decide +kernel

private theorem box20986_7_gram22_run : box20986_7_gram21_left.bind (run row20986Orientation.signs 7 0x73b887537541b370734071407130) = box20986_7_gram22_run0 :=
  box20986_7_gram22_run0_eq

def box20986_7_gram22 : Tree 12 := .close 7 0x73b887537541b370734071407130
private theorem box20986_7_gram22_checked : box20986_7_gram22.checkToFrom row20986Orientation.signs (fun _ => false) box20986_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box20986_7_gram22_run (by decide +kernel)

private def box20986_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_7_gram21_right.bind (run row20986Orientation.signs 32 0x10a6a076a7b5a1b5b1a5a0b3a593b583b1737532a3b893b853b8b3a8a3b6a1b6b1a6a195b385b593a593a5739173a762a7b1a061b670b370b5a997b8a1b8b375a584a164a293a763a463875392537532703287b13270a3b891b573647032b57187b0634071406140b130b3206072b270327076407320))).map Grid.toRows)
private def box20986_7_gram23_run0 : Option (Grid 12) := box20986_7_gram23_run0Rows.map Grid.ofRows
private theorem box20986_7_gram23_run0_eq : (box20986_7_gram21_right.bind (run row20986Orientation.signs 32 0x10a6a076a7b5a1b5b1a5a0b3a593b583b1737532a3b893b853b8b3a8a3b6a1b6b1a6a195b385b593a593a5739173a762a7b1a061b670b370b5a997b8a1b8b375a584a164a293a763a463875392537532703287b13270a3b891b573647032b57187b0634071406140b130b3206072b270327076407320)) = box20986_7_gram23_run0 := by decide +kernel

private def box20986_7_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_7_gram23_run0.bind (run row20986Orientation.signs 27 0x10a6a076a7b5a1b5b1a5a0b3a593b583b1737532a3b893b853b8b3a8a3b6a1b6b1a6a195b385b593a593a5739173a762a7b1a061b670))).map Grid.toRows)
private def box20986_7_gram23_run32 : Option (Grid 12) := box20986_7_gram23_run32Rows.map Grid.ofRows
private theorem box20986_7_gram23_run32_eq : (box20986_7_gram23_run0.bind (run row20986Orientation.signs 27 0x10a6a076a7b5a1b5b1a5a0b3a593b583b1737532a3b893b853b8b3a8a3b6a1b6b1a6a195b385b593a593a5739173a762a7b1a061b670)) = box20986_7_gram23_run32 := by decide +kernel

private theorem box20986_7_gram23_run : box20986_7_gram21_right.bind (run row20986Orientation.signs 59 0x10a6a076a7b5a1b5b1a5a0b3a593b583b1737532a3b893b853b8b3a8a3b6a1b6b1a6a195b385b593a593a5739173a762a7b1a061b670b370b5a997b8a1b8b375a584a164a293a763a463875392537532703287b13270a3b891b573647032b57187b0634071406140b130b3206072b270327076407320) = box20986_7_gram23_run32 :=
  run_from_eq row20986Orientation.signs 32 27 0x10a6a076a7b5a1b5b1a5a0b3a593b583b1737532a3b893b853b8b3a8a3b6a1b6b1a6a195b385b593a593a5739173a762a7b1a061b670b370b5a997b8a1b8b375a584a164a293a763a463875392537532703287b13270a3b891b573647032b57187b0634071406140b130b3206072b270327076407320 box20986_7_gram23_run0_eq (box20986_7_gram23_run32_eq)

def box20986_7_gram23 : Tree 12 := .close 59 0x10a6a076a7b5a1b5b1a5a0b3a593b583b1737532a3b893b853b8b3a8a3b6a1b6b1a6a195b385b593a593a5739173a762a7b1a061b670b370b5a997b8a1b8b375a584a164a293a763a463875392537532703287b13270a3b891b573647032b57187b0634071406140b130b3206072b270327076407320
private theorem box20986_7_gram23_checked : box20986_7_gram23.checkToFrom row20986Orientation.signs (fun _ => false) box20986_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box20986_7_gram23_run (by decide +kernel)

def box20986_7_gram21 : Tree 12 := .split 2 0xb672b270 0 7 (104786611511271) box20986_7_gram22 box20986_7_gram23
private theorem box20986_7_gram21_checked : box20986_7_gram21.checkToFrom row20986Orientation.signs (fun _ => false) box20986_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box20986_7_gram21_run box20986_7_gram21_left_eq box20986_7_gram21_right_eq box20986_7_gram22_checked box20986_7_gram23_checked

private def box20986_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box20986_7_gram20_right.bind (run row20986Orientation.signs 21 0xb1a6a1b5a195b185a593a583b672b532b251b230b130b320a3b893b8b385b593b532b251b230b130b320))).map Grid.toRows)
private def box20986_7_gram24_run0 : Option (Grid 12) := box20986_7_gram24_run0Rows.map Grid.ofRows
private theorem box20986_7_gram24_run0_eq : (box20986_7_gram20_right.bind (run row20986Orientation.signs 21 0xb1a6a1b5a195b185a593a583b672b532b251b230b130b320a3b893b8b385b593b532b251b230b130b320)) = box20986_7_gram24_run0 := by decide +kernel

private theorem box20986_7_gram24_run : box20986_7_gram20_right.bind (run row20986Orientation.signs 21 0xb1a6a1b5a195b185a593a583b672b532b251b230b130b320a3b893b8b385b593b532b251b230b130b320) = box20986_7_gram24_run0 :=
  box20986_7_gram24_run0_eq

def box20986_7_gram24 : Tree 12 := .close 21 0xb1a6a1b5a195b185a593a583b672b532b251b230b130b320a3b893b8b385b593b532b251b230b130b320
private theorem box20986_7_gram24_checked : box20986_7_gram24.checkToFrom row20986Orientation.signs (fun _ => false) box20986_7_gram20_right = true :=
  Tree.checkToFrom_close_eq box20986_7_gram24_run (by decide +kernel)

def box20986_7_gram20 : Tree 12 := .split 2 0x73647640 0 11 (180641130222493) box20986_7_gram21 box20986_7_gram24
private theorem box20986_7_gram20_checked : box20986_7_gram20.checkToFrom row20986Orientation.signs (fun _ => false) box20986_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box20986_7_gram20_run box20986_7_gram20_left_eq box20986_7_gram20_right_eq box20986_7_gram21_checked box20986_7_gram24_checked

def box20986_7_gram18 : Tree 12 := .split 0 0x0 0 7 (80763580617739) box20986_7_gram19 box20986_7_gram20
private theorem box20986_7_gram18_checked : box20986_7_gram18.checkToFrom row20986Orientation.signs (fun _ => false) box20986_7_gram6_right = true :=
  Tree.checkToFrom_split_eq box20986_7_gram18_run box20986_7_gram18_left_eq box20986_7_gram18_right_eq box20986_7_gram19_checked box20986_7_gram20_checked

def box20986_7_gram6 : Tree 12 := .split 4 0x3210703221303210 0 11 (151952838702480) box20986_7_gram7 box20986_7_gram18
private theorem box20986_7_gram6_checked : box20986_7_gram6.checkToFrom row20986Orientation.signs (fun _ => false) box20986_7_gram0_right = true :=
  Tree.checkToFrom_split_eq box20986_7_gram6_run box20986_7_gram6_left_eq box20986_7_gram6_right_eq box20986_7_gram7_checked box20986_7_gram18_checked

def box20986_7_gram0 : Tree 12 := .split 27 0x2153823021303210b0832153804384535481213032108453215354815471b4758475b375b17592734253715363403240614021306310 0 11 (94576255662454) box20986_7_gram1 box20986_7_gram6
private theorem box20986_7_gram0_checked : box20986_7_gram0.checkToFrom row20986Orientation.signs (fun _ => false) box20986_7_start = true :=
  Tree.checkToFrom_split_eq box20986_7_gram0_run box20986_7_gram0_left_eq box20986_7_gram0_right_eq box20986_7_gram1_checked box20986_7_gram6_checked

def box20986_7 : CoherenceTree 12 := .box box20986_7_gram0

theorem box20986_7_checked : box20986_7.withAngles row20986Pattern row20986Orientation.signs row20986Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row20986Pattern) (s := row20986Orientation.signs) (cuts := row20986Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box20986_7_gram0)
    box20986_7_start_eq box20986_7_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
