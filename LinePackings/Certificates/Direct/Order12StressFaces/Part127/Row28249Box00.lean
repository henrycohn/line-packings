module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part127.Row28249Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 28249 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box28249_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row28249Pattern row28249Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box28249_0_start : Option (Grid 12) := box28249_0_startRows.map Grid.ofRows
private theorem box28249_0_start_eq : (some (angleStart row28249Pattern row28249Cuts (203787883138514, 204157319045446))) = box28249_0_start := by decide +kernel

private def box28249_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_0_start.bind (run row28249Orientation.signs 3 0xa08390318230))).map Grid.toRows)
private def box28249_0_gram0_run0 : Option (Grid 12) := box28249_0_gram0_run0Rows.map Grid.ofRows
private theorem box28249_0_gram0_run0_eq : (box28249_0_start.bind (run row28249Orientation.signs 3 0xa08390318230)) = box28249_0_gram0_run0 := by decide +kernel

private theorem box28249_0_gram0_run : box28249_0_start.bind (run row28249Orientation.signs 3 0xa08390318230) = box28249_0_gram0_run0 :=
  box28249_0_gram0_run0_eq

private def box28249_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_0_gram0_run0 0 0 0 10 (-86886624885711) false).map Grid.toRows)
private def box28249_0_gram0_left : Option (Grid 12) := box28249_0_gram0_leftRows.map Grid.ofRows
private theorem box28249_0_gram0_left_eq : splitChild? row28249Orientation.signs box28249_0_gram0_run0 0 0 0 10 (-86886624885711) false = box28249_0_gram0_left := by decide +kernel

private def box28249_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_0_gram0_run0 0 0 0 10 (-86886624885711) true).map Grid.toRows)
private def box28249_0_gram0_right : Option (Grid 12) := box28249_0_gram0_rightRows.map Grid.ofRows
private theorem box28249_0_gram0_right_eq : splitChild? row28249Orientation.signs box28249_0_gram0_run0 0 0 0 10 (-86886624885711) true = box28249_0_gram0_right := by decide +kernel

private def box28249_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_0_gram0_left.bind (run row28249Orientation.signs 2 0xa091a981))).map Grid.toRows)
private def box28249_0_gram1_run0 : Option (Grid 12) := box28249_0_gram1_run0Rows.map Grid.ofRows
private theorem box28249_0_gram1_run0_eq : (box28249_0_gram0_left.bind (run row28249Orientation.signs 2 0xa091a981)) = box28249_0_gram1_run0 := by decide +kernel

private theorem box28249_0_gram1_run : box28249_0_gram0_left.bind (run row28249Orientation.signs 2 0xa091a981) = box28249_0_gram1_run0 :=
  box28249_0_gram1_run0_eq

private def box28249_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_0_gram1_run0 0 0 0 7 (76557402444852) false).map Grid.toRows)
private def box28249_0_gram1_left : Option (Grid 12) := box28249_0_gram1_leftRows.map Grid.ofRows
private theorem box28249_0_gram1_left_eq : splitChild? row28249Orientation.signs box28249_0_gram1_run0 0 0 0 7 (76557402444852) false = box28249_0_gram1_left := by decide +kernel

private def box28249_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_0_gram1_run0 0 0 0 7 (76557402444852) true).map Grid.toRows)
private def box28249_0_gram1_right : Option (Grid 12) := box28249_0_gram1_rightRows.map Grid.ofRows
private theorem box28249_0_gram1_right_eq : splitChild? row28249Orientation.signs box28249_0_gram1_run0 0 0 0 7 (76557402444852) true = box28249_0_gram1_right := by decide +kernel

private def box28249_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_0_gram1_left.bind (run row28249Orientation.signs 17 0xa197a983a971a341a190a970a370974073407140713070a88793a972a27092709740))).map Grid.toRows)
private def box28249_0_gram2_run0 : Option (Grid 12) := box28249_0_gram2_run0Rows.map Grid.ofRows
private theorem box28249_0_gram2_run0_eq : (box28249_0_gram1_left.bind (run row28249Orientation.signs 17 0xa197a983a971a341a190a970a370974073407140713070a88793a972a27092709740)) = box28249_0_gram2_run0 := by decide +kernel

private theorem box28249_0_gram2_run : box28249_0_gram1_left.bind (run row28249Orientation.signs 17 0xa197a983a971a341a190a970a370974073407140713070a88793a972a27092709740) = box28249_0_gram2_run0 :=
  box28249_0_gram2_run0_eq

def box28249_0_gram2 : Tree 12 := .close 17 0xa197a983a971a341a190a970a370974073407140713070a88793a972a27092709740
private theorem box28249_0_gram2_checked : box28249_0_gram2.checkToFrom row28249Orientation.signs (fun _ => false) box28249_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box28249_0_gram2_run (by decide +kernel)

private def box28249_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_0_gram1_right.bind (run row28249Orientation.signs 3 0x703232707032))).map Grid.toRows)
private def box28249_0_gram3_run0 : Option (Grid 12) := box28249_0_gram3_run0Rows.map Grid.ofRows
private theorem box28249_0_gram3_run0_eq : (box28249_0_gram1_right.bind (run row28249Orientation.signs 3 0x703232707032)) = box28249_0_gram3_run0 := by decide +kernel

private theorem box28249_0_gram3_run : box28249_0_gram1_right.bind (run row28249Orientation.signs 3 0x703232707032) = box28249_0_gram3_run0 :=
  box28249_0_gram3_run0_eq

private def box28249_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_0_gram3_run0 0 0 0 10 (-140918496909592) false).map Grid.toRows)
private def box28249_0_gram3_left : Option (Grid 12) := box28249_0_gram3_leftRows.map Grid.ofRows
private theorem box28249_0_gram3_left_eq : splitChild? row28249Orientation.signs box28249_0_gram3_run0 0 0 0 10 (-140918496909592) false = box28249_0_gram3_left := by decide +kernel

private def box28249_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_0_gram3_run0 0 0 0 10 (-140918496909592) true).map Grid.toRows)
private def box28249_0_gram3_right : Option (Grid 12) := box28249_0_gram3_rightRows.map Grid.ofRows
private theorem box28249_0_gram3_right_eq : splitChild? row28249Orientation.signs box28249_0_gram3_run0 0 0 0 10 (-140918496909592) true = box28249_0_gram3_right := by decide +kernel

private def box28249_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_0_gram3_left.bind (run row28249Orientation.signs 5 0xa981a190a981a130a910))).map Grid.toRows)
private def box28249_0_gram4_run0 : Option (Grid 12) := box28249_0_gram4_run0Rows.map Grid.ofRows
private theorem box28249_0_gram4_run0_eq : (box28249_0_gram3_left.bind (run row28249Orientation.signs 5 0xa981a190a981a130a910)) = box28249_0_gram4_run0 := by decide +kernel

private theorem box28249_0_gram4_run : box28249_0_gram3_left.bind (run row28249Orientation.signs 5 0xa981a190a981a130a910) = box28249_0_gram4_run0 :=
  box28249_0_gram4_run0_eq

private def box28249_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_0_gram4_run0 0 0 0 7 (106985883507438) false).map Grid.toRows)
private def box28249_0_gram4_left : Option (Grid 12) := box28249_0_gram4_leftRows.map Grid.ofRows
private theorem box28249_0_gram4_left_eq : splitChild? row28249Orientation.signs box28249_0_gram4_run0 0 0 0 7 (106985883507438) false = box28249_0_gram4_left := by decide +kernel

private def box28249_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_0_gram4_run0 0 0 0 7 (106985883507438) true).map Grid.toRows)
private def box28249_0_gram4_right : Option (Grid 12) := box28249_0_gram4_rightRows.map Grid.ofRows
private theorem box28249_0_gram4_right_eq : splitChild? row28249Orientation.signs box28249_0_gram4_run0 0 0 0 7 (106985883507438) true = box28249_0_gram4_right := by decide +kernel

private def box28249_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_0_gram4_left.bind (run row28249Orientation.signs 6 0xa971a190a970974071407130))).map Grid.toRows)
private def box28249_0_gram5_run0 : Option (Grid 12) := box28249_0_gram5_run0Rows.map Grid.ofRows
private theorem box28249_0_gram5_run0_eq : (box28249_0_gram4_left.bind (run row28249Orientation.signs 6 0xa971a190a970974071407130)) = box28249_0_gram5_run0 := by decide +kernel

private theorem box28249_0_gram5_run : box28249_0_gram4_left.bind (run row28249Orientation.signs 6 0xa971a190a970974071407130) = box28249_0_gram5_run0 :=
  box28249_0_gram5_run0_eq

def box28249_0_gram5 : Tree 12 := .close 6 0xa971a190a970974071407130
private theorem box28249_0_gram5_checked : box28249_0_gram5.checkToFrom row28249Orientation.signs (fun _ => false) box28249_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box28249_0_gram5_run (by decide +kernel)

private def box28249_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_0_gram4_right.bind (run row28249Orientation.signs 15 0xa981a971a1907190a970974071849743703287a187a03270734071407320))).map Grid.toRows)
private def box28249_0_gram6_run0 : Option (Grid 12) := box28249_0_gram6_run0Rows.map Grid.ofRows
private theorem box28249_0_gram6_run0_eq : (box28249_0_gram4_right.bind (run row28249Orientation.signs 15 0xa981a971a1907190a970974071849743703287a187a03270734071407320)) = box28249_0_gram6_run0 := by decide +kernel

private theorem box28249_0_gram6_run : box28249_0_gram4_right.bind (run row28249Orientation.signs 15 0xa981a971a1907190a970974071849743703287a187a03270734071407320) = box28249_0_gram6_run0 :=
  box28249_0_gram6_run0_eq

def box28249_0_gram6 : Tree 12 := .close 15 0xa981a971a1907190a970974071849743703287a187a03270734071407320
private theorem box28249_0_gram6_checked : box28249_0_gram6.checkToFrom row28249Orientation.signs (fun _ => false) box28249_0_gram4_right = true :=
  Tree.checkToFrom_close_eq box28249_0_gram6_run (by decide +kernel)

def box28249_0_gram4 : Tree 12 := .split 5 0xa981a190a981a130a910 0 7 (106985883507438) box28249_0_gram5 box28249_0_gram6
private theorem box28249_0_gram4_checked : box28249_0_gram4.checkToFrom row28249Orientation.signs (fun _ => false) box28249_0_gram3_left = true :=
  Tree.checkToFrom_split_eq box28249_0_gram4_run box28249_0_gram4_left_eq box28249_0_gram4_right_eq box28249_0_gram5_checked box28249_0_gram6_checked

private def box28249_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_0_gram3_right.bind (run row28249Orientation.signs 1 0xa940))).map Grid.toRows)
private def box28249_0_gram7_run0 : Option (Grid 12) := box28249_0_gram7_run0Rows.map Grid.ofRows
private theorem box28249_0_gram7_run0_eq : (box28249_0_gram3_right.bind (run row28249Orientation.signs 1 0xa940)) = box28249_0_gram7_run0 := by decide +kernel

private theorem box28249_0_gram7_run : box28249_0_gram3_right.bind (run row28249Orientation.signs 1 0xa940) = box28249_0_gram7_run0 :=
  box28249_0_gram7_run0_eq

private def box28249_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_0_gram7_run0 0 0 0 7 (106985883507438) false).map Grid.toRows)
private def box28249_0_gram7_left : Option (Grid 12) := box28249_0_gram7_leftRows.map Grid.ofRows
private theorem box28249_0_gram7_left_eq : splitChild? row28249Orientation.signs box28249_0_gram7_run0 0 0 0 7 (106985883507438) false = box28249_0_gram7_left := by decide +kernel

private def box28249_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_0_gram7_run0 0 0 0 7 (106985883507438) true).map Grid.toRows)
private def box28249_0_gram7_right : Option (Grid 12) := box28249_0_gram7_rightRows.map Grid.ofRows
private theorem box28249_0_gram7_right_eq : splitChild? row28249Orientation.signs box28249_0_gram7_run0 0 0 0 7 (106985883507438) true = box28249_0_gram7_right := by decide +kernel

private def box28249_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_0_gram7_left.bind (run row28249Orientation.signs 10 0xa083804384a1a491a391a981a390a190a9709740))).map Grid.toRows)
private def box28249_0_gram8_run0 : Option (Grid 12) := box28249_0_gram8_run0Rows.map Grid.ofRows
private theorem box28249_0_gram8_run0_eq : (box28249_0_gram7_left.bind (run row28249Orientation.signs 10 0xa083804384a1a491a391a981a390a190a9709740)) = box28249_0_gram8_run0 := by decide +kernel

private theorem box28249_0_gram8_run : box28249_0_gram7_left.bind (run row28249Orientation.signs 10 0xa083804384a1a491a391a981a390a190a9709740) = box28249_0_gram8_run0 :=
  box28249_0_gram8_run0_eq

def box28249_0_gram8 : Tree 12 := .close 10 0xa083804384a1a491a391a981a390a190a9709740
private theorem box28249_0_gram8_checked : box28249_0_gram8.checkToFrom row28249Orientation.signs (fun _ => false) box28249_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box28249_0_gram8_run (by decide +kernel)

private def box28249_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_0_gram7_right.bind (run row28249Orientation.signs 14 0x73a88793a37073a88793a390a9709740734097437032327073407320))).map Grid.toRows)
private def box28249_0_gram9_run0 : Option (Grid 12) := box28249_0_gram9_run0Rows.map Grid.ofRows
private theorem box28249_0_gram9_run0_eq : (box28249_0_gram7_right.bind (run row28249Orientation.signs 14 0x73a88793a37073a88793a390a9709740734097437032327073407320)) = box28249_0_gram9_run0 := by decide +kernel

private theorem box28249_0_gram9_run : box28249_0_gram7_right.bind (run row28249Orientation.signs 14 0x73a88793a37073a88793a390a9709740734097437032327073407320) = box28249_0_gram9_run0 :=
  box28249_0_gram9_run0_eq

def box28249_0_gram9 : Tree 12 := .close 14 0x73a88793a37073a88793a390a9709740734097437032327073407320
private theorem box28249_0_gram9_checked : box28249_0_gram9.checkToFrom row28249Orientation.signs (fun _ => false) box28249_0_gram7_right = true :=
  Tree.checkToFrom_close_eq box28249_0_gram9_run (by decide +kernel)

def box28249_0_gram7 : Tree 12 := .split 1 0xa940 0 7 (106985883507438) box28249_0_gram8 box28249_0_gram9
private theorem box28249_0_gram7_checked : box28249_0_gram7.checkToFrom row28249Orientation.signs (fun _ => false) box28249_0_gram3_right = true :=
  Tree.checkToFrom_split_eq box28249_0_gram7_run box28249_0_gram7_left_eq box28249_0_gram7_right_eq box28249_0_gram8_checked box28249_0_gram9_checked

def box28249_0_gram3 : Tree 12 := .split 3 0x703232707032 0 10 (-140918496909592) box28249_0_gram4 box28249_0_gram7
private theorem box28249_0_gram3_checked : box28249_0_gram3.checkToFrom row28249Orientation.signs (fun _ => false) box28249_0_gram1_right = true :=
  Tree.checkToFrom_split_eq box28249_0_gram3_run box28249_0_gram3_left_eq box28249_0_gram3_right_eq box28249_0_gram4_checked box28249_0_gram7_checked

def box28249_0_gram1 : Tree 12 := .split 2 0xa091a981 0 7 (76557402444852) box28249_0_gram2 box28249_0_gram3
private theorem box28249_0_gram1_checked : box28249_0_gram1.checkToFrom row28249Orientation.signs (fun _ => false) box28249_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box28249_0_gram1_run box28249_0_gram1_left_eq box28249_0_gram1_right_eq box28249_0_gram2_checked box28249_0_gram3_checked

private def box28249_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_0_gram0_right.bind (run row28249Orientation.signs 1 0xa981))).map Grid.toRows)
private def box28249_0_gram10_run0 : Option (Grid 12) := box28249_0_gram10_run0Rows.map Grid.ofRows
private theorem box28249_0_gram10_run0_eq : (box28249_0_gram0_right.bind (run row28249Orientation.signs 1 0xa981)) = box28249_0_gram10_run0 := by decide +kernel

private theorem box28249_0_gram10_run : box28249_0_gram0_right.bind (run row28249Orientation.signs 1 0xa981) = box28249_0_gram10_run0 :=
  box28249_0_gram10_run0_eq

private def box28249_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_0_gram10_run0 0 0 0 7 (76557402444852) false).map Grid.toRows)
private def box28249_0_gram10_left : Option (Grid 12) := box28249_0_gram10_leftRows.map Grid.ofRows
private theorem box28249_0_gram10_left_eq : splitChild? row28249Orientation.signs box28249_0_gram10_run0 0 0 0 7 (76557402444852) false = box28249_0_gram10_left := by decide +kernel

private def box28249_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_0_gram10_run0 0 0 0 7 (76557402444852) true).map Grid.toRows)
private def box28249_0_gram10_right : Option (Grid 12) := box28249_0_gram10_rightRows.map Grid.ofRows
private theorem box28249_0_gram10_right_eq : splitChild? row28249Orientation.signs box28249_0_gram10_run0 0 0 0 7 (76557402444852) true = box28249_0_gram10_right := by decide +kernel

private def box28249_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_0_gram10_left.bind (run row28249Orientation.signs 5 0xa084a470a490a9709740))).map Grid.toRows)
private def box28249_0_gram11_run0 : Option (Grid 12) := box28249_0_gram11_run0Rows.map Grid.ofRows
private theorem box28249_0_gram11_run0_eq : (box28249_0_gram10_left.bind (run row28249Orientation.signs 5 0xa084a470a490a9709740)) = box28249_0_gram11_run0 := by decide +kernel

private theorem box28249_0_gram11_run : box28249_0_gram10_left.bind (run row28249Orientation.signs 5 0xa084a470a490a9709740) = box28249_0_gram11_run0 :=
  box28249_0_gram11_run0_eq

private def box28249_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_0_gram11_run0 0 0 0 10 (-25699609349722) false).map Grid.toRows)
private def box28249_0_gram11_left : Option (Grid 12) := box28249_0_gram11_leftRows.map Grid.ofRows
private theorem box28249_0_gram11_left_eq : splitChild? row28249Orientation.signs box28249_0_gram11_run0 0 0 0 10 (-25699609349722) false = box28249_0_gram11_left := by decide +kernel

private def box28249_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_0_gram11_run0 0 0 0 10 (-25699609349722) true).map Grid.toRows)
private def box28249_0_gram11_right : Option (Grid 12) := box28249_0_gram11_rightRows.map Grid.ofRows
private theorem box28249_0_gram11_right_eq : splitChild? row28249Orientation.signs box28249_0_gram11_run0 0 0 0 10 (-25699609349722) true = box28249_0_gram11_right := by decide +kernel

private def box28249_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_0_gram11_left.bind (run row28249Orientation.signs 2 0xa083a390))).map Grid.toRows)
private def box28249_0_gram12_run0 : Option (Grid 12) := box28249_0_gram12_run0Rows.map Grid.ofRows
private theorem box28249_0_gram12_run0_eq : (box28249_0_gram11_left.bind (run row28249Orientation.signs 2 0xa083a390)) = box28249_0_gram12_run0 := by decide +kernel

private theorem box28249_0_gram12_run : box28249_0_gram11_left.bind (run row28249Orientation.signs 2 0xa083a390) = box28249_0_gram12_run0 :=
  box28249_0_gram12_run0_eq

def box28249_0_gram12 : Tree 12 := .close 2 0xa083a390
private theorem box28249_0_gram12_checked : box28249_0_gram12.checkToFrom row28249Orientation.signs (fun _ => false) box28249_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box28249_0_gram12_run (by decide +kernel)

private def box28249_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_0_gram11_right.bind (run row28249Orientation.signs 2 0xa083a340))).map Grid.toRows)
private def box28249_0_gram13_run0 : Option (Grid 12) := box28249_0_gram13_run0Rows.map Grid.ofRows
private theorem box28249_0_gram13_run0_eq : (box28249_0_gram11_right.bind (run row28249Orientation.signs 2 0xa083a340)) = box28249_0_gram13_run0 := by decide +kernel

private theorem box28249_0_gram13_run : box28249_0_gram11_right.bind (run row28249Orientation.signs 2 0xa083a340) = box28249_0_gram13_run0 :=
  box28249_0_gram13_run0_eq

def box28249_0_gram13 : Tree 12 := .close 2 0xa083a340
private theorem box28249_0_gram13_checked : box28249_0_gram13.checkToFrom row28249Orientation.signs (fun _ => false) box28249_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box28249_0_gram13_run (by decide +kernel)

def box28249_0_gram11 : Tree 12 := .split 5 0xa084a470a490a9709740 0 10 (-25699609349722) box28249_0_gram12 box28249_0_gram13
private theorem box28249_0_gram11_checked : box28249_0_gram11.checkToFrom row28249Orientation.signs (fun _ => false) box28249_0_gram10_left = true :=
  Tree.checkToFrom_split_eq box28249_0_gram11_run box28249_0_gram11_left_eq box28249_0_gram11_right_eq box28249_0_gram12_checked box28249_0_gram13_checked

private def box28249_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_0_gram10_right.bind (run row28249Orientation.signs 3 0x703232707032))).map Grid.toRows)
private def box28249_0_gram14_run0 : Option (Grid 12) := box28249_0_gram14_run0Rows.map Grid.ofRows
private theorem box28249_0_gram14_run0_eq : (box28249_0_gram10_right.bind (run row28249Orientation.signs 3 0x703232707032)) = box28249_0_gram14_run0 := by decide +kernel

private theorem box28249_0_gram14_run : box28249_0_gram10_right.bind (run row28249Orientation.signs 3 0x703232707032) = box28249_0_gram14_run0 :=
  box28249_0_gram14_run0_eq

private def box28249_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_0_gram14_run0 0 0 0 10 (-32172267964256) false).map Grid.toRows)
private def box28249_0_gram14_left : Option (Grid 12) := box28249_0_gram14_leftRows.map Grid.ofRows
private theorem box28249_0_gram14_left_eq : splitChild? row28249Orientation.signs box28249_0_gram14_run0 0 0 0 10 (-32172267964256) false = box28249_0_gram14_left := by decide +kernel

private def box28249_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_0_gram14_run0 0 0 0 10 (-32172267964256) true).map Grid.toRows)
private def box28249_0_gram14_right : Option (Grid 12) := box28249_0_gram14_rightRows.map Grid.ofRows
private theorem box28249_0_gram14_right_eq : splitChild? row28249Orientation.signs box28249_0_gram14_run0 0 0 0 10 (-32172267964256) true = box28249_0_gram14_right := by decide +kernel

private theorem box28249_0_gram15_run : box28249_0_gram14_left.bind (run row28249Orientation.signs 0 0x0) = box28249_0_gram14_left :=
  run_from_zero row28249Orientation.signs 0 box28249_0_gram14_left

private def box28249_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_0_gram14_left 0 0 0 7 (106985883507438) false).map Grid.toRows)
private def box28249_0_gram15_left : Option (Grid 12) := box28249_0_gram15_leftRows.map Grid.ofRows
private theorem box28249_0_gram15_left_eq : splitChild? row28249Orientation.signs box28249_0_gram14_left 0 0 0 7 (106985883507438) false = box28249_0_gram15_left := by decide +kernel

private def box28249_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_0_gram14_left 0 0 0 7 (106985883507438) true).map Grid.toRows)
private def box28249_0_gram15_right : Option (Grid 12) := box28249_0_gram15_rightRows.map Grid.ofRows
private theorem box28249_0_gram15_right_eq : splitChild? row28249Orientation.signs box28249_0_gram14_left 0 0 0 7 (106985883507438) true = box28249_0_gram15_right := by decide +kernel

private def box28249_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_0_gram15_left.bind (run row28249Orientation.signs 6 0x40a8a083a490a390a9709740))).map Grid.toRows)
private def box28249_0_gram16_run0 : Option (Grid 12) := box28249_0_gram16_run0Rows.map Grid.ofRows
private theorem box28249_0_gram16_run0_eq : (box28249_0_gram15_left.bind (run row28249Orientation.signs 6 0x40a8a083a490a390a9709740)) = box28249_0_gram16_run0 := by decide +kernel

private theorem box28249_0_gram16_run : box28249_0_gram15_left.bind (run row28249Orientation.signs 6 0x40a8a083a490a390a9709740) = box28249_0_gram16_run0 :=
  box28249_0_gram16_run0_eq

def box28249_0_gram16 : Tree 12 := .close 6 0x40a8a083a490a390a9709740
private theorem box28249_0_gram16_checked : box28249_0_gram16.checkToFrom row28249Orientation.signs (fun _ => false) box28249_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box28249_0_gram16_run (by decide +kernel)

private def box28249_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_0_gram15_right.bind (run row28249Orientation.signs 32 0x6397b062a6b57394719465737632ba81a190a970327097407140639776327032a3703270a620639760977394769263909270974097437032a270327073407320))).map Grid.toRows)
private def box28249_0_gram17_run0 : Option (Grid 12) := box28249_0_gram17_run0Rows.map Grid.ofRows
private theorem box28249_0_gram17_run0_eq : (box28249_0_gram15_right.bind (run row28249Orientation.signs 32 0x6397b062a6b57394719465737632ba81a190a970327097407140639776327032a3703270a620639760977394769263909270974097437032a270327073407320)) = box28249_0_gram17_run0 := by decide +kernel

private theorem box28249_0_gram17_run : box28249_0_gram15_right.bind (run row28249Orientation.signs 32 0x6397b062a6b57394719465737632ba81a190a970327097407140639776327032a3703270a620639760977394769263909270974097437032a270327073407320) = box28249_0_gram17_run0 :=
  box28249_0_gram17_run0_eq

private def box28249_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_0_gram17_run0 0 0 0 10 (-59529446424984) false).map Grid.toRows)
private def box28249_0_gram17_left : Option (Grid 12) := box28249_0_gram17_leftRows.map Grid.ofRows
private theorem box28249_0_gram17_left_eq : splitChild? row28249Orientation.signs box28249_0_gram17_run0 0 0 0 10 (-59529446424984) false = box28249_0_gram17_left := by decide +kernel

private def box28249_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_0_gram17_run0 0 0 0 10 (-59529446424984) true).map Grid.toRows)
private def box28249_0_gram17_right : Option (Grid 12) := box28249_0_gram17_rightRows.map Grid.ofRows
private theorem box28249_0_gram17_right_eq : splitChild? row28249Orientation.signs box28249_0_gram17_run0 0 0 0 10 (-59529446424984) true = box28249_0_gram17_right := by decide +kernel

private def box28249_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_0_gram17_left.bind (run row28249Orientation.signs 22 0xa6b5a6736573a382763275a182a032a0ba90a190b0a8639780a3a983a273a382763282a032a0a390a970a270))).map Grid.toRows)
private def box28249_0_gram18_run0 : Option (Grid 12) := box28249_0_gram18_run0Rows.map Grid.ofRows
private theorem box28249_0_gram18_run0_eq : (box28249_0_gram17_left.bind (run row28249Orientation.signs 22 0xa6b5a6736573a382763275a182a032a0ba90a190b0a8639780a3a983a273a382763282a032a0a390a970a270)) = box28249_0_gram18_run0 := by decide +kernel

private theorem box28249_0_gram18_run : box28249_0_gram17_left.bind (run row28249Orientation.signs 22 0xa6b5a6736573a382763275a182a032a0ba90a190b0a8639780a3a983a273a382763282a032a0a390a970a270) = box28249_0_gram18_run0 :=
  box28249_0_gram18_run0_eq

def box28249_0_gram18 : Tree 12 := .close 22 0xa6b5a6736573a382763275a182a032a0ba90a190b0a8639780a3a983a273a382763282a032a0a390a970a270
private theorem box28249_0_gram18_checked : box28249_0_gram18.checkToFrom row28249Orientation.signs (fun _ => false) box28249_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box28249_0_gram18_run (by decide +kernel)

private def box28249_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_0_gram17_right.bind (run row28249Orientation.signs 13 0x917661a5657361737563a632763275a132a0a190a970a370a270))).map Grid.toRows)
private def box28249_0_gram19_run0 : Option (Grid 12) := box28249_0_gram19_run0Rows.map Grid.ofRows
private theorem box28249_0_gram19_run0_eq : (box28249_0_gram17_right.bind (run row28249Orientation.signs 13 0x917661a5657361737563a632763275a132a0a190a970a370a270)) = box28249_0_gram19_run0 := by decide +kernel

private theorem box28249_0_gram19_run : box28249_0_gram17_right.bind (run row28249Orientation.signs 13 0x917661a5657361737563a632763275a132a0a190a970a370a270) = box28249_0_gram19_run0 :=
  box28249_0_gram19_run0_eq

def box28249_0_gram19 : Tree 12 := .close 13 0x917661a5657361737563a632763275a132a0a190a970a370a270
private theorem box28249_0_gram19_checked : box28249_0_gram19.checkToFrom row28249Orientation.signs (fun _ => false) box28249_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box28249_0_gram19_run (by decide +kernel)

def box28249_0_gram17 : Tree 12 := .split 32 0x6397b062a6b57394719465737632ba81a190a970327097407140639776327032a3703270a620639760977394769263909270974097437032a270327073407320 0 10 (-59529446424984) box28249_0_gram18 box28249_0_gram19
private theorem box28249_0_gram17_checked : box28249_0_gram17.checkToFrom row28249Orientation.signs (fun _ => false) box28249_0_gram15_right = true :=
  Tree.checkToFrom_split_eq box28249_0_gram17_run box28249_0_gram17_left_eq box28249_0_gram17_right_eq box28249_0_gram18_checked box28249_0_gram19_checked

def box28249_0_gram15 : Tree 12 := .split 0 0x0 0 7 (106985883507438) box28249_0_gram16 box28249_0_gram17
private theorem box28249_0_gram15_checked : box28249_0_gram15.checkToFrom row28249Orientation.signs (fun _ => false) box28249_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box28249_0_gram15_run box28249_0_gram15_left_eq box28249_0_gram15_right_eq box28249_0_gram16_checked box28249_0_gram17_checked

private def box28249_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_0_gram14_right.bind (run row28249Orientation.signs 24 0xb1a5ba81b781a19098308130b7a8719487a380a3a983ba8187a0a19098409740a34080a397a0a470a370a940a430a130))).map Grid.toRows)
private def box28249_0_gram20_run0 : Option (Grid 12) := box28249_0_gram20_run0Rows.map Grid.ofRows
private theorem box28249_0_gram20_run0_eq : (box28249_0_gram14_right.bind (run row28249Orientation.signs 24 0xb1a5ba81b781a19098308130b7a8719487a380a3a983ba8187a0a19098409740a34080a397a0a470a370a940a430a130)) = box28249_0_gram20_run0 := by decide +kernel

private theorem box28249_0_gram20_run : box28249_0_gram14_right.bind (run row28249Orientation.signs 24 0xb1a5ba81b781a19098308130b7a8719487a380a3a983ba8187a0a19098409740a34080a397a0a470a370a940a430a130) = box28249_0_gram20_run0 :=
  box28249_0_gram20_run0_eq

private def box28249_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_0_gram20_run0 0 0 0 7 (106953288484974) false).map Grid.toRows)
private def box28249_0_gram20_left : Option (Grid 12) := box28249_0_gram20_leftRows.map Grid.ofRows
private theorem box28249_0_gram20_left_eq : splitChild? row28249Orientation.signs box28249_0_gram20_run0 0 0 0 7 (106953288484974) false = box28249_0_gram20_left := by decide +kernel

private def box28249_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row28249Orientation.signs box28249_0_gram20_run0 0 0 0 7 (106953288484974) true).map Grid.toRows)
private def box28249_0_gram20_right : Option (Grid 12) := box28249_0_gram20_rightRows.map Grid.ofRows
private theorem box28249_0_gram20_right_eq : splitChild? row28249Orientation.signs box28249_0_gram20_run0 0 0 0 7 (106953288484974) true = box28249_0_gram20_right := by decide +kernel

private def box28249_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_0_gram20_left.bind (run row28249Orientation.signs 12 0xb791b751b198b79675a37692b971a3709270974073407140))).map Grid.toRows)
private def box28249_0_gram21_run0 : Option (Grid 12) := box28249_0_gram21_run0Rows.map Grid.ofRows
private theorem box28249_0_gram21_run0_eq : (box28249_0_gram20_left.bind (run row28249Orientation.signs 12 0xb791b751b198b79675a37692b971a3709270974073407140)) = box28249_0_gram21_run0 := by decide +kernel

private theorem box28249_0_gram21_run : box28249_0_gram20_left.bind (run row28249Orientation.signs 12 0xb791b751b198b79675a37692b971a3709270974073407140) = box28249_0_gram21_run0 :=
  box28249_0_gram21_run0_eq

def box28249_0_gram21 : Tree 12 := .close 12 0xb791b751b198b79675a37692b971a3709270974073407140
private theorem box28249_0_gram21_checked : box28249_0_gram21.checkToFrom row28249Orientation.signs (fun _ => false) box28249_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box28249_0_gram21_run (by decide +kernel)

private def box28249_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box28249_0_gram20_right.bind (run row28249Orientation.signs 13 0xb091b081b051b198b1a550a3ba81b971a190a970a37097407140))).map Grid.toRows)
private def box28249_0_gram22_run0 : Option (Grid 12) := box28249_0_gram22_run0Rows.map Grid.ofRows
private theorem box28249_0_gram22_run0_eq : (box28249_0_gram20_right.bind (run row28249Orientation.signs 13 0xb091b081b051b198b1a550a3ba81b971a190a970a37097407140)) = box28249_0_gram22_run0 := by decide +kernel

private theorem box28249_0_gram22_run : box28249_0_gram20_right.bind (run row28249Orientation.signs 13 0xb091b081b051b198b1a550a3ba81b971a190a970a37097407140) = box28249_0_gram22_run0 :=
  box28249_0_gram22_run0_eq

def box28249_0_gram22 : Tree 12 := .close 13 0xb091b081b051b198b1a550a3ba81b971a190a970a37097407140
private theorem box28249_0_gram22_checked : box28249_0_gram22.checkToFrom row28249Orientation.signs (fun _ => false) box28249_0_gram20_right = true :=
  Tree.checkToFrom_close_eq box28249_0_gram22_run (by decide +kernel)

def box28249_0_gram20 : Tree 12 := .split 24 0xb1a5ba81b781a19098308130b7a8719487a380a3a983ba8187a0a19098409740a34080a397a0a470a370a940a430a130 0 7 (106953288484974) box28249_0_gram21 box28249_0_gram22
private theorem box28249_0_gram20_checked : box28249_0_gram20.checkToFrom row28249Orientation.signs (fun _ => false) box28249_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box28249_0_gram20_run box28249_0_gram20_left_eq box28249_0_gram20_right_eq box28249_0_gram21_checked box28249_0_gram22_checked

def box28249_0_gram14 : Tree 12 := .split 3 0x703232707032 0 10 (-32172267964256) box28249_0_gram15 box28249_0_gram20
private theorem box28249_0_gram14_checked : box28249_0_gram14.checkToFrom row28249Orientation.signs (fun _ => false) box28249_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box28249_0_gram14_run box28249_0_gram14_left_eq box28249_0_gram14_right_eq box28249_0_gram15_checked box28249_0_gram20_checked

def box28249_0_gram10 : Tree 12 := .split 1 0xa981 0 7 (76557402444852) box28249_0_gram11 box28249_0_gram14
private theorem box28249_0_gram10_checked : box28249_0_gram10.checkToFrom row28249Orientation.signs (fun _ => false) box28249_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box28249_0_gram10_run box28249_0_gram10_left_eq box28249_0_gram10_right_eq box28249_0_gram11_checked box28249_0_gram14_checked

def box28249_0_gram0 : Tree 12 := .split 3 0xa08390318230 0 10 (-86886624885711) box28249_0_gram1 box28249_0_gram10
private theorem box28249_0_gram0_checked : box28249_0_gram0.checkToFrom row28249Orientation.signs (fun _ => false) box28249_0_start = true :=
  Tree.checkToFrom_split_eq box28249_0_gram0_run box28249_0_gram0_left_eq box28249_0_gram0_right_eq box28249_0_gram1_checked box28249_0_gram10_checked

def box28249_0 : CoherenceTree 12 := .box box28249_0_gram0

theorem box28249_0_checked : box28249_0.withAngles row28249Pattern row28249Orientation.signs row28249Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row28249Pattern) (s := row28249Orientation.signs) (cuts := row28249Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box28249_0_gram0)
    box28249_0_start_eq box28249_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
