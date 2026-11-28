module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27074 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27074_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27074Pattern row27074Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box27074_12_start : Option (Grid 12) := box27074_12_startRows.map Grid.ofRows
private theorem box27074_12_start_eq : (some (angleStart row27074Pattern row27074Cuts (208221114021707, 208590549928640))) = box27074_12_start := by decide +kernel

private def box27074_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_start.bind (run row27074Orientation.signs 14 0xa2534210321021505021215084a3a573a04370525491827190415021))).map Grid.toRows)
private def box27074_12_gram0_run0 : Option (Grid 12) := box27074_12_gram0_run0Rows.map Grid.ofRows
private theorem box27074_12_gram0_run0_eq : (box27074_12_start.bind (run row27074Orientation.signs 14 0xa2534210321021505021215084a3a573a04370525491827190415021)) = box27074_12_gram0_run0 := by decide +kernel

private theorem box27074_12_gram0_run : box27074_12_start.bind (run row27074Orientation.signs 14 0xa2534210321021505021215084a3a573a04370525491827190415021) = box27074_12_gram0_run0 :=
  box27074_12_gram0_run0_eq

private def box27074_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram0_run0 0 0 4 7 (-117589355706549) false).map Grid.toRows)
private def box27074_12_gram0_left : Option (Grid 12) := box27074_12_gram0_leftRows.map Grid.ofRows
private theorem box27074_12_gram0_left_eq : splitChild? row27074Orientation.signs box27074_12_gram0_run0 0 0 4 7 (-117589355706549) false = box27074_12_gram0_left := by decide +kernel

private def box27074_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram0_run0 0 0 4 7 (-117589355706549) true).map Grid.toRows)
private def box27074_12_gram0_right : Option (Grid 12) := box27074_12_gram0_rightRows.map Grid.ofRows
private theorem box27074_12_gram0_right_eq : splitChild? row27074Orientation.signs box27074_12_gram0_run0 0 0 4 7 (-117589355706549) true = box27074_12_gram0_right := by decide +kernel

private theorem box27074_12_gram1_run : box27074_12_gram0_left.bind (run row27074Orientation.signs 0 0x0) = box27074_12_gram0_left :=
  run_from_zero row27074Orientation.signs 0 box27074_12_gram0_left

private def box27074_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram0_left 0 0 0 7 (113718984572452) false).map Grid.toRows)
private def box27074_12_gram1_left : Option (Grid 12) := box27074_12_gram1_leftRows.map Grid.ofRows
private theorem box27074_12_gram1_left_eq : splitChild? row27074Orientation.signs box27074_12_gram0_left 0 0 0 7 (113718984572452) false = box27074_12_gram1_left := by decide +kernel

private def box27074_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram0_left 0 0 0 7 (113718984572452) true).map Grid.toRows)
private def box27074_12_gram1_right : Option (Grid 12) := box27074_12_gram1_rightRows.map Grid.ofRows
private theorem box27074_12_gram1_right_eq : splitChild? row27074Orientation.signs box27074_12_gram0_left 0 0 0 7 (113718984572452) true = box27074_12_gram1_right := by decide +kernel

private def box27074_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram1_left.bind (run row27074Orientation.signs 1 0x7130))).map Grid.toRows)
private def box27074_12_gram2_run0 : Option (Grid 12) := box27074_12_gram2_run0Rows.map Grid.ofRows
private theorem box27074_12_gram2_run0_eq : (box27074_12_gram1_left.bind (run row27074Orientation.signs 1 0x7130)) = box27074_12_gram2_run0 := by decide +kernel

private theorem box27074_12_gram2_run : box27074_12_gram1_left.bind (run row27074Orientation.signs 1 0x7130) = box27074_12_gram2_run0 :=
  box27074_12_gram2_run0_eq

private def box27074_12_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram2_run0 0 0 4 7 (-163089952817595) false).map Grid.toRows)
private def box27074_12_gram2_left : Option (Grid 12) := box27074_12_gram2_leftRows.map Grid.ofRows
private theorem box27074_12_gram2_left_eq : splitChild? row27074Orientation.signs box27074_12_gram2_run0 0 0 4 7 (-163089952817595) false = box27074_12_gram2_left := by decide +kernel

private def box27074_12_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram2_run0 0 0 4 7 (-163089952817595) true).map Grid.toRows)
private def box27074_12_gram2_right : Option (Grid 12) := box27074_12_gram2_rightRows.map Grid.ofRows
private theorem box27074_12_gram2_right_eq : splitChild? row27074Orientation.signs box27074_12_gram2_run0 0 0 4 7 (-163089952817595) true = box27074_12_gram2_right := by decide +kernel

private def box27074_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram2_left.bind (run row27074Orientation.signs 4 0x732032a770437340))).map Grid.toRows)
private def box27074_12_gram3_run0 : Option (Grid 12) := box27074_12_gram3_run0Rows.map Grid.ofRows
private theorem box27074_12_gram3_run0_eq : (box27074_12_gram2_left.bind (run row27074Orientation.signs 4 0x732032a770437340)) = box27074_12_gram3_run0 := by decide +kernel

private theorem box27074_12_gram3_run : box27074_12_gram2_left.bind (run row27074Orientation.signs 4 0x732032a770437340) = box27074_12_gram3_run0 :=
  box27074_12_gram3_run0_eq

def box27074_12_gram3 : Tree 12 := .close 4 0x732032a770437340
private theorem box27074_12_gram3_checked : box27074_12_gram3.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram2_left = true :=
  Tree.checkToFrom_close_eq box27074_12_gram3_run (by decide +kernel)

private def box27074_12_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram2_right.bind (run row27074Orientation.signs 2 0xa031a174))).map Grid.toRows)
private def box27074_12_gram4_run0 : Option (Grid 12) := box27074_12_gram4_run0Rows.map Grid.ofRows
private theorem box27074_12_gram4_run0_eq : (box27074_12_gram2_right.bind (run row27074Orientation.signs 2 0xa031a174)) = box27074_12_gram4_run0 := by decide +kernel

private theorem box27074_12_gram4_run : box27074_12_gram2_right.bind (run row27074Orientation.signs 2 0xa031a174) = box27074_12_gram4_run0 :=
  box27074_12_gram4_run0_eq

private def box27074_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram4_run0 0 0 0 7 (70153573028455) false).map Grid.toRows)
private def box27074_12_gram4_left : Option (Grid 12) := box27074_12_gram4_leftRows.map Grid.ofRows
private theorem box27074_12_gram4_left_eq : splitChild? row27074Orientation.signs box27074_12_gram4_run0 0 0 0 7 (70153573028455) false = box27074_12_gram4_left := by decide +kernel

private def box27074_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram4_run0 0 0 0 7 (70153573028455) true).map Grid.toRows)
private def box27074_12_gram4_right : Option (Grid 12) := box27074_12_gram4_rightRows.map Grid.ofRows
private theorem box27074_12_gram4_right_eq : splitChild? row27074Orientation.signs box27074_12_gram4_run0 0 0 0 7 (70153573028455) true = box27074_12_gram4_right := by decide +kernel

private def box27074_12_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram4_left.bind (run row27074Orientation.signs 10 0x321032404230213042a732a74231427032707340))).map Grid.toRows)
private def box27074_12_gram5_run0 : Option (Grid 12) := box27074_12_gram5_run0Rows.map Grid.ofRows
private theorem box27074_12_gram5_run0_eq : (box27074_12_gram4_left.bind (run row27074Orientation.signs 10 0x321032404230213042a732a74231427032707340)) = box27074_12_gram5_run0 := by decide +kernel

private theorem box27074_12_gram5_run : box27074_12_gram4_left.bind (run row27074Orientation.signs 10 0x321032404230213042a732a74231427032707340) = box27074_12_gram5_run0 :=
  box27074_12_gram5_run0_eq

def box27074_12_gram5 : Tree 12 := .close 10 0x321032404230213042a732a74231427032707340
private theorem box27074_12_gram5_checked : box27074_12_gram5.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram4_left = true :=
  Tree.checkToFrom_close_eq box27074_12_gram5_run (by decide +kernel)

private def box27074_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram4_right.bind (run row27074Orientation.signs 2 0x70a4a072))).map Grid.toRows)
private def box27074_12_gram6_run0 : Option (Grid 12) := box27074_12_gram6_run0Rows.map Grid.ofRows
private theorem box27074_12_gram6_run0_eq : (box27074_12_gram4_right.bind (run row27074Orientation.signs 2 0x70a4a072)) = box27074_12_gram6_run0 := by decide +kernel

private theorem box27074_12_gram6_run : box27074_12_gram4_right.bind (run row27074Orientation.signs 2 0x70a4a072) = box27074_12_gram6_run0 :=
  box27074_12_gram6_run0_eq

def box27074_12_gram6 : Tree 12 := .close 2 0x70a4a072
private theorem box27074_12_gram6_checked : box27074_12_gram6.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box27074_12_gram6_run (by decide +kernel)

def box27074_12_gram4 : Tree 12 := .split 2 0xa031a174 0 7 (70153573028455) box27074_12_gram5 box27074_12_gram6
private theorem box27074_12_gram4_checked : box27074_12_gram4.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram2_right = true :=
  Tree.checkToFrom_split_eq box27074_12_gram4_run box27074_12_gram4_left_eq box27074_12_gram4_right_eq box27074_12_gram5_checked box27074_12_gram6_checked

def box27074_12_gram2 : Tree 12 := .split 1 0x7130 4 7 (-163089952817595) box27074_12_gram3 box27074_12_gram4
private theorem box27074_12_gram2_checked : box27074_12_gram2.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram1_left = true :=
  Tree.checkToFrom_split_eq box27074_12_gram2_run box27074_12_gram2_left_eq box27074_12_gram2_right_eq box27074_12_gram3_checked box27074_12_gram4_checked

private def box27074_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram1_right.bind (run row27074Orientation.signs 1 0x9740))).map Grid.toRows)
private def box27074_12_gram7_run0 : Option (Grid 12) := box27074_12_gram7_run0Rows.map Grid.ofRows
private theorem box27074_12_gram7_run0_eq : (box27074_12_gram1_right.bind (run row27074Orientation.signs 1 0x9740)) = box27074_12_gram7_run0 := by decide +kernel

private theorem box27074_12_gram7_run : box27074_12_gram1_right.bind (run row27074Orientation.signs 1 0x9740) = box27074_12_gram7_run0 :=
  box27074_12_gram7_run0_eq

private def box27074_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram7_run0 0 0 4 7 (-163089952817595) false).map Grid.toRows)
private def box27074_12_gram7_left : Option (Grid 12) := box27074_12_gram7_leftRows.map Grid.ofRows
private theorem box27074_12_gram7_left_eq : splitChild? row27074Orientation.signs box27074_12_gram7_run0 0 0 4 7 (-163089952817595) false = box27074_12_gram7_left := by decide +kernel

private def box27074_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram7_run0 0 0 4 7 (-163089952817595) true).map Grid.toRows)
private def box27074_12_gram7_right : Option (Grid 12) := box27074_12_gram7_rightRows.map Grid.ofRows
private theorem box27074_12_gram7_right_eq : splitChild? row27074Orientation.signs box27074_12_gram7_run0 0 0 4 7 (-163089952817595) true = box27074_12_gram7_right := by decide +kernel

private def box27074_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram7_left.bind (run row27074Orientation.signs 3 0x732032a773a4))).map Grid.toRows)
private def box27074_12_gram8_run0 : Option (Grid 12) := box27074_12_gram8_run0Rows.map Grid.ofRows
private theorem box27074_12_gram8_run0_eq : (box27074_12_gram7_left.bind (run row27074Orientation.signs 3 0x732032a773a4)) = box27074_12_gram8_run0 := by decide +kernel

private theorem box27074_12_gram8_run : box27074_12_gram7_left.bind (run row27074Orientation.signs 3 0x732032a773a4) = box27074_12_gram8_run0 :=
  box27074_12_gram8_run0_eq

def box27074_12_gram8 : Tree 12 := .close 3 0x732032a773a4
private theorem box27074_12_gram8_checked : box27074_12_gram8.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box27074_12_gram8_run (by decide +kernel)

private def box27074_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram7_right.bind (run row27074Orientation.signs 7 0x429797a4a981a03142a7a1747140))).map Grid.toRows)
private def box27074_12_gram9_run0 : Option (Grid 12) := box27074_12_gram9_run0Rows.map Grid.ofRows
private theorem box27074_12_gram9_run0_eq : (box27074_12_gram7_right.bind (run row27074Orientation.signs 7 0x429797a4a981a03142a7a1747140)) = box27074_12_gram9_run0 := by decide +kernel

private theorem box27074_12_gram9_run : box27074_12_gram7_right.bind (run row27074Orientation.signs 7 0x429797a4a981a03142a7a1747140) = box27074_12_gram9_run0 :=
  box27074_12_gram9_run0_eq

private def box27074_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram9_run0 0 0 0 7 (157284396116449) false).map Grid.toRows)
private def box27074_12_gram9_left : Option (Grid 12) := box27074_12_gram9_leftRows.map Grid.ofRows
private theorem box27074_12_gram9_left_eq : splitChild? row27074Orientation.signs box27074_12_gram9_run0 0 0 0 7 (157284396116449) false = box27074_12_gram9_left := by decide +kernel

private def box27074_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram9_run0 0 0 0 7 (157284396116449) true).map Grid.toRows)
private def box27074_12_gram9_right : Option (Grid 12) := box27074_12_gram9_rightRows.map Grid.ofRows
private theorem box27074_12_gram9_right_eq : splitChild? row27074Orientation.signs box27074_12_gram9_run0 0 0 0 7 (157284396116449) true = box27074_12_gram9_right := by decide +kernel

private def box27074_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram9_left.bind (run row27074Orientation.signs 3 0x70a4a074a072))).map Grid.toRows)
private def box27074_12_gram10_run0 : Option (Grid 12) := box27074_12_gram10_run0Rows.map Grid.ofRows
private theorem box27074_12_gram10_run0_eq : (box27074_12_gram9_left.bind (run row27074Orientation.signs 3 0x70a4a074a072)) = box27074_12_gram10_run0 := by decide +kernel

private theorem box27074_12_gram10_run : box27074_12_gram9_left.bind (run row27074Orientation.signs 3 0x70a4a074a072) = box27074_12_gram10_run0 :=
  box27074_12_gram10_run0_eq

def box27074_12_gram10 : Tree 12 := .close 3 0x70a4a074a072
private theorem box27074_12_gram10_checked : box27074_12_gram10.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box27074_12_gram10_run (by decide +kernel)

private def box27074_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram9_right.bind (run row27074Orientation.signs 6 0x107550424231547032707340))).map Grid.toRows)
private def box27074_12_gram11_run0 : Option (Grid 12) := box27074_12_gram11_run0Rows.map Grid.ofRows
private theorem box27074_12_gram11_run0_eq : (box27074_12_gram9_right.bind (run row27074Orientation.signs 6 0x107550424231547032707340)) = box27074_12_gram11_run0 := by decide +kernel

private theorem box27074_12_gram11_run : box27074_12_gram9_right.bind (run row27074Orientation.signs 6 0x107550424231547032707340) = box27074_12_gram11_run0 :=
  box27074_12_gram11_run0_eq

def box27074_12_gram11 : Tree 12 := .close 6 0x107550424231547032707340
private theorem box27074_12_gram11_checked : box27074_12_gram11.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box27074_12_gram11_run (by decide +kernel)

def box27074_12_gram9 : Tree 12 := .split 7 0x429797a4a981a03142a7a1747140 0 7 (157284396116449) box27074_12_gram10 box27074_12_gram11
private theorem box27074_12_gram9_checked : box27074_12_gram9.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box27074_12_gram9_run box27074_12_gram9_left_eq box27074_12_gram9_right_eq box27074_12_gram10_checked box27074_12_gram11_checked

def box27074_12_gram7 : Tree 12 := .split 1 0x9740 4 7 (-163089952817595) box27074_12_gram8 box27074_12_gram9
private theorem box27074_12_gram7_checked : box27074_12_gram7.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram1_right = true :=
  Tree.checkToFrom_split_eq box27074_12_gram7_run box27074_12_gram7_left_eq box27074_12_gram7_right_eq box27074_12_gram8_checked box27074_12_gram9_checked

def box27074_12_gram1 : Tree 12 := .split 0 0x0 0 7 (113718984572452) box27074_12_gram2 box27074_12_gram7
private theorem box27074_12_gram1_checked : box27074_12_gram1.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box27074_12_gram1_run box27074_12_gram1_left_eq box27074_12_gram1_right_eq box27074_12_gram2_checked box27074_12_gram7_checked

private theorem box27074_12_gram12_run : box27074_12_gram0_right.bind (run row27074Orientation.signs 0 0x0) = box27074_12_gram0_right :=
  run_from_zero row27074Orientation.signs 0 box27074_12_gram0_right

private def box27074_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram0_right 0 0 0 7 (108543342980145) false).map Grid.toRows)
private def box27074_12_gram12_left : Option (Grid 12) := box27074_12_gram12_leftRows.map Grid.ofRows
private theorem box27074_12_gram12_left_eq : splitChild? row27074Orientation.signs box27074_12_gram0_right 0 0 0 7 (108543342980145) false = box27074_12_gram12_left := by decide +kernel

private def box27074_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram0_right 0 0 0 7 (108543342980145) true).map Grid.toRows)
private def box27074_12_gram12_right : Option (Grid 12) := box27074_12_gram12_rightRows.map Grid.ofRows
private theorem box27074_12_gram12_right_eq : splitChild? row27074Orientation.signs box27074_12_gram0_right 0 0 0 7 (108543342980145) true = box27074_12_gram12_right := by decide +kernel

private theorem box27074_12_gram13_run : box27074_12_gram12_left.bind (run row27074Orientation.signs 0 0x0) = box27074_12_gram12_left :=
  run_from_zero row27074Orientation.signs 0 box27074_12_gram12_left

private def box27074_12_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram12_left 0 0 4 7 (-72088758595504) false).map Grid.toRows)
private def box27074_12_gram13_left : Option (Grid 12) := box27074_12_gram13_leftRows.map Grid.ofRows
private theorem box27074_12_gram13_left_eq : splitChild? row27074Orientation.signs box27074_12_gram12_left 0 0 4 7 (-72088758595504) false = box27074_12_gram13_left := by decide +kernel

private def box27074_12_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram12_left 0 0 4 7 (-72088758595504) true).map Grid.toRows)
private def box27074_12_gram13_right : Option (Grid 12) := box27074_12_gram13_rightRows.map Grid.ofRows
private theorem box27074_12_gram13_right_eq : splitChild? row27074Orientation.signs box27074_12_gram12_left 0 0 4 7 (-72088758595504) true = box27074_12_gram13_right := by decide +kernel

private def box27074_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram13_left.bind (run row27074Orientation.signs 1 0x42a7))).map Grid.toRows)
private def box27074_12_gram14_run0 : Option (Grid 12) := box27074_12_gram14_run0Rows.map Grid.ofRows
private theorem box27074_12_gram14_run0_eq : (box27074_12_gram13_left.bind (run row27074Orientation.signs 1 0x42a7)) = box27074_12_gram14_run0 := by decide +kernel

private theorem box27074_12_gram14_run : box27074_12_gram13_left.bind (run row27074Orientation.signs 1 0x42a7) = box27074_12_gram14_run0 :=
  box27074_12_gram14_run0_eq

private def box27074_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram14_run0 0 0 0 7 (67565752232301) false).map Grid.toRows)
private def box27074_12_gram14_left : Option (Grid 12) := box27074_12_gram14_leftRows.map Grid.ofRows
private theorem box27074_12_gram14_left_eq : splitChild? row27074Orientation.signs box27074_12_gram14_run0 0 0 0 7 (67565752232301) false = box27074_12_gram14_left := by decide +kernel

private def box27074_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram14_run0 0 0 0 7 (67565752232301) true).map Grid.toRows)
private def box27074_12_gram14_right : Option (Grid 12) := box27074_12_gram14_rightRows.map Grid.ofRows
private theorem box27074_12_gram14_right_eq : splitChild? row27074Orientation.signs box27074_12_gram14_run0 0 0 0 7 (67565752232301) true = box27074_12_gram14_right := by decide +kernel

private def box27074_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram14_left.bind (run row27074Orientation.signs 6 0x324042303210423121303270))).map Grid.toRows)
private def box27074_12_gram15_run0 : Option (Grid 12) := box27074_12_gram15_run0Rows.map Grid.ofRows
private theorem box27074_12_gram15_run0_eq : (box27074_12_gram14_left.bind (run row27074Orientation.signs 6 0x324042303210423121303270)) = box27074_12_gram15_run0 := by decide +kernel

private theorem box27074_12_gram15_run : box27074_12_gram14_left.bind (run row27074Orientation.signs 6 0x324042303210423121303270) = box27074_12_gram15_run0 :=
  box27074_12_gram15_run0_eq

def box27074_12_gram15 : Tree 12 := .close 6 0x324042303210423121303270
private theorem box27074_12_gram15_checked : box27074_12_gram15.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box27074_12_gram15_run (by decide +kernel)

private def box27074_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram14_right.bind (run row27074Orientation.signs 9 0x43212180827042703270734070a480a3a072))).map Grid.toRows)
private def box27074_12_gram16_run0 : Option (Grid 12) := box27074_12_gram16_run0Rows.map Grid.ofRows
private theorem box27074_12_gram16_run0_eq : (box27074_12_gram14_right.bind (run row27074Orientation.signs 9 0x43212180827042703270734070a480a3a072)) = box27074_12_gram16_run0 := by decide +kernel

private theorem box27074_12_gram16_run : box27074_12_gram14_right.bind (run row27074Orientation.signs 9 0x43212180827042703270734070a480a3a072) = box27074_12_gram16_run0 :=
  box27074_12_gram16_run0_eq

def box27074_12_gram16 : Tree 12 := .close 9 0x43212180827042703270734070a480a3a072
private theorem box27074_12_gram16_checked : box27074_12_gram16.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box27074_12_gram16_run (by decide +kernel)

def box27074_12_gram14 : Tree 12 := .split 1 0x42a7 0 7 (67565752232301) box27074_12_gram15 box27074_12_gram16
private theorem box27074_12_gram14_checked : box27074_12_gram14.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram13_left = true :=
  Tree.checkToFrom_split_eq box27074_12_gram14_run box27074_12_gram14_left_eq box27074_12_gram14_right_eq box27074_12_gram15_checked box27074_12_gram16_checked

private theorem box27074_12_gram17_run : box27074_12_gram13_right.bind (run row27074Orientation.signs 0 0x0) = box27074_12_gram13_right :=
  run_from_zero row27074Orientation.signs 0 box27074_12_gram13_right

private def box27074_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram13_right 0 0 0 7 (67565752232301) false).map Grid.toRows)
private def box27074_12_gram17_left : Option (Grid 12) := box27074_12_gram17_leftRows.map Grid.ofRows
private theorem box27074_12_gram17_left_eq : splitChild? row27074Orientation.signs box27074_12_gram13_right 0 0 0 7 (67565752232301) false = box27074_12_gram17_left := by decide +kernel

private def box27074_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram13_right 0 0 0 7 (67565752232301) true).map Grid.toRows)
private def box27074_12_gram17_right : Option (Grid 12) := box27074_12_gram17_rightRows.map Grid.ofRows
private theorem box27074_12_gram17_right_eq : splitChild? row27074Orientation.signs box27074_12_gram13_right 0 0 0 7 (67565752232301) true = box27074_12_gram17_right := by decide +kernel

private def box27074_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram17_left.bind (run row27074Orientation.signs 27 0x407570a4a0735073a0437043a372a07270325471a2414231742142307130213073205410321050212130a17442314270327073407140))).map Grid.toRows)
private def box27074_12_gram18_run0 : Option (Grid 12) := box27074_12_gram18_run0Rows.map Grid.ofRows
private theorem box27074_12_gram18_run0_eq : (box27074_12_gram17_left.bind (run row27074Orientation.signs 27 0x407570a4a0735073a0437043a372a07270325471a2414231742142307130213073205410321050212130a17442314270327073407140)) = box27074_12_gram18_run0 := by decide +kernel

private theorem box27074_12_gram18_run : box27074_12_gram17_left.bind (run row27074Orientation.signs 27 0x407570a4a0735073a0437043a372a07270325471a2414231742142307130213073205410321050212130a17442314270327073407140) = box27074_12_gram18_run0 :=
  box27074_12_gram18_run0_eq

def box27074_12_gram18 : Tree 12 := .close 27 0x407570a4a0735073a0437043a372a07270325471a2414231742142307130213073205410321050212130a17442314270327073407140
private theorem box27074_12_gram18_checked : box27074_12_gram18.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram17_left = true :=
  Tree.checkToFrom_close_eq box27074_12_gram18_run (by decide +kernel)

private def box27074_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram17_right.bind (run row27074Orientation.signs 6 0x4231213080a3a07232707340))).map Grid.toRows)
private def box27074_12_gram19_run0 : Option (Grid 12) := box27074_12_gram19_run0Rows.map Grid.ofRows
private theorem box27074_12_gram19_run0_eq : (box27074_12_gram17_right.bind (run row27074Orientation.signs 6 0x4231213080a3a07232707340)) = box27074_12_gram19_run0 := by decide +kernel

private theorem box27074_12_gram19_run : box27074_12_gram17_right.bind (run row27074Orientation.signs 6 0x4231213080a3a07232707340) = box27074_12_gram19_run0 :=
  box27074_12_gram19_run0_eq

private def box27074_12_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram19_run0 0 0 4 7 (-49338460039981) false).map Grid.toRows)
private def box27074_12_gram19_left : Option (Grid 12) := box27074_12_gram19_leftRows.map Grid.ofRows
private theorem box27074_12_gram19_left_eq : splitChild? row27074Orientation.signs box27074_12_gram19_run0 0 0 4 7 (-49338460039981) false = box27074_12_gram19_left := by decide +kernel

private def box27074_12_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram19_run0 0 0 4 7 (-49338460039981) true).map Grid.toRows)
private def box27074_12_gram19_right : Option (Grid 12) := box27074_12_gram19_rightRows.map Grid.ofRows
private theorem box27074_12_gram19_right_eq : splitChild? row27074Orientation.signs box27074_12_gram19_run0 0 0 4 7 (-49338460039981) true = box27074_12_gram19_right := by decide +kernel

private def box27074_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram19_left.bind (run row27074Orientation.signs 2 0x742042a7))).map Grid.toRows)
private def box27074_12_gram20_run0 : Option (Grid 12) := box27074_12_gram20_run0Rows.map Grid.ofRows
private theorem box27074_12_gram20_run0_eq : (box27074_12_gram19_left.bind (run row27074Orientation.signs 2 0x742042a7)) = box27074_12_gram20_run0 := by decide +kernel

private theorem box27074_12_gram20_run : box27074_12_gram19_left.bind (run row27074Orientation.signs 2 0x742042a7) = box27074_12_gram20_run0 :=
  box27074_12_gram20_run0_eq

def box27074_12_gram20 : Tree 12 := .close 2 0x742042a7
private theorem box27074_12_gram20_checked : box27074_12_gram20.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram19_left = true :=
  Tree.checkToFrom_close_eq box27074_12_gram20_run (by decide +kernel)

private def box27074_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram19_right.bind (run row27074Orientation.signs 18 0x3210804384708043847021303210a2538043a0418470213042a7a174a573327073407140))).map Grid.toRows)
private def box27074_12_gram21_run0 : Option (Grid 12) := box27074_12_gram21_run0Rows.map Grid.ofRows
private theorem box27074_12_gram21_run0_eq : (box27074_12_gram19_right.bind (run row27074Orientation.signs 18 0x3210804384708043847021303210a2538043a0418470213042a7a174a573327073407140)) = box27074_12_gram21_run0 := by decide +kernel

private theorem box27074_12_gram21_run : box27074_12_gram19_right.bind (run row27074Orientation.signs 18 0x3210804384708043847021303210a2538043a0418470213042a7a174a573327073407140) = box27074_12_gram21_run0 :=
  box27074_12_gram21_run0_eq

private def box27074_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram21_run0 0 0 0 7 (88054547606223) false).map Grid.toRows)
private def box27074_12_gram21_left : Option (Grid 12) := box27074_12_gram21_leftRows.map Grid.ofRows
private theorem box27074_12_gram21_left_eq : splitChild? row27074Orientation.signs box27074_12_gram21_run0 0 0 0 7 (88054547606223) false = box27074_12_gram21_left := by decide +kernel

private def box27074_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram21_run0 0 0 0 7 (88054547606223) true).map Grid.toRows)
private def box27074_12_gram21_right : Option (Grid 12) := box27074_12_gram21_rightRows.map Grid.ofRows
private theorem box27074_12_gram21_right_eq : splitChild? row27074Orientation.signs box27074_12_gram21_run0 0 0 0 7 (88054547606223) true = box27074_12_gram21_right := by decide +kernel

private def box27074_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram21_left.bind (run row27074Orientation.signs 10 0x324042a774214230713073203210213032707340))).map Grid.toRows)
private def box27074_12_gram22_run0 : Option (Grid 12) := box27074_12_gram22_run0Rows.map Grid.ofRows
private theorem box27074_12_gram22_run0_eq : (box27074_12_gram21_left.bind (run row27074Orientation.signs 10 0x324042a774214230713073203210213032707340)) = box27074_12_gram22_run0 := by decide +kernel

private theorem box27074_12_gram22_run : box27074_12_gram21_left.bind (run row27074Orientation.signs 10 0x324042a774214230713073203210213032707340) = box27074_12_gram22_run0 :=
  box27074_12_gram22_run0_eq

def box27074_12_gram22 : Tree 12 := .close 10 0x324042a774214230713073203210213032707340
private theorem box27074_12_gram22_checked : box27074_12_gram22.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram21_left = true :=
  Tree.checkToFrom_close_eq box27074_12_gram22_run (by decide +kernel)

private def box27074_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram21_right.bind (run row27074Orientation.signs 32 0x3240321042a7a296928198218270a9402130321092a69174907481438043a9629742978192814231982197218470a2708270a9402130321097b892a68143804392819081a0419031982193218470a27082703240a1404230213092a6a174b753a25381438043a07282718470327073407140))).map Grid.toRows)
private def box27074_12_gram23_run0 : Option (Grid 12) := box27074_12_gram23_run0Rows.map Grid.ofRows
private theorem box27074_12_gram23_run0_eq : (box27074_12_gram21_right.bind (run row27074Orientation.signs 32 0x3240321042a7a296928198218270a9402130321092a69174907481438043a9629742978192814231982197218470a2708270a9402130321097b892a68143804392819081a0419031982193218470a27082703240a1404230213092a6a174b753a25381438043a07282718470327073407140)) = box27074_12_gram23_run0 := by decide +kernel

private def box27074_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram23_run0.bind (run row27074Orientation.signs 25 0x3240321042a7a296928198218270a9402130321092a69174907481438043a9629742978192814231982197218470a2708270))).map Grid.toRows)
private def box27074_12_gram23_run32 : Option (Grid 12) := box27074_12_gram23_run32Rows.map Grid.ofRows
private theorem box27074_12_gram23_run32_eq : (box27074_12_gram23_run0.bind (run row27074Orientation.signs 25 0x3240321042a7a296928198218270a9402130321092a69174907481438043a9629742978192814231982197218470a2708270)) = box27074_12_gram23_run32 := by decide +kernel

private theorem box27074_12_gram23_run : box27074_12_gram21_right.bind (run row27074Orientation.signs 57 0x3240321042a7a296928198218270a9402130321092a69174907481438043a9629742978192814231982197218470a2708270a9402130321097b892a68143804392819081a0419031982193218470a27082703240a1404230213092a6a174b753a25381438043a07282718470327073407140) = box27074_12_gram23_run32 :=
  run_from_eq row27074Orientation.signs 32 25 0x3240321042a7a296928198218270a9402130321092a69174907481438043a9629742978192814231982197218470a2708270a9402130321097b892a68143804392819081a0419031982193218470a27082703240a1404230213092a6a174b753a25381438043a07282718470327073407140 box27074_12_gram23_run0_eq (box27074_12_gram23_run32_eq)

def box27074_12_gram23 : Tree 12 := .close 57 0x3240321042a7a296928198218270a9402130321092a69174907481438043a9629742978192814231982197218470a2708270a9402130321097b892a68143804392819081a0419031982193218470a27082703240a1404230213092a6a174b753a25381438043a07282718470327073407140
private theorem box27074_12_gram23_checked : box27074_12_gram23.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box27074_12_gram23_run (by decide +kernel)

def box27074_12_gram21 : Tree 12 := .split 18 0x3210804384708043847021303210a2538043a0418470213042a7a174a573327073407140 0 7 (88054547606223) box27074_12_gram22 box27074_12_gram23
private theorem box27074_12_gram21_checked : box27074_12_gram21.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram19_right = true :=
  Tree.checkToFrom_split_eq box27074_12_gram21_run box27074_12_gram21_left_eq box27074_12_gram21_right_eq box27074_12_gram22_checked box27074_12_gram23_checked

def box27074_12_gram19 : Tree 12 := .split 6 0x4231213080a3a07232707340 4 7 (-49338460039981) box27074_12_gram20 box27074_12_gram21
private theorem box27074_12_gram19_checked : box27074_12_gram19.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box27074_12_gram19_run box27074_12_gram19_left_eq box27074_12_gram19_right_eq box27074_12_gram20_checked box27074_12_gram21_checked

def box27074_12_gram17 : Tree 12 := .split 0 0x0 0 7 (67565752232301) box27074_12_gram18 box27074_12_gram19
private theorem box27074_12_gram17_checked : box27074_12_gram17.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram13_right = true :=
  Tree.checkToFrom_split_eq box27074_12_gram17_run box27074_12_gram17_left_eq box27074_12_gram17_right_eq box27074_12_gram18_checked box27074_12_gram19_checked

def box27074_12_gram13 : Tree 12 := .split 0 0x0 4 7 (-72088758595504) box27074_12_gram14 box27074_12_gram17
private theorem box27074_12_gram13_checked : box27074_12_gram13.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram12_left = true :=
  Tree.checkToFrom_split_eq box27074_12_gram13_run box27074_12_gram13_left_eq box27074_12_gram13_right_eq box27074_12_gram14_checked box27074_12_gram17_checked

private theorem box27074_12_gram24_run : box27074_12_gram12_right.bind (run row27074Orientation.signs 0 0x0) = box27074_12_gram12_right :=
  run_from_zero row27074Orientation.signs 0 box27074_12_gram12_right

private def box27074_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram12_right 0 0 4 7 (-72088758595504) false).map Grid.toRows)
private def box27074_12_gram24_left : Option (Grid 12) := box27074_12_gram24_leftRows.map Grid.ofRows
private theorem box27074_12_gram24_left_eq : splitChild? row27074Orientation.signs box27074_12_gram12_right 0 0 4 7 (-72088758595504) false = box27074_12_gram24_left := by decide +kernel

private def box27074_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram12_right 0 0 4 7 (-72088758595504) true).map Grid.toRows)
private def box27074_12_gram24_right : Option (Grid 12) := box27074_12_gram24_rightRows.map Grid.ofRows
private theorem box27074_12_gram24_right_eq : splitChild? row27074Orientation.signs box27074_12_gram12_right 0 0 4 7 (-72088758595504) true = box27074_12_gram24_right := by decide +kernel

private def box27074_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram24_left.bind (run row27074Orientation.signs 32 0x42a721a750a770a4a174a072a041714070a4a174a253a041327073407140a13070a4a174a0727341a0417140a13070a4a174a253a072a0317140a13070a4a174a573a253a0727341a0317140a13070a4a174a573a253a0727341a0317140a13070a4a174a573a0727341a0317140a13070a4a174a072a0317140a13070a4a174a072a0317140a13070a4a031a130a174a0317140a174a07270417140))).map Grid.toRows)
private def box27074_12_gram25_run0 : Option (Grid 12) := box27074_12_gram25_run0Rows.map Grid.ofRows
private theorem box27074_12_gram25_run0_eq : (box27074_12_gram24_left.bind (run row27074Orientation.signs 32 0x42a721a750a770a4a174a072a041714070a4a174a253a041327073407140a13070a4a174a0727341a0417140a13070a4a174a253a072a0317140a13070a4a174a573a253a0727341a0317140a13070a4a174a573a253a0727341a0317140a13070a4a174a573a0727341a0317140a13070a4a174a072a0317140a13070a4a174a072a0317140a13070a4a031a130a174a0317140a174a07270417140)) = box27074_12_gram25_run0 := by decide +kernel

private def box27074_12_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram25_run0.bind (run row27074Orientation.signs 32 0x42a721a750a770a4a174a072a041714070a4a174a253a041327073407140a13070a4a174a0727341a0417140a13070a4a174a253a072a0317140a13070a4a174a573a253a0727341a0317140a13070a4a174a573a253a0727341a031))).map Grid.toRows)
private def box27074_12_gram25_run32 : Option (Grid 12) := box27074_12_gram25_run32Rows.map Grid.ofRows
private theorem box27074_12_gram25_run32_eq : (box27074_12_gram25_run0.bind (run row27074Orientation.signs 32 0x42a721a750a770a4a174a072a041714070a4a174a253a041327073407140a13070a4a174a0727341a0417140a13070a4a174a253a072a0317140a13070a4a174a573a253a0727341a0317140a13070a4a174a573a253a0727341a031)) = box27074_12_gram25_run32 := by decide +kernel

private def box27074_12_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram25_run32.bind (run row27074Orientation.signs 14 0x42a721a750a770a4a174a072a041714070a4a174a253a04132707340))).map Grid.toRows)
private def box27074_12_gram25_run64 : Option (Grid 12) := box27074_12_gram25_run64Rows.map Grid.ofRows
private theorem box27074_12_gram25_run64_eq : (box27074_12_gram25_run32.bind (run row27074Orientation.signs 14 0x42a721a750a770a4a174a072a041714070a4a174a253a04132707340)) = box27074_12_gram25_run64 := by decide +kernel

private theorem box27074_12_gram25_run : box27074_12_gram24_left.bind (run row27074Orientation.signs 78 0x42a721a750a770a4a174a072a041714070a4a174a253a041327073407140a13070a4a174a0727341a0417140a13070a4a174a253a072a0317140a13070a4a174a573a253a0727341a0317140a13070a4a174a573a253a0727341a0317140a13070a4a174a573a0727341a0317140a13070a4a174a072a0317140a13070a4a174a072a0317140a13070a4a031a130a174a0317140a174a07270417140) = box27074_12_gram25_run64 :=
  run_from_eq row27074Orientation.signs 32 46 0x42a721a750a770a4a174a072a041714070a4a174a253a041327073407140a13070a4a174a0727341a0417140a13070a4a174a253a072a0317140a13070a4a174a573a253a0727341a0317140a13070a4a174a573a253a0727341a0317140a13070a4a174a573a0727341a0317140a13070a4a174a072a0317140a13070a4a174a072a0317140a13070a4a031a130a174a0317140a174a07270417140 box27074_12_gram25_run0_eq (run_from_eq row27074Orientation.signs 32 14 0x42a721a750a770a4a174a072a041714070a4a174a253a041327073407140a13070a4a174a0727341a0417140a13070a4a174a253a072a0317140a13070a4a174a573a253a0727341a0317140a13070a4a174a573a253a0727341a031 box27074_12_gram25_run32_eq (box27074_12_gram25_run64_eq))

private def box27074_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram25_run64 0 0 4 7 (-94839057151027) false).map Grid.toRows)
private def box27074_12_gram25_left : Option (Grid 12) := box27074_12_gram25_leftRows.map Grid.ofRows
private theorem box27074_12_gram25_left_eq : splitChild? row27074Orientation.signs box27074_12_gram25_run64 0 0 4 7 (-94839057151027) false = box27074_12_gram25_left := by decide +kernel

private def box27074_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram25_run64 0 0 4 7 (-94839057151027) true).map Grid.toRows)
private def box27074_12_gram25_right : Option (Grid 12) := box27074_12_gram25_rightRows.map Grid.ofRows
private theorem box27074_12_gram25_right_eq : splitChild? row27074Orientation.signs box27074_12_gram25_run64 0 0 4 7 (-94839057151027) true = box27074_12_gram25_right := by decide +kernel

private def box27074_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram25_left.bind (run row27074Orientation.signs 5 0xa74174a0a1407140a130))).map Grid.toRows)
private def box27074_12_gram26_run0 : Option (Grid 12) := box27074_12_gram26_run0Rows.map Grid.ofRows
private theorem box27074_12_gram26_run0_eq : (box27074_12_gram25_left.bind (run row27074Orientation.signs 5 0xa74174a0a1407140a130)) = box27074_12_gram26_run0 := by decide +kernel

private theorem box27074_12_gram26_run : box27074_12_gram25_left.bind (run row27074Orientation.signs 5 0xa74174a0a1407140a130) = box27074_12_gram26_run0 :=
  box27074_12_gram26_run0_eq

def box27074_12_gram26 : Tree 12 := .close 5 0xa74174a0a1407140a130
private theorem box27074_12_gram26_checked : box27074_12_gram26.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram25_left = true :=
  Tree.checkToFrom_close_eq box27074_12_gram26_run (by decide +kernel)

private def box27074_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram25_right.bind (run row27074Orientation.signs 6 0x704270414231215042303210))).map Grid.toRows)
private def box27074_12_gram27_run0 : Option (Grid 12) := box27074_12_gram27_run0Rows.map Grid.ofRows
private theorem box27074_12_gram27_run0_eq : (box27074_12_gram25_right.bind (run row27074Orientation.signs 6 0x704270414231215042303210)) = box27074_12_gram27_run0 := by decide +kernel

private theorem box27074_12_gram27_run : box27074_12_gram25_right.bind (run row27074Orientation.signs 6 0x704270414231215042303210) = box27074_12_gram27_run0 :=
  box27074_12_gram27_run0_eq

def box27074_12_gram27 : Tree 12 := .close 6 0x704270414231215042303210
private theorem box27074_12_gram27_checked : box27074_12_gram27.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram25_right = true :=
  Tree.checkToFrom_close_eq box27074_12_gram27_run (by decide +kernel)

def box27074_12_gram25 : Tree 12 := .split 78 0x42a721a750a770a4a174a072a041714070a4a174a253a041327073407140a13070a4a174a0727341a0417140a13070a4a174a253a072a0317140a13070a4a174a573a253a0727341a0317140a13070a4a174a573a253a0727341a0317140a13070a4a174a573a0727341a0317140a13070a4a174a072a0317140a13070a4a174a072a0317140a13070a4a031a130a174a0317140a174a07270417140 4 7 (-94839057151027) box27074_12_gram26 box27074_12_gram27
private theorem box27074_12_gram25_checked : box27074_12_gram25.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box27074_12_gram25_run box27074_12_gram25_left_eq box27074_12_gram25_right_eq box27074_12_gram26_checked box27074_12_gram27_checked

private def box27074_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram24_right.bind (run row27074Orientation.signs 13 0x80a34283a072827080a3a253a072a57384717140734170417140))).map Grid.toRows)
private def box27074_12_gram28_run0 : Option (Grid 12) := box27074_12_gram28_run0Rows.map Grid.ofRows
private theorem box27074_12_gram28_run0_eq : (box27074_12_gram24_right.bind (run row27074Orientation.signs 13 0x80a34283a072827080a3a253a072a57384717140734170417140)) = box27074_12_gram28_run0 := by decide +kernel

private theorem box27074_12_gram28_run : box27074_12_gram24_right.bind (run row27074Orientation.signs 13 0x80a34283a072827080a3a253a072a57384717140734170417140) = box27074_12_gram28_run0 :=
  box27074_12_gram28_run0_eq

private def box27074_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram28_run0 0 0 0 7 (134836408814609) false).map Grid.toRows)
private def box27074_12_gram28_left : Option (Grid 12) := box27074_12_gram28_leftRows.map Grid.ofRows
private theorem box27074_12_gram28_left_eq : splitChild? row27074Orientation.signs box27074_12_gram28_run0 0 0 0 7 (134836408814609) false = box27074_12_gram28_left := by decide +kernel

private def box27074_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram28_run0 0 0 0 7 (134836408814609) true).map Grid.toRows)
private def box27074_12_gram28_right : Option (Grid 12) := box27074_12_gram28_rightRows.map Grid.ofRows
private theorem box27074_12_gram28_right_eq : splitChild? row27074Orientation.signs box27074_12_gram28_run0 0 0 0 7 (134836408814609) true = box27074_12_gram28_right := by decide +kernel

private def box27074_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram28_left.bind (run row27074Orientation.signs 15 0x92a6a270a072a041a140a130a174a253a072423121808270327073407140))).map Grid.toRows)
private def box27074_12_gram29_run0 : Option (Grid 12) := box27074_12_gram29_run0Rows.map Grid.ofRows
private theorem box27074_12_gram29_run0_eq : (box27074_12_gram28_left.bind (run row27074Orientation.signs 15 0x92a6a270a072a041a140a130a174a253a072423121808270327073407140)) = box27074_12_gram29_run0 := by decide +kernel

private theorem box27074_12_gram29_run : box27074_12_gram28_left.bind (run row27074Orientation.signs 15 0x92a6a270a072a041a140a130a174a253a072423121808270327073407140) = box27074_12_gram29_run0 :=
  box27074_12_gram29_run0_eq

private def box27074_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram29_run0 0 0 4 7 (-49338460039981) false).map Grid.toRows)
private def box27074_12_gram29_left : Option (Grid 12) := box27074_12_gram29_leftRows.map Grid.ofRows
private theorem box27074_12_gram29_left_eq : splitChild? row27074Orientation.signs box27074_12_gram29_run0 0 0 4 7 (-49338460039981) false = box27074_12_gram29_left := by decide +kernel

private def box27074_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_12_gram29_run0 0 0 4 7 (-49338460039981) true).map Grid.toRows)
private def box27074_12_gram29_right : Option (Grid 12) := box27074_12_gram29_rightRows.map Grid.ofRows
private theorem box27074_12_gram29_right_eq : splitChild? row27074Orientation.signs box27074_12_gram29_run0 0 0 4 7 (-49338460039981) true = box27074_12_gram29_right := by decide +kernel

private def box27074_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram29_left.bind (run row27074Orientation.signs 2 0xa1747140))).map Grid.toRows)
private def box27074_12_gram30_run0 : Option (Grid 12) := box27074_12_gram30_run0Rows.map Grid.ofRows
private theorem box27074_12_gram30_run0_eq : (box27074_12_gram29_left.bind (run row27074Orientation.signs 2 0xa1747140)) = box27074_12_gram30_run0 := by decide +kernel

private theorem box27074_12_gram30_run : box27074_12_gram29_left.bind (run row27074Orientation.signs 2 0xa1747140) = box27074_12_gram30_run0 :=
  box27074_12_gram30_run0_eq

def box27074_12_gram30 : Tree 12 := .close 2 0xa1747140
private theorem box27074_12_gram30_checked : box27074_12_gram30.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box27074_12_gram30_run (by decide +kernel)

private def box27074_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram29_right.bind (run row27074Orientation.signs 32 0x5420541052a75087a2964296708380438072829192819821852184708270a940214064a942a792a6a29692749174907481438072a9628291978184719821a94092a692749174907481438043a962978198718471a9409274917490749742978150419821972197b892a69821a2708270a940213032108143804354a19081a571a0419821847082702130321042a7a1742174b7538043847197514270327073407140))).map Grid.toRows)
private def box27074_12_gram31_run0 : Option (Grid 12) := box27074_12_gram31_run0Rows.map Grid.ofRows
private theorem box27074_12_gram31_run0_eq : (box27074_12_gram29_right.bind (run row27074Orientation.signs 32 0x5420541052a75087a2964296708380438072829192819821852184708270a940214064a942a792a6a29692749174907481438072a9628291978184719821a94092a692749174907481438043a962978198718471a9409274917490749742978150419821972197b892a69821a2708270a940213032108143804354a19081a571a0419821847082702130321042a7a1742174b7538043847197514270327073407140)) = box27074_12_gram31_run0 := by decide +kernel

private def box27074_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram31_run0.bind (run row27074Orientation.signs 32 0x5420541052a75087a2964296708380438072829192819821852184708270a940214064a942a792a6a29692749174907481438072a9628291978184719821a94092a692749174907481438043a962978198718471a940927491749074974297815041))).map Grid.toRows)
private def box27074_12_gram31_run32 : Option (Grid 12) := box27074_12_gram31_run32Rows.map Grid.ofRows
private theorem box27074_12_gram31_run32_eq : (box27074_12_gram31_run0.bind (run row27074Orientation.signs 32 0x5420541052a75087a2964296708380438072829192819821852184708270a940214064a942a792a6a29692749174907481438072a9628291978184719821a94092a692749174907481438043a962978198718471a940927491749074974297815041)) = box27074_12_gram31_run32 := by decide +kernel

private def box27074_12_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram31_run32.bind (run row27074Orientation.signs 17 0x5420541052a75087a2964296708380438072829192819821852184708270a9402140))).map Grid.toRows)
private def box27074_12_gram31_run64 : Option (Grid 12) := box27074_12_gram31_run64Rows.map Grid.ofRows
private theorem box27074_12_gram31_run64_eq : (box27074_12_gram31_run32.bind (run row27074Orientation.signs 17 0x5420541052a75087a2964296708380438072829192819821852184708270a9402140)) = box27074_12_gram31_run64 := by decide +kernel

private theorem box27074_12_gram31_run : box27074_12_gram29_right.bind (run row27074Orientation.signs 81 0x5420541052a75087a2964296708380438072829192819821852184708270a940214064a942a792a6a29692749174907481438072a9628291978184719821a94092a692749174907481438043a962978198718471a9409274917490749742978150419821972197b892a69821a2708270a940213032108143804354a19081a571a0419821847082702130321042a7a1742174b7538043847197514270327073407140) = box27074_12_gram31_run64 :=
  run_from_eq row27074Orientation.signs 32 49 0x5420541052a75087a2964296708380438072829192819821852184708270a940214064a942a792a6a29692749174907481438072a9628291978184719821a94092a692749174907481438043a962978198718471a9409274917490749742978150419821972197b892a69821a2708270a940213032108143804354a19081a571a0419821847082702130321042a7a1742174b7538043847197514270327073407140 box27074_12_gram31_run0_eq (run_from_eq row27074Orientation.signs 32 17 0x5420541052a75087a2964296708380438072829192819821852184708270a940214064a942a792a6a29692749174907481438072a9628291978184719821a94092a692749174907481438043a962978198718471a940927491749074974297815041 box27074_12_gram31_run32_eq (box27074_12_gram31_run64_eq))

def box27074_12_gram31 : Tree 12 := .close 81 0x5420541052a75087a2964296708380438072829192819821852184708270a940214064a942a792a6a29692749174907481438072a9628291978184719821a94092a692749174907481438043a962978198718471a9409274917490749742978150419821972197b892a69821a2708270a940213032108143804354a19081a571a0419821847082702130321042a7a1742174b7538043847197514270327073407140
private theorem box27074_12_gram31_checked : box27074_12_gram31.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram29_right = true :=
  Tree.checkToFrom_close_eq box27074_12_gram31_run (by decide +kernel)

def box27074_12_gram29 : Tree 12 := .split 15 0x92a6a270a072a041a140a130a174a253a072423121808270327073407140 4 7 (-49338460039981) box27074_12_gram30 box27074_12_gram31
private theorem box27074_12_gram29_checked : box27074_12_gram29.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box27074_12_gram29_run box27074_12_gram29_left_eq box27074_12_gram29_right_eq box27074_12_gram30_checked box27074_12_gram31_checked

private def box27074_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_12_gram28_right.bind (run row27074Orientation.signs 15 0x1075504154a0a07254a1a571a041a140a130a174a253a053507132707140))).map Grid.toRows)
private def box27074_12_gram32_run0 : Option (Grid 12) := box27074_12_gram32_run0Rows.map Grid.ofRows
private theorem box27074_12_gram32_run0_eq : (box27074_12_gram28_right.bind (run row27074Orientation.signs 15 0x1075504154a0a07254a1a571a041a140a130a174a253a053507132707140)) = box27074_12_gram32_run0 := by decide +kernel

private theorem box27074_12_gram32_run : box27074_12_gram28_right.bind (run row27074Orientation.signs 15 0x1075504154a0a07254a1a571a041a140a130a174a253a053507132707140) = box27074_12_gram32_run0 :=
  box27074_12_gram32_run0_eq

def box27074_12_gram32 : Tree 12 := .close 15 0x1075504154a0a07254a1a571a041a140a130a174a253a053507132707140
private theorem box27074_12_gram32_checked : box27074_12_gram32.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box27074_12_gram32_run (by decide +kernel)

def box27074_12_gram28 : Tree 12 := .split 13 0x80a34283a072827080a3a253a072a57384717140734170417140 0 7 (134836408814609) box27074_12_gram29 box27074_12_gram32
private theorem box27074_12_gram28_checked : box27074_12_gram28.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box27074_12_gram28_run box27074_12_gram28_left_eq box27074_12_gram28_right_eq box27074_12_gram29_checked box27074_12_gram32_checked

def box27074_12_gram24 : Tree 12 := .split 0 0x0 4 7 (-72088758595504) box27074_12_gram25 box27074_12_gram28
private theorem box27074_12_gram24_checked : box27074_12_gram24.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box27074_12_gram24_run box27074_12_gram24_left_eq box27074_12_gram24_right_eq box27074_12_gram25_checked box27074_12_gram28_checked

def box27074_12_gram12 : Tree 12 := .split 0 0x0 0 7 (108543342980145) box27074_12_gram13 box27074_12_gram24
private theorem box27074_12_gram12_checked : box27074_12_gram12.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box27074_12_gram12_run box27074_12_gram12_left_eq box27074_12_gram12_right_eq box27074_12_gram13_checked box27074_12_gram24_checked

def box27074_12_gram0 : Tree 12 := .split 14 0xa2534210321021505021215084a3a573a04370525491827190415021 4 7 (-117589355706549) box27074_12_gram1 box27074_12_gram12
private theorem box27074_12_gram0_checked : box27074_12_gram0.checkToFrom row27074Orientation.signs (fun _ => false) box27074_12_start = true :=
  Tree.checkToFrom_split_eq box27074_12_gram0_run box27074_12_gram0_left_eq box27074_12_gram0_right_eq box27074_12_gram1_checked box27074_12_gram12_checked

def box27074_12 : CoherenceTree 12 := .box box27074_12_gram0

theorem box27074_12_checked : box27074_12.withAngles row27074Pattern row27074Orientation.signs row27074Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27074Pattern) (s := row27074Orientation.signs) (cuts := row27074Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box27074_12_gram0)
    box27074_12_start_eq box27074_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
