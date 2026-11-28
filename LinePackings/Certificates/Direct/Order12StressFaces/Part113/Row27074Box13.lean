module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27074 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27074_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27074Pattern row27074Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27074_13_start : Option (Grid 12) := box27074_13_startRows.map Grid.ofRows
private theorem box27074_13_start_eq : (some (angleStart row27074Pattern row27074Cuts (208590549928640, 208959985835573))) = box27074_13_start := by decide +kernel

private def box27074_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_start.bind (run row27074Orientation.signs 10 0xa2533210215050212150a573a043705254919041))).map Grid.toRows)
private def box27074_13_gram0_run0 : Option (Grid 12) := box27074_13_gram0_run0Rows.map Grid.ofRows
private theorem box27074_13_gram0_run0_eq : (box27074_13_start.bind (run row27074Orientation.signs 10 0xa2533210215050212150a573a043705254919041)) = box27074_13_gram0_run0 := by decide +kernel

private theorem box27074_13_gram0_run : box27074_13_start.bind (run row27074Orientation.signs 10 0xa2533210215050212150a573a043705254919041) = box27074_13_gram0_run0 :=
  box27074_13_gram0_run0_eq

private def box27074_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram0_run0 0 0 4 7 (-118321138968951) false).map Grid.toRows)
private def box27074_13_gram0_left : Option (Grid 12) := box27074_13_gram0_leftRows.map Grid.ofRows
private theorem box27074_13_gram0_left_eq : splitChild? row27074Orientation.signs box27074_13_gram0_run0 0 0 4 7 (-118321138968951) false = box27074_13_gram0_left := by decide +kernel

private def box27074_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram0_run0 0 0 4 7 (-118321138968951) true).map Grid.toRows)
private def box27074_13_gram0_right : Option (Grid 12) := box27074_13_gram0_rightRows.map Grid.ofRows
private theorem box27074_13_gram0_right_eq : splitChild? row27074Orientation.signs box27074_13_gram0_run0 0 0 4 7 (-118321138968951) true = box27074_13_gram0_right := by decide +kernel

private theorem box27074_13_gram1_run : box27074_13_gram0_left.bind (run row27074Orientation.signs 0 0x0) = box27074_13_gram0_left :=
  run_from_zero row27074Orientation.signs 0 box27074_13_gram0_left

private def box27074_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram0_left 0 0 0 7 (113807947509048) false).map Grid.toRows)
private def box27074_13_gram1_left : Option (Grid 12) := box27074_13_gram1_leftRows.map Grid.ofRows
private theorem box27074_13_gram1_left_eq : splitChild? row27074Orientation.signs box27074_13_gram0_left 0 0 0 7 (113807947509048) false = box27074_13_gram1_left := by decide +kernel

private def box27074_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram0_left 0 0 0 7 (113807947509048) true).map Grid.toRows)
private def box27074_13_gram1_right : Option (Grid 12) := box27074_13_gram1_rightRows.map Grid.ofRows
private theorem box27074_13_gram1_right_eq : splitChild? row27074Orientation.signs box27074_13_gram0_left 0 0 0 7 (113807947509048) true = box27074_13_gram1_right := by decide +kernel

private def box27074_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram1_left.bind (run row27074Orientation.signs 1 0x7130))).map Grid.toRows)
private def box27074_13_gram2_run0 : Option (Grid 12) := box27074_13_gram2_run0Rows.map Grid.ofRows
private theorem box27074_13_gram2_run0_eq : (box27074_13_gram1_left.bind (run row27074Orientation.signs 1 0x7130)) = box27074_13_gram2_run0 := by decide +kernel

private theorem box27074_13_gram2_run : box27074_13_gram1_left.bind (run row27074Orientation.signs 1 0x7130) = box27074_13_gram2_run0 :=
  box27074_13_gram2_run0_eq

private def box27074_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram2_run0 0 0 4 7 (-163598272056227) false).map Grid.toRows)
private def box27074_13_gram2_left : Option (Grid 12) := box27074_13_gram2_leftRows.map Grid.ofRows
private theorem box27074_13_gram2_left_eq : splitChild? row27074Orientation.signs box27074_13_gram2_run0 0 0 4 7 (-163598272056227) false = box27074_13_gram2_left := by decide +kernel

private def box27074_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram2_run0 0 0 4 7 (-163598272056227) true).map Grid.toRows)
private def box27074_13_gram2_right : Option (Grid 12) := box27074_13_gram2_rightRows.map Grid.ofRows
private theorem box27074_13_gram2_right_eq : splitChild? row27074Orientation.signs box27074_13_gram2_run0 0 0 4 7 (-163598272056227) true = box27074_13_gram2_right := by decide +kernel

private def box27074_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram2_left.bind (run row27074Orientation.signs 4 0x732032a770437340))).map Grid.toRows)
private def box27074_13_gram3_run0 : Option (Grid 12) := box27074_13_gram3_run0Rows.map Grid.ofRows
private theorem box27074_13_gram3_run0_eq : (box27074_13_gram2_left.bind (run row27074Orientation.signs 4 0x732032a770437340)) = box27074_13_gram3_run0 := by decide +kernel

private theorem box27074_13_gram3_run : box27074_13_gram2_left.bind (run row27074Orientation.signs 4 0x732032a770437340) = box27074_13_gram3_run0 :=
  box27074_13_gram3_run0_eq

def box27074_13_gram3 : Tree 12 := .close 4 0x732032a770437340
private theorem box27074_13_gram3_checked : box27074_13_gram3.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box27074_13_gram3_run (by decide +kernel)

private def box27074_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram2_right.bind (run row27074Orientation.signs 2 0xa031a174))).map Grid.toRows)
private def box27074_13_gram4_run0 : Option (Grid 12) := box27074_13_gram4_run0Rows.map Grid.ofRows
private theorem box27074_13_gram4_run0_eq : (box27074_13_gram2_right.bind (run row27074Orientation.signs 2 0xa031a174)) = box27074_13_gram4_run0 := by decide +kernel

private theorem box27074_13_gram4_run : box27074_13_gram2_right.bind (run row27074Orientation.signs 2 0xa031a174) = box27074_13_gram4_run0 :=
  box27074_13_gram4_run0_eq

private def box27074_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram4_run0 0 0 0 7 (70745119805688) false).map Grid.toRows)
private def box27074_13_gram4_left : Option (Grid 12) := box27074_13_gram4_leftRows.map Grid.ofRows
private theorem box27074_13_gram4_left_eq : splitChild? row27074Orientation.signs box27074_13_gram4_run0 0 0 0 7 (70745119805688) false = box27074_13_gram4_left := by decide +kernel

private def box27074_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram4_run0 0 0 0 7 (70745119805688) true).map Grid.toRows)
private def box27074_13_gram4_right : Option (Grid 12) := box27074_13_gram4_rightRows.map Grid.ofRows
private theorem box27074_13_gram4_right_eq : splitChild? row27074Orientation.signs box27074_13_gram4_run0 0 0 0 7 (70745119805688) true = box27074_13_gram4_right := by decide +kernel

private def box27074_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram4_left.bind (run row27074Orientation.signs 8 0x4230321032414231213042a732a77340))).map Grid.toRows)
private def box27074_13_gram5_run0 : Option (Grid 12) := box27074_13_gram5_run0Rows.map Grid.ofRows
private theorem box27074_13_gram5_run0_eq : (box27074_13_gram4_left.bind (run row27074Orientation.signs 8 0x4230321032414231213042a732a77340)) = box27074_13_gram5_run0 := by decide +kernel

private theorem box27074_13_gram5_run : box27074_13_gram4_left.bind (run row27074Orientation.signs 8 0x4230321032414231213042a732a77340) = box27074_13_gram5_run0 :=
  box27074_13_gram5_run0_eq

def box27074_13_gram5 : Tree 12 := .close 8 0x4230321032414231213042a732a77340
private theorem box27074_13_gram5_checked : box27074_13_gram5.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box27074_13_gram5_run (by decide +kernel)

private def box27074_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram4_right.bind (run row27074Orientation.signs 2 0x70a4a072))).map Grid.toRows)
private def box27074_13_gram6_run0 : Option (Grid 12) := box27074_13_gram6_run0Rows.map Grid.ofRows
private theorem box27074_13_gram6_run0_eq : (box27074_13_gram4_right.bind (run row27074Orientation.signs 2 0x70a4a072)) = box27074_13_gram6_run0 := by decide +kernel

private theorem box27074_13_gram6_run : box27074_13_gram4_right.bind (run row27074Orientation.signs 2 0x70a4a072) = box27074_13_gram6_run0 :=
  box27074_13_gram6_run0_eq

def box27074_13_gram6 : Tree 12 := .close 2 0x70a4a072
private theorem box27074_13_gram6_checked : box27074_13_gram6.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box27074_13_gram6_run (by decide +kernel)

def box27074_13_gram4 : Tree 12 := .split 2 0xa031a174 0 7 (70745119805688) box27074_13_gram5 box27074_13_gram6
private theorem box27074_13_gram4_checked : box27074_13_gram4.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27074_13_gram4_run box27074_13_gram4_left_eq box27074_13_gram4_right_eq box27074_13_gram5_checked box27074_13_gram6_checked

def box27074_13_gram2 : Tree 12 := .split 1 0x7130 4 7 (-163598272056227) box27074_13_gram3 box27074_13_gram4
private theorem box27074_13_gram2_checked : box27074_13_gram2.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27074_13_gram2_run box27074_13_gram2_left_eq box27074_13_gram2_right_eq box27074_13_gram3_checked box27074_13_gram4_checked

private def box27074_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram1_right.bind (run row27074Orientation.signs 1 0x9740))).map Grid.toRows)
private def box27074_13_gram7_run0 : Option (Grid 12) := box27074_13_gram7_run0Rows.map Grid.ofRows
private theorem box27074_13_gram7_run0_eq : (box27074_13_gram1_right.bind (run row27074Orientation.signs 1 0x9740)) = box27074_13_gram7_run0 := by decide +kernel

private theorem box27074_13_gram7_run : box27074_13_gram1_right.bind (run row27074Orientation.signs 1 0x9740) = box27074_13_gram7_run0 :=
  box27074_13_gram7_run0_eq

private def box27074_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram7_run0 0 0 4 7 (-163640562402262) false).map Grid.toRows)
private def box27074_13_gram7_left : Option (Grid 12) := box27074_13_gram7_leftRows.map Grid.ofRows
private theorem box27074_13_gram7_left_eq : splitChild? row27074Orientation.signs box27074_13_gram7_run0 0 0 4 7 (-163640562402262) false = box27074_13_gram7_left := by decide +kernel

private def box27074_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram7_run0 0 0 4 7 (-163640562402262) true).map Grid.toRows)
private def box27074_13_gram7_right : Option (Grid 12) := box27074_13_gram7_rightRows.map Grid.ofRows
private theorem box27074_13_gram7_right_eq : splitChild? row27074Orientation.signs box27074_13_gram7_run0 0 0 4 7 (-163640562402262) true = box27074_13_gram7_right := by decide +kernel

private def box27074_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram7_left.bind (run row27074Orientation.signs 3 0x732032a773a4))).map Grid.toRows)
private def box27074_13_gram8_run0 : Option (Grid 12) := box27074_13_gram8_run0Rows.map Grid.ofRows
private theorem box27074_13_gram8_run0_eq : (box27074_13_gram7_left.bind (run row27074Orientation.signs 3 0x732032a773a4)) = box27074_13_gram8_run0 := by decide +kernel

private theorem box27074_13_gram8_run : box27074_13_gram7_left.bind (run row27074Orientation.signs 3 0x732032a773a4) = box27074_13_gram8_run0 :=
  box27074_13_gram8_run0_eq

def box27074_13_gram8 : Tree 12 := .close 3 0x732032a773a4
private theorem box27074_13_gram8_checked : box27074_13_gram8.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box27074_13_gram8_run (by decide +kernel)

private def box27074_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram7_right.bind (run row27074Orientation.signs 8 0x429792a697a4a981a03142a7a1747140))).map Grid.toRows)
private def box27074_13_gram9_run0 : Option (Grid 12) := box27074_13_gram9_run0Rows.map Grid.ofRows
private theorem box27074_13_gram9_run0_eq : (box27074_13_gram7_right.bind (run row27074Orientation.signs 8 0x429792a697a4a981a03142a7a1747140)) = box27074_13_gram9_run0 := by decide +kernel

private theorem box27074_13_gram9_run : box27074_13_gram7_right.bind (run row27074Orientation.signs 8 0x429792a697a4a981a03142a7a1747140) = box27074_13_gram9_run0 :=
  box27074_13_gram9_run0_eq

private def box27074_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram9_run0 0 0 0 7 (156870775212408) false).map Grid.toRows)
private def box27074_13_gram9_left : Option (Grid 12) := box27074_13_gram9_leftRows.map Grid.ofRows
private theorem box27074_13_gram9_left_eq : splitChild? row27074Orientation.signs box27074_13_gram9_run0 0 0 0 7 (156870775212408) false = box27074_13_gram9_left := by decide +kernel

private def box27074_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram9_run0 0 0 0 7 (156870775212408) true).map Grid.toRows)
private def box27074_13_gram9_right : Option (Grid 12) := box27074_13_gram9_rightRows.map Grid.ofRows
private theorem box27074_13_gram9_right_eq : splitChild? row27074Orientation.signs box27074_13_gram9_run0 0 0 0 7 (156870775212408) true = box27074_13_gram9_right := by decide +kernel

private def box27074_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram9_left.bind (run row27074Orientation.signs 4 0x40a770a4a074a072))).map Grid.toRows)
private def box27074_13_gram10_run0 : Option (Grid 12) := box27074_13_gram10_run0Rows.map Grid.ofRows
private theorem box27074_13_gram10_run0_eq : (box27074_13_gram9_left.bind (run row27074Orientation.signs 4 0x40a770a4a074a072)) = box27074_13_gram10_run0 := by decide +kernel

private theorem box27074_13_gram10_run : box27074_13_gram9_left.bind (run row27074Orientation.signs 4 0x40a770a4a074a072) = box27074_13_gram10_run0 :=
  box27074_13_gram10_run0_eq

def box27074_13_gram10 : Tree 12 := .close 4 0x40a770a4a074a072
private theorem box27074_13_gram10_checked : box27074_13_gram10.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box27074_13_gram10_run (by decide +kernel)

private def box27074_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram9_right.bind (run row27074Orientation.signs 20 0x209792a6a296907597a4a2539052705295425042a971905153415041423154703270974073407140))).map Grid.toRows)
private def box27074_13_gram11_run0 : Option (Grid 12) := box27074_13_gram11_run0Rows.map Grid.ofRows
private theorem box27074_13_gram11_run0_eq : (box27074_13_gram9_right.bind (run row27074Orientation.signs 20 0x209792a6a296907597a4a2539052705295425042a971905153415041423154703270974073407140)) = box27074_13_gram11_run0 := by decide +kernel

private theorem box27074_13_gram11_run : box27074_13_gram9_right.bind (run row27074Orientation.signs 20 0x209792a6a296907597a4a2539052705295425042a971905153415041423154703270974073407140) = box27074_13_gram11_run0 :=
  box27074_13_gram11_run0_eq

def box27074_13_gram11 : Tree 12 := .close 20 0x209792a6a296907597a4a2539052705295425042a971905153415041423154703270974073407140
private theorem box27074_13_gram11_checked : box27074_13_gram11.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box27074_13_gram11_run (by decide +kernel)

def box27074_13_gram9 : Tree 12 := .split 8 0x429792a697a4a981a03142a7a1747140 0 7 (156870775212408) box27074_13_gram10 box27074_13_gram11
private theorem box27074_13_gram9_checked : box27074_13_gram9.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box27074_13_gram9_run box27074_13_gram9_left_eq box27074_13_gram9_right_eq box27074_13_gram10_checked box27074_13_gram11_checked

def box27074_13_gram7 : Tree 12 := .split 1 0x9740 4 7 (-163640562402262) box27074_13_gram8 box27074_13_gram9
private theorem box27074_13_gram7_checked : box27074_13_gram7.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27074_13_gram7_run box27074_13_gram7_left_eq box27074_13_gram7_right_eq box27074_13_gram8_checked box27074_13_gram9_checked

def box27074_13_gram1 : Tree 12 := .split 0 0x0 0 7 (113807947509048) box27074_13_gram2 box27074_13_gram7
private theorem box27074_13_gram1_checked : box27074_13_gram1.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27074_13_gram1_run box27074_13_gram1_left_eq box27074_13_gram1_right_eq box27074_13_gram2_checked box27074_13_gram7_checked

private theorem box27074_13_gram12_run : box27074_13_gram0_right.bind (run row27074Orientation.signs 0 0x0) = box27074_13_gram0_right :=
  run_from_zero row27074Orientation.signs 0 box27074_13_gram0_right

private def box27074_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram0_right 0 0 0 7 (108472532860172) false).map Grid.toRows)
private def box27074_13_gram12_left : Option (Grid 12) := box27074_13_gram12_leftRows.map Grid.ofRows
private theorem box27074_13_gram12_left_eq : splitChild? row27074Orientation.signs box27074_13_gram0_right 0 0 0 7 (108472532860172) false = box27074_13_gram12_left := by decide +kernel

private def box27074_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram0_right 0 0 0 7 (108472532860172) true).map Grid.toRows)
private def box27074_13_gram12_right : Option (Grid 12) := box27074_13_gram12_rightRows.map Grid.ofRows
private theorem box27074_13_gram12_right_eq : splitChild? row27074Orientation.signs box27074_13_gram0_right 0 0 0 7 (108472532860172) true = box27074_13_gram12_right := by decide +kernel

private theorem box27074_13_gram13_run : box27074_13_gram12_left.bind (run row27074Orientation.signs 0 0x0) = box27074_13_gram12_left :=
  run_from_zero row27074Orientation.signs 0 box27074_13_gram12_left

private def box27074_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram12_left 0 0 4 7 (-73001715535640) false).map Grid.toRows)
private def box27074_13_gram13_left : Option (Grid 12) := box27074_13_gram13_leftRows.map Grid.ofRows
private theorem box27074_13_gram13_left_eq : splitChild? row27074Orientation.signs box27074_13_gram12_left 0 0 4 7 (-73001715535640) false = box27074_13_gram13_left := by decide +kernel

private def box27074_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram12_left 0 0 4 7 (-73001715535640) true).map Grid.toRows)
private def box27074_13_gram13_right : Option (Grid 12) := box27074_13_gram13_rightRows.map Grid.ofRows
private theorem box27074_13_gram13_right_eq : splitChild? row27074Orientation.signs box27074_13_gram12_left 0 0 4 7 (-73001715535640) true = box27074_13_gram13_right := by decide +kernel

private def box27074_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram13_left.bind (run row27074Orientation.signs 1 0x42a7))).map Grid.toRows)
private def box27074_13_gram14_run0 : Option (Grid 12) := box27074_13_gram14_run0Rows.map Grid.ofRows
private theorem box27074_13_gram14_run0_eq : (box27074_13_gram13_left.bind (run row27074Orientation.signs 1 0x42a7)) = box27074_13_gram14_run0 := by decide +kernel

private theorem box27074_13_gram14_run : box27074_13_gram13_left.bind (run row27074Orientation.signs 1 0x42a7) = box27074_13_gram14_run0 :=
  box27074_13_gram14_run0_eq

private def box27074_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram14_run0 0 0 0 7 (68077412481250) false).map Grid.toRows)
private def box27074_13_gram14_left : Option (Grid 12) := box27074_13_gram14_leftRows.map Grid.ofRows
private theorem box27074_13_gram14_left_eq : splitChild? row27074Orientation.signs box27074_13_gram14_run0 0 0 0 7 (68077412481250) false = box27074_13_gram14_left := by decide +kernel

private def box27074_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram14_run0 0 0 0 7 (68077412481250) true).map Grid.toRows)
private def box27074_13_gram14_right : Option (Grid 12) := box27074_13_gram14_rightRows.map Grid.ofRows
private theorem box27074_13_gram14_right_eq : splitChild? row27074Orientation.signs box27074_13_gram14_run0 0 0 0 7 (68077412481250) true = box27074_13_gram14_right := by decide +kernel

private def box27074_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram14_left.bind (run row27074Orientation.signs 7 0x3240423032104231213042703270))).map Grid.toRows)
private def box27074_13_gram15_run0 : Option (Grid 12) := box27074_13_gram15_run0Rows.map Grid.ofRows
private theorem box27074_13_gram15_run0_eq : (box27074_13_gram14_left.bind (run row27074Orientation.signs 7 0x3240423032104231213042703270)) = box27074_13_gram15_run0 := by decide +kernel

private theorem box27074_13_gram15_run : box27074_13_gram14_left.bind (run row27074Orientation.signs 7 0x3240423032104231213042703270) = box27074_13_gram15_run0 :=
  box27074_13_gram15_run0_eq

def box27074_13_gram15 : Tree 12 := .close 7 0x3240423032104231213042703270
private theorem box27074_13_gram15_checked : box27074_13_gram15.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box27074_13_gram15_run (by decide +kernel)

private def box27074_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram14_right.bind (run row27074Orientation.signs 9 0x42312180827042703270734070a480a3a072))).map Grid.toRows)
private def box27074_13_gram16_run0 : Option (Grid 12) := box27074_13_gram16_run0Rows.map Grid.ofRows
private theorem box27074_13_gram16_run0_eq : (box27074_13_gram14_right.bind (run row27074Orientation.signs 9 0x42312180827042703270734070a480a3a072)) = box27074_13_gram16_run0 := by decide +kernel

private theorem box27074_13_gram16_run : box27074_13_gram14_right.bind (run row27074Orientation.signs 9 0x42312180827042703270734070a480a3a072) = box27074_13_gram16_run0 :=
  box27074_13_gram16_run0_eq

def box27074_13_gram16 : Tree 12 := .close 9 0x42312180827042703270734070a480a3a072
private theorem box27074_13_gram16_checked : box27074_13_gram16.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box27074_13_gram16_run (by decide +kernel)

def box27074_13_gram14 : Tree 12 := .split 1 0x42a7 0 7 (68077412481250) box27074_13_gram15 box27074_13_gram16
private theorem box27074_13_gram14_checked : box27074_13_gram14.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram13_left = true :=
  Tree.checkToFrom_split_eq box27074_13_gram14_run box27074_13_gram14_left_eq box27074_13_gram14_right_eq box27074_13_gram15_checked box27074_13_gram16_checked

private theorem box27074_13_gram17_run : box27074_13_gram13_right.bind (run row27074Orientation.signs 0 0x0) = box27074_13_gram13_right :=
  run_from_zero row27074Orientation.signs 0 box27074_13_gram13_right

private def box27074_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram13_right 0 0 0 7 (68077412481250) false).map Grid.toRows)
private def box27074_13_gram17_left : Option (Grid 12) := box27074_13_gram17_leftRows.map Grid.ofRows
private theorem box27074_13_gram17_left_eq : splitChild? row27074Orientation.signs box27074_13_gram13_right 0 0 0 7 (68077412481250) false = box27074_13_gram17_left := by decide +kernel

private def box27074_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram13_right 0 0 0 7 (68077412481250) true).map Grid.toRows)
private def box27074_13_gram17_right : Option (Grid 12) := box27074_13_gram17_rightRows.map Grid.ofRows
private theorem box27074_13_gram17_right_eq : splitChild? row27074Orientation.signs box27074_13_gram13_right 0 0 0 7 (68077412481250) true = box27074_13_gram17_right := by decide +kernel

private def box27074_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram17_left.bind (run row27074Orientation.signs 27 0x407570a45473a0735073a043a372a07270325471a2417421542153215021423071302130732032102130a17442314270327073407140))).map Grid.toRows)
private def box27074_13_gram18_run0 : Option (Grid 12) := box27074_13_gram18_run0Rows.map Grid.ofRows
private theorem box27074_13_gram18_run0_eq : (box27074_13_gram17_left.bind (run row27074Orientation.signs 27 0x407570a45473a0735073a043a372a07270325471a2417421542153215021423071302130732032102130a17442314270327073407140)) = box27074_13_gram18_run0 := by decide +kernel

private theorem box27074_13_gram18_run : box27074_13_gram17_left.bind (run row27074Orientation.signs 27 0x407570a45473a0735073a043a372a07270325471a2417421542153215021423071302130732032102130a17442314270327073407140) = box27074_13_gram18_run0 :=
  box27074_13_gram18_run0_eq

def box27074_13_gram18 : Tree 12 := .close 27 0x407570a45473a0735073a043a372a07270325471a2417421542153215021423071302130732032102130a17442314270327073407140
private theorem box27074_13_gram18_checked : box27074_13_gram18.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram17_left = true :=
  Tree.checkToFrom_close_eq box27074_13_gram18_run (by decide +kernel)

private def box27074_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram17_right.bind (run row27074Orientation.signs 8 0x4231321080a3a0724230213032707340))).map Grid.toRows)
private def box27074_13_gram19_run0 : Option (Grid 12) := box27074_13_gram19_run0Rows.map Grid.ofRows
private theorem box27074_13_gram19_run0_eq : (box27074_13_gram17_right.bind (run row27074Orientation.signs 8 0x4231321080a3a0724230213032707340)) = box27074_13_gram19_run0 := by decide +kernel

private theorem box27074_13_gram19_run : box27074_13_gram17_right.bind (run row27074Orientation.signs 8 0x4231321080a3a0724230213032707340) = box27074_13_gram19_run0 :=
  box27074_13_gram19_run0_eq

private def box27074_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram19_run0 0 0 4 7 (-50342003818984) false).map Grid.toRows)
private def box27074_13_gram19_left : Option (Grid 12) := box27074_13_gram19_leftRows.map Grid.ofRows
private theorem box27074_13_gram19_left_eq : splitChild? row27074Orientation.signs box27074_13_gram19_run0 0 0 4 7 (-50342003818984) false = box27074_13_gram19_left := by decide +kernel

private def box27074_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram19_run0 0 0 4 7 (-50342003818984) true).map Grid.toRows)
private def box27074_13_gram19_right : Option (Grid 12) := box27074_13_gram19_rightRows.map Grid.ofRows
private theorem box27074_13_gram19_right_eq : splitChild? row27074Orientation.signs box27074_13_gram19_run0 0 0 4 7 (-50342003818984) true = box27074_13_gram19_right := by decide +kernel

private def box27074_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram19_left.bind (run row27074Orientation.signs 2 0x742042a7))).map Grid.toRows)
private def box27074_13_gram20_run0 : Option (Grid 12) := box27074_13_gram20_run0Rows.map Grid.ofRows
private theorem box27074_13_gram20_run0_eq : (box27074_13_gram19_left.bind (run row27074Orientation.signs 2 0x742042a7)) = box27074_13_gram20_run0 := by decide +kernel

private theorem box27074_13_gram20_run : box27074_13_gram19_left.bind (run row27074Orientation.signs 2 0x742042a7) = box27074_13_gram20_run0 :=
  box27074_13_gram20_run0_eq

def box27074_13_gram20 : Tree 12 := .close 2 0x742042a7
private theorem box27074_13_gram20_checked : box27074_13_gram20.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box27074_13_gram20_run (by decide +kernel)

private def box27074_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram19_right.bind (run row27074Orientation.signs 18 0x321080438470213032108043a0418470213042a7a174a573a25380438470327073407140))).map Grid.toRows)
private def box27074_13_gram21_run0 : Option (Grid 12) := box27074_13_gram21_run0Rows.map Grid.ofRows
private theorem box27074_13_gram21_run0_eq : (box27074_13_gram19_right.bind (run row27074Orientation.signs 18 0x321080438470213032108043a0418470213042a7a174a573a25380438470327073407140)) = box27074_13_gram21_run0 := by decide +kernel

private theorem box27074_13_gram21_run : box27074_13_gram19_right.bind (run row27074Orientation.signs 18 0x321080438470213032108043a0418470213042a7a174a573a25380438470327073407140) = box27074_13_gram21_run0 :=
  box27074_13_gram21_run0_eq

private def box27074_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram21_run0 0 0 0 7 (88274972670711) false).map Grid.toRows)
private def box27074_13_gram21_left : Option (Grid 12) := box27074_13_gram21_leftRows.map Grid.ofRows
private theorem box27074_13_gram21_left_eq : splitChild? row27074Orientation.signs box27074_13_gram21_run0 0 0 0 7 (88274972670711) false = box27074_13_gram21_left := by decide +kernel

private def box27074_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram21_run0 0 0 0 7 (88274972670711) true).map Grid.toRows)
private def box27074_13_gram21_right : Option (Grid 12) := box27074_13_gram21_rightRows.map Grid.ofRows
private theorem box27074_13_gram21_right_eq : splitChild? row27074Orientation.signs box27074_13_gram21_run0 0 0 0 7 (88274972670711) true = box27074_13_gram21_right := by decide +kernel

private def box27074_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram21_left.bind (run row27074Orientation.signs 12 0x3240321042a7742142307130213073203210213032707340))).map Grid.toRows)
private def box27074_13_gram22_run0 : Option (Grid 12) := box27074_13_gram22_run0Rows.map Grid.ofRows
private theorem box27074_13_gram22_run0_eq : (box27074_13_gram21_left.bind (run row27074Orientation.signs 12 0x3240321042a7742142307130213073203210213032707340)) = box27074_13_gram22_run0 := by decide +kernel

private theorem box27074_13_gram22_run : box27074_13_gram21_left.bind (run row27074Orientation.signs 12 0x3240321042a7742142307130213073203210213032707340) = box27074_13_gram22_run0 :=
  box27074_13_gram22_run0_eq

def box27074_13_gram22 : Tree 12 := .close 12 0x3240321042a7742142307130213073203210213032707340
private theorem box27074_13_gram22_checked : box27074_13_gram22.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box27074_13_gram22_run (by decide +kernel)

private def box27074_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram21_right.bind (run row27074Orientation.signs 32 0xa642423164a0a24021404230321064a9a296429664926092a072a96290429281423198218270a94032402130321042a792a6a2969174907481438043a962974297819281982184708270a9402130321092a69174907481438043a9629742978192814231982197218470a27082702130321097b892a6814380439281a04198218470a2708270a140213092a6a174b753a2538043a07282718470327073407140))).map Grid.toRows)
private def box27074_13_gram23_run0 : Option (Grid 12) := box27074_13_gram23_run0Rows.map Grid.ofRows
private theorem box27074_13_gram23_run0_eq : (box27074_13_gram21_right.bind (run row27074Orientation.signs 32 0xa642423164a0a24021404230321064a9a296429664926092a072a96290429281423198218270a94032402130321042a792a6a2969174907481438043a962974297819281982184708270a9402130321092a69174907481438043a9629742978192814231982197218470a27082702130321097b892a6814380439281a04198218470a2708270a140213092a6a174b753a2538043a07282718470327073407140)) = box27074_13_gram23_run0 := by decide +kernel

private def box27074_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram23_run0.bind (run row27074Orientation.signs 32 0xa642423164a0a24021404230321064a9a296429664926092a072a96290429281423198218270a94032402130321042a792a6a2969174907481438043a962974297819281982184708270a9402130321092a69174907481438043a96297429781))).map Grid.toRows)
private def box27074_13_gram23_run32 : Option (Grid 12) := box27074_13_gram23_run32Rows.map Grid.ofRows
private theorem box27074_13_gram23_run32_eq : (box27074_13_gram23_run0.bind (run row27074Orientation.signs 32 0xa642423164a0a24021404230321064a9a296429664926092a072a96290429281423198218270a94032402130321042a792a6a2969174907481438043a962974297819281982184708270a9402130321092a69174907481438043a96297429781)) = box27074_13_gram23_run32 := by decide +kernel

private def box27074_13_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram23_run32.bind (run row27074Orientation.signs 16 0xa642423164a0a24021404230321064a9a296429664926092a072a96290429281))).map Grid.toRows)
private def box27074_13_gram23_run64 : Option (Grid 12) := box27074_13_gram23_run64Rows.map Grid.ofRows
private theorem box27074_13_gram23_run64_eq : (box27074_13_gram23_run32.bind (run row27074Orientation.signs 16 0xa642423164a0a24021404230321064a9a296429664926092a072a96290429281)) = box27074_13_gram23_run64 := by decide +kernel

private theorem box27074_13_gram23_run : box27074_13_gram21_right.bind (run row27074Orientation.signs 80 0xa642423164a0a24021404230321064a9a296429664926092a072a96290429281423198218270a94032402130321042a792a6a2969174907481438043a962974297819281982184708270a9402130321092a69174907481438043a9629742978192814231982197218470a27082702130321097b892a6814380439281a04198218470a2708270a140213092a6a174b753a2538043a07282718470327073407140) = box27074_13_gram23_run64 :=
  run_from_eq row27074Orientation.signs 32 48 0xa642423164a0a24021404230321064a9a296429664926092a072a96290429281423198218270a94032402130321042a792a6a2969174907481438043a962974297819281982184708270a9402130321092a69174907481438043a9629742978192814231982197218470a27082702130321097b892a6814380439281a04198218470a2708270a140213092a6a174b753a2538043a07282718470327073407140 box27074_13_gram23_run0_eq (run_from_eq row27074Orientation.signs 32 16 0xa642423164a0a24021404230321064a9a296429664926092a072a96290429281423198218270a94032402130321042a792a6a2969174907481438043a962974297819281982184708270a9402130321092a69174907481438043a96297429781 box27074_13_gram23_run32_eq (box27074_13_gram23_run64_eq))

def box27074_13_gram23 : Tree 12 := .close 80 0xa642423164a0a24021404230321064a9a296429664926092a072a96290429281423198218270a94032402130321042a792a6a2969174907481438043a962974297819281982184708270a9402130321092a69174907481438043a9629742978192814231982197218470a27082702130321097b892a6814380439281a04198218470a2708270a140213092a6a174b753a2538043a07282718470327073407140
private theorem box27074_13_gram23_checked : box27074_13_gram23.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box27074_13_gram23_run (by decide +kernel)

def box27074_13_gram21 : Tree 12 := .split 18 0x321080438470213032108043a0418470213042a7a174a573a25380438470327073407140 0 7 (88274972670711) box27074_13_gram22 box27074_13_gram23
private theorem box27074_13_gram21_checked : box27074_13_gram21.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box27074_13_gram21_run box27074_13_gram21_left_eq box27074_13_gram21_right_eq box27074_13_gram22_checked box27074_13_gram23_checked

def box27074_13_gram19 : Tree 12 := .split 8 0x4231321080a3a0724230213032707340 4 7 (-50342003818984) box27074_13_gram20 box27074_13_gram21
private theorem box27074_13_gram19_checked : box27074_13_gram19.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box27074_13_gram19_run box27074_13_gram19_left_eq box27074_13_gram19_right_eq box27074_13_gram20_checked box27074_13_gram21_checked

def box27074_13_gram17 : Tree 12 := .split 0 0x0 0 7 (68077412481250) box27074_13_gram18 box27074_13_gram19
private theorem box27074_13_gram17_checked : box27074_13_gram17.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram13_right = true :=
  Tree.checkToFrom_split_eq box27074_13_gram17_run box27074_13_gram17_left_eq box27074_13_gram17_right_eq box27074_13_gram18_checked box27074_13_gram19_checked

def box27074_13_gram13 : Tree 12 := .split 0 0x0 4 7 (-73001715535640) box27074_13_gram14 box27074_13_gram17
private theorem box27074_13_gram13_checked : box27074_13_gram13.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram12_left = true :=
  Tree.checkToFrom_split_eq box27074_13_gram13_run box27074_13_gram13_left_eq box27074_13_gram13_right_eq box27074_13_gram14_checked box27074_13_gram17_checked

private theorem box27074_13_gram24_run : box27074_13_gram12_right.bind (run row27074Orientation.signs 0 0x0) = box27074_13_gram12_right :=
  run_from_zero row27074Orientation.signs 0 box27074_13_gram12_right

private def box27074_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram12_right 0 0 4 7 (-73001715535640) false).map Grid.toRows)
private def box27074_13_gram24_left : Option (Grid 12) := box27074_13_gram24_leftRows.map Grid.ofRows
private theorem box27074_13_gram24_left_eq : splitChild? row27074Orientation.signs box27074_13_gram12_right 0 0 4 7 (-73001715535640) false = box27074_13_gram24_left := by decide +kernel

private def box27074_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram12_right 0 0 4 7 (-73001715535640) true).map Grid.toRows)
private def box27074_13_gram24_right : Option (Grid 12) := box27074_13_gram24_rightRows.map Grid.ofRows
private theorem box27074_13_gram24_right_eq : splitChild? row27074Orientation.signs box27074_13_gram12_right 0 0 4 7 (-73001715535640) true = box27074_13_gram24_right := by decide +kernel

private def box27074_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram24_left.bind (run row27074Orientation.signs 12 0xa031a130a031a130a1747341a0317140a174a07270417140))).map Grid.toRows)
private def box27074_13_gram25_run0 : Option (Grid 12) := box27074_13_gram25_run0Rows.map Grid.ofRows
private theorem box27074_13_gram25_run0_eq : (box27074_13_gram24_left.bind (run row27074Orientation.signs 12 0xa031a130a031a130a1747341a0317140a174a07270417140)) = box27074_13_gram25_run0 := by decide +kernel

private theorem box27074_13_gram25_run : box27074_13_gram24_left.bind (run row27074Orientation.signs 12 0xa031a130a031a130a1747341a0317140a174a07270417140) = box27074_13_gram25_run0 :=
  box27074_13_gram25_run0_eq

private def box27074_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram25_run0 0 0 0 7 (146702665551991) false).map Grid.toRows)
private def box27074_13_gram25_left : Option (Grid 12) := box27074_13_gram25_leftRows.map Grid.ofRows
private theorem box27074_13_gram25_left_eq : splitChild? row27074Orientation.signs box27074_13_gram25_run0 0 0 0 7 (146702665551991) false = box27074_13_gram25_left := by decide +kernel

private def box27074_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram25_run0 0 0 0 7 (146702665551991) true).map Grid.toRows)
private def box27074_13_gram25_right : Option (Grid 12) := box27074_13_gram25_rightRows.map Grid.ofRows
private theorem box27074_13_gram25_right_eq : splitChild? row27074Orientation.signs box27074_13_gram25_run0 0 0 0 7 (146702665551991) true = box27074_13_gram25_right := by decide +kernel

private def box27074_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram25_left.bind (run row27074Orientation.signs 3 0x40a770a4a072))).map Grid.toRows)
private def box27074_13_gram26_run0 : Option (Grid 12) := box27074_13_gram26_run0Rows.map Grid.ofRows
private theorem box27074_13_gram26_run0_eq : (box27074_13_gram25_left.bind (run row27074Orientation.signs 3 0x40a770a4a072)) = box27074_13_gram26_run0 := by decide +kernel

private theorem box27074_13_gram26_run : box27074_13_gram25_left.bind (run row27074Orientation.signs 3 0x40a770a4a072) = box27074_13_gram26_run0 :=
  box27074_13_gram26_run0_eq

def box27074_13_gram26 : Tree 12 := .close 3 0x40a770a4a072
private theorem box27074_13_gram26_checked : box27074_13_gram26.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box27074_13_gram26_run (by decide +kernel)

private def box27074_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram25_right.bind (run row27074Orientation.signs 14 0x403232414231214042302130321042a721a7a174a253a57032707140))).map Grid.toRows)
private def box27074_13_gram27_run0 : Option (Grid 12) := box27074_13_gram27_run0Rows.map Grid.ofRows
private theorem box27074_13_gram27_run0_eq : (box27074_13_gram25_right.bind (run row27074Orientation.signs 14 0x403232414231214042302130321042a721a7a174a253a57032707140)) = box27074_13_gram27_run0 := by decide +kernel

private theorem box27074_13_gram27_run : box27074_13_gram25_right.bind (run row27074Orientation.signs 14 0x403232414231214042302130321042a721a7a174a253a57032707140) = box27074_13_gram27_run0 :=
  box27074_13_gram27_run0_eq

def box27074_13_gram27 : Tree 12 := .close 14 0x403232414231214042302130321042a721a7a174a253a57032707140
private theorem box27074_13_gram27_checked : box27074_13_gram27.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram25_right = true :=
  Tree.checkToFrom_close_eq box27074_13_gram27_run (by decide +kernel)

def box27074_13_gram25 : Tree 12 := .split 12 0xa031a130a031a130a1747341a0317140a174a07270417140 0 7 (146702665551991) box27074_13_gram26 box27074_13_gram27
private theorem box27074_13_gram25_checked : box27074_13_gram25.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box27074_13_gram25_run box27074_13_gram25_left_eq box27074_13_gram25_right_eq box27074_13_gram26_checked box27074_13_gram27_checked

private def box27074_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram24_right.bind (run row27074Orientation.signs 5 0xa573734080a3a0727041))).map Grid.toRows)
private def box27074_13_gram28_run0 : Option (Grid 12) := box27074_13_gram28_run0Rows.map Grid.ofRows
private theorem box27074_13_gram28_run0_eq : (box27074_13_gram24_right.bind (run row27074Orientation.signs 5 0xa573734080a3a0727041)) = box27074_13_gram28_run0 := by decide +kernel

private theorem box27074_13_gram28_run : box27074_13_gram24_right.bind (run row27074Orientation.signs 5 0xa573734080a3a0727041) = box27074_13_gram28_run0 :=
  box27074_13_gram28_run0_eq

private def box27074_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram28_run0 0 0 0 7 (134257400544973) false).map Grid.toRows)
private def box27074_13_gram28_left : Option (Grid 12) := box27074_13_gram28_leftRows.map Grid.ofRows
private theorem box27074_13_gram28_left_eq : splitChild? row27074Orientation.signs box27074_13_gram28_run0 0 0 0 7 (134257400544973) false = box27074_13_gram28_left := by decide +kernel

private def box27074_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram28_run0 0 0 0 7 (134257400544973) true).map Grid.toRows)
private def box27074_13_gram28_right : Option (Grid 12) := box27074_13_gram28_rightRows.map Grid.ofRows
private theorem box27074_13_gram28_right_eq : splitChild? row27074Orientation.signs box27074_13_gram28_run0 0 0 0 7 (134257400544973) true = box27074_13_gram28_right := by decide +kernel

private def box27074_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram28_left.bind (run row27074Orientation.signs 13 0xa140a072a041a130a1744283a253a07284708270327073407140))).map Grid.toRows)
private def box27074_13_gram29_run0 : Option (Grid 12) := box27074_13_gram29_run0Rows.map Grid.ofRows
private theorem box27074_13_gram29_run0_eq : (box27074_13_gram28_left.bind (run row27074Orientation.signs 13 0xa140a072a041a130a1744283a253a07284708270327073407140)) = box27074_13_gram29_run0 := by decide +kernel

private theorem box27074_13_gram29_run : box27074_13_gram28_left.bind (run row27074Orientation.signs 13 0xa140a072a041a130a1744283a253a07284708270327073407140) = box27074_13_gram29_run0 :=
  box27074_13_gram29_run0_eq

private def box27074_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram29_run0 0 0 4 7 (-50342003818984) false).map Grid.toRows)
private def box27074_13_gram29_left : Option (Grid 12) := box27074_13_gram29_leftRows.map Grid.ofRows
private theorem box27074_13_gram29_left_eq : splitChild? row27074Orientation.signs box27074_13_gram29_run0 0 0 4 7 (-50342003818984) false = box27074_13_gram29_left := by decide +kernel

private def box27074_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_13_gram29_run0 0 0 4 7 (-50342003818984) true).map Grid.toRows)
private def box27074_13_gram29_right : Option (Grid 12) := box27074_13_gram29_rightRows.map Grid.ofRows
private theorem box27074_13_gram29_right_eq : splitChild? row27074Orientation.signs box27074_13_gram29_run0 0 0 4 7 (-50342003818984) true = box27074_13_gram29_right := by decide +kernel

private def box27074_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram29_left.bind (run row27074Orientation.signs 1 0xa174))).map Grid.toRows)
private def box27074_13_gram30_run0 : Option (Grid 12) := box27074_13_gram30_run0Rows.map Grid.ofRows
private theorem box27074_13_gram30_run0_eq : (box27074_13_gram29_left.bind (run row27074Orientation.signs 1 0xa174)) = box27074_13_gram30_run0 := by decide +kernel

private theorem box27074_13_gram30_run : box27074_13_gram29_left.bind (run row27074Orientation.signs 1 0xa174) = box27074_13_gram30_run0 :=
  box27074_13_gram30_run0_eq

def box27074_13_gram30 : Tree 12 := .close 1 0xa174
private theorem box27074_13_gram30_checked : box27074_13_gram30.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box27074_13_gram30_run (by decide +kernel)

private def box27074_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram29_right.bind (run row27074Orientation.signs 32 0x708380727042829198218270427073402140742092a64296927480728291978198218270a94064a992a69174907481438072829197818471982184708270a94092a69174907481438043a9629742978184719821a9402130321092a69274917490748143a9629781987184718470a94092a692749174907481438043978198718471a94097b881439742908198219721847082702130321092a680438471a270a94021308143a0418470321042a7a1742174b7538043847197514270327073407140))).map Grid.toRows)
private def box27074_13_gram31_run0 : Option (Grid 12) := box27074_13_gram31_run0Rows.map Grid.ofRows
private theorem box27074_13_gram31_run0_eq : (box27074_13_gram29_right.bind (run row27074Orientation.signs 32 0x708380727042829198218270427073402140742092a64296927480728291978198218270a94064a992a69174907481438072829197818471982184708270a94092a69174907481438043a9629742978184719821a9402130321092a69274917490748143a9629781987184718470a94092a692749174907481438043978198718471a94097b881439742908198219721847082702130321092a680438471a270a94021308143a0418470321042a7a1742174b7538043847197514270327073407140)) = box27074_13_gram31_run0 := by decide +kernel

private def box27074_13_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram31_run0.bind (run row27074Orientation.signs 32 0x708380727042829198218270427073402140742092a64296927480728291978198218270a94064a992a69174907481438072829197818471982184708270a94092a69174907481438043a9629742978184719821a9402130321092a69274917490748143a9629781987184718470a94092a692749174907481438043978198718471))).map Grid.toRows)
private def box27074_13_gram31_run32 : Option (Grid 12) := box27074_13_gram31_run32Rows.map Grid.ofRows
private theorem box27074_13_gram31_run32_eq : (box27074_13_gram31_run0.bind (run row27074Orientation.signs 32 0x708380727042829198218270427073402140742092a64296927480728291978198218270a94064a992a69174907481438072829197818471982184708270a94092a69174907481438043a9629742978184719821a9402130321092a69274917490748143a9629781987184718470a94092a692749174907481438043978198718471)) = box27074_13_gram31_run32 := by decide +kernel

private def box27074_13_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram31_run32.bind (run row27074Orientation.signs 32 0x708380727042829198218270427073402140742092a64296927480728291978198218270a94064a992a69174907481438072829197818471982184708270a94092a6))).map Grid.toRows)
private def box27074_13_gram31_run64 : Option (Grid 12) := box27074_13_gram31_run64Rows.map Grid.ofRows
private theorem box27074_13_gram31_run64_eq : (box27074_13_gram31_run32.bind (run row27074Orientation.signs 32 0x708380727042829198218270427073402140742092a64296927480728291978198218270a94064a992a69174907481438072829197818471982184708270a94092a6)) = box27074_13_gram31_run64 := by decide +kernel

private def box27074_13_gram31_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram31_run64.bind (run row27074Orientation.signs 1 0x7083))).map Grid.toRows)
private def box27074_13_gram31_run96 : Option (Grid 12) := box27074_13_gram31_run96Rows.map Grid.ofRows
private theorem box27074_13_gram31_run96_eq : (box27074_13_gram31_run64.bind (run row27074Orientation.signs 1 0x7083)) = box27074_13_gram31_run96 := by decide +kernel

private theorem box27074_13_gram31_run : box27074_13_gram29_right.bind (run row27074Orientation.signs 97 0x708380727042829198218270427073402140742092a64296927480728291978198218270a94064a992a69174907481438072829197818471982184708270a94092a69174907481438043a9629742978184719821a9402130321092a69274917490748143a9629781987184718470a94092a692749174907481438043978198718471a94097b881439742908198219721847082702130321092a680438471a270a94021308143a0418470321042a7a1742174b7538043847197514270327073407140) = box27074_13_gram31_run96 :=
  run_from_eq row27074Orientation.signs 32 65 0x708380727042829198218270427073402140742092a64296927480728291978198218270a94064a992a69174907481438072829197818471982184708270a94092a69174907481438043a9629742978184719821a9402130321092a69274917490748143a9629781987184718470a94092a692749174907481438043978198718471a94097b881439742908198219721847082702130321092a680438471a270a94021308143a0418470321042a7a1742174b7538043847197514270327073407140 box27074_13_gram31_run0_eq (run_from_eq row27074Orientation.signs 32 33 0x708380727042829198218270427073402140742092a64296927480728291978198218270a94064a992a69174907481438072829197818471982184708270a94092a69174907481438043a9629742978184719821a9402130321092a69274917490748143a9629781987184718470a94092a692749174907481438043978198718471 box27074_13_gram31_run32_eq (run_from_eq row27074Orientation.signs 32 1 0x708380727042829198218270427073402140742092a64296927480728291978198218270a94064a992a69174907481438072829197818471982184708270a94092a6 box27074_13_gram31_run64_eq (box27074_13_gram31_run96_eq)))

def box27074_13_gram31 : Tree 12 := .close 97 0x708380727042829198218270427073402140742092a64296927480728291978198218270a94064a992a69174907481438072829197818471982184708270a94092a69174907481438043a9629742978184719821a9402130321092a69274917490748143a9629781987184718470a94092a692749174907481438043978198718471a94097b881439742908198219721847082702130321092a680438471a270a94021308143a0418470321042a7a1742174b7538043847197514270327073407140
private theorem box27074_13_gram31_checked : box27074_13_gram31.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box27074_13_gram31_run (by decide +kernel)

def box27074_13_gram29 : Tree 12 := .split 13 0xa140a072a041a130a1744283a253a07284708270327073407140 4 7 (-50342003818984) box27074_13_gram30 box27074_13_gram31
private theorem box27074_13_gram29_checked : box27074_13_gram29.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box27074_13_gram29_run box27074_13_gram29_left_eq box27074_13_gram29_right_eq box27074_13_gram30_checked box27074_13_gram31_checked

private def box27074_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_13_gram28_right.bind (run row27074Orientation.signs 16 0x1075504154a050a3a07254a1a571a140a130a174a253a053a072507132707140))).map Grid.toRows)
private def box27074_13_gram32_run0 : Option (Grid 12) := box27074_13_gram32_run0Rows.map Grid.ofRows
private theorem box27074_13_gram32_run0_eq : (box27074_13_gram28_right.bind (run row27074Orientation.signs 16 0x1075504154a050a3a07254a1a571a140a130a174a253a053a072507132707140)) = box27074_13_gram32_run0 := by decide +kernel

private theorem box27074_13_gram32_run : box27074_13_gram28_right.bind (run row27074Orientation.signs 16 0x1075504154a050a3a07254a1a571a140a130a174a253a053a072507132707140) = box27074_13_gram32_run0 :=
  box27074_13_gram32_run0_eq

def box27074_13_gram32 : Tree 12 := .close 16 0x1075504154a050a3a07254a1a571a140a130a174a253a053a072507132707140
private theorem box27074_13_gram32_checked : box27074_13_gram32.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram28_right = true :=
  Tree.checkToFrom_close_eq box27074_13_gram32_run (by decide +kernel)

def box27074_13_gram28 : Tree 12 := .split 5 0xa573734080a3a0727041 0 7 (134257400544973) box27074_13_gram29 box27074_13_gram32
private theorem box27074_13_gram28_checked : box27074_13_gram28.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram24_right = true :=
  Tree.checkToFrom_split_eq box27074_13_gram28_run box27074_13_gram28_left_eq box27074_13_gram28_right_eq box27074_13_gram29_checked box27074_13_gram32_checked

def box27074_13_gram24 : Tree 12 := .split 0 0x0 4 7 (-73001715535640) box27074_13_gram25 box27074_13_gram28
private theorem box27074_13_gram24_checked : box27074_13_gram24.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box27074_13_gram24_run box27074_13_gram24_left_eq box27074_13_gram24_right_eq box27074_13_gram25_checked box27074_13_gram28_checked

def box27074_13_gram12 : Tree 12 := .split 0 0x0 0 7 (108472532860172) box27074_13_gram13 box27074_13_gram24
private theorem box27074_13_gram12_checked : box27074_13_gram12.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27074_13_gram12_run box27074_13_gram12_left_eq box27074_13_gram12_right_eq box27074_13_gram13_checked box27074_13_gram24_checked

def box27074_13_gram0 : Tree 12 := .split 10 0xa2533210215050212150a573a043705254919041 4 7 (-118321138968951) box27074_13_gram1 box27074_13_gram12
private theorem box27074_13_gram0_checked : box27074_13_gram0.checkToFrom row27074Orientation.signs (fun _ => false) box27074_13_start = true :=
  Tree.checkToFrom_split_eq box27074_13_gram0_run box27074_13_gram0_left_eq box27074_13_gram0_right_eq box27074_13_gram1_checked box27074_13_gram12_checked

def box27074_13 : CoherenceTree 12 := .box box27074_13_gram0

theorem box27074_13_checked : box27074_13.withAngles row27074Pattern row27074Orientation.signs row27074Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27074Pattern) (s := row27074Orientation.signs) (cuts := row27074Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27074_13_gram0)
    box27074_13_start_eq box27074_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
