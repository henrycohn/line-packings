module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27074Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27074 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27074_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27074Pattern row27074Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box27074_10_start : Option (Grid 12) := box27074_10_startRows.map Grid.ofRows
private theorem box27074_10_start_eq : (some (angleStart row27074Pattern row27074Cuts (207482242207841, 207851678114774))) = box27074_10_start := by decide +kernel

private def box27074_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_10_start.bind (run row27074Orientation.signs 10 0xa2533210215050212150a573a043705254919041))).map Grid.toRows)
private def box27074_10_gram0_run0 : Option (Grid 12) := box27074_10_gram0_run0Rows.map Grid.ofRows
private theorem box27074_10_gram0_run0_eq : (box27074_10_start.bind (run row27074Orientation.signs 10 0xa2533210215050212150a573a043705254919041)) = box27074_10_gram0_run0 := by decide +kernel

private theorem box27074_10_gram0_run : box27074_10_start.bind (run row27074Orientation.signs 10 0xa2533210215050212150a573a043705254919041) = box27074_10_gram0_run0 :=
  box27074_10_gram0_run0_eq

private def box27074_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram0_run0 0 0 4 7 (-116128698489512) false).map Grid.toRows)
private def box27074_10_gram0_left : Option (Grid 12) := box27074_10_gram0_leftRows.map Grid.ofRows
private theorem box27074_10_gram0_left_eq : splitChild? row27074Orientation.signs box27074_10_gram0_run0 0 0 4 7 (-116128698489512) false = box27074_10_gram0_left := by decide +kernel

private def box27074_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram0_run0 0 0 4 7 (-116128698489512) true).map Grid.toRows)
private def box27074_10_gram0_right : Option (Grid 12) := box27074_10_gram0_rightRows.map Grid.ofRows
private theorem box27074_10_gram0_right_eq : splitChild? row27074Orientation.signs box27074_10_gram0_run0 0 0 4 7 (-116128698489512) true = box27074_10_gram0_right := by decide +kernel

private theorem box27074_10_gram1_run : box27074_10_gram0_left.bind (run row27074Orientation.signs 0 0x0) = box27074_10_gram0_left :=
  run_from_zero row27074Orientation.signs 0 box27074_10_gram0_left

private def box27074_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram0_left 0 0 0 7 (113523452323222) false).map Grid.toRows)
private def box27074_10_gram1_left : Option (Grid 12) := box27074_10_gram1_leftRows.map Grid.ofRows
private theorem box27074_10_gram1_left_eq : splitChild? row27074Orientation.signs box27074_10_gram0_left 0 0 0 7 (113523452323222) false = box27074_10_gram1_left := by decide +kernel

private def box27074_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram0_left 0 0 0 7 (113523452323222) true).map Grid.toRows)
private def box27074_10_gram1_right : Option (Grid 12) := box27074_10_gram1_rightRows.map Grid.ofRows
private theorem box27074_10_gram1_right_eq : splitChild? row27074Orientation.signs box27074_10_gram0_left 0 0 0 7 (113523452323222) true = box27074_10_gram1_right := by decide +kernel

private theorem box27074_10_gram2_run : box27074_10_gram1_left.bind (run row27074Orientation.signs 0 0x0) = box27074_10_gram1_left :=
  run_from_zero row27074Orientation.signs 0 box27074_10_gram1_left

private def box27074_10_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram1_left 0 0 4 7 (-161990188302143) false).map Grid.toRows)
private def box27074_10_gram2_left : Option (Grid 12) := box27074_10_gram2_leftRows.map Grid.ofRows
private theorem box27074_10_gram2_left_eq : splitChild? row27074Orientation.signs box27074_10_gram1_left 0 0 4 7 (-161990188302143) false = box27074_10_gram2_left := by decide +kernel

private def box27074_10_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram1_left 0 0 4 7 (-161990188302143) true).map Grid.toRows)
private def box27074_10_gram2_right : Option (Grid 12) := box27074_10_gram2_rightRows.map Grid.ofRows
private theorem box27074_10_gram2_right_eq : splitChild? row27074Orientation.signs box27074_10_gram1_left 0 0 4 7 (-161990188302143) true = box27074_10_gram2_right := by decide +kernel

private def box27074_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_10_gram2_left.bind (run row27074Orientation.signs 4 0x732032a770437340))).map Grid.toRows)
private def box27074_10_gram3_run0 : Option (Grid 12) := box27074_10_gram3_run0Rows.map Grid.ofRows
private theorem box27074_10_gram3_run0_eq : (box27074_10_gram2_left.bind (run row27074Orientation.signs 4 0x732032a770437340)) = box27074_10_gram3_run0 := by decide +kernel

private theorem box27074_10_gram3_run : box27074_10_gram2_left.bind (run row27074Orientation.signs 4 0x732032a770437340) = box27074_10_gram3_run0 :=
  box27074_10_gram3_run0_eq

def box27074_10_gram3 : Tree 12 := .close 4 0x732032a770437340
private theorem box27074_10_gram3_checked : box27074_10_gram3.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram2_left = true :=
  Tree.checkToFrom_close_eq box27074_10_gram3_run (by decide +kernel)

private def box27074_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_10_gram2_right.bind (run row27074Orientation.signs 1 0xa074))).map Grid.toRows)
private def box27074_10_gram4_run0 : Option (Grid 12) := box27074_10_gram4_run0Rows.map Grid.ofRows
private theorem box27074_10_gram4_run0_eq : (box27074_10_gram2_right.bind (run row27074Orientation.signs 1 0xa074)) = box27074_10_gram4_run0 := by decide +kernel

private theorem box27074_10_gram4_run : box27074_10_gram2_right.bind (run row27074Orientation.signs 1 0xa074) = box27074_10_gram4_run0 :=
  box27074_10_gram4_run0_eq

private def box27074_10_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram4_run0 0 0 0 7 (68964585593736) false).map Grid.toRows)
private def box27074_10_gram4_left : Option (Grid 12) := box27074_10_gram4_leftRows.map Grid.ofRows
private theorem box27074_10_gram4_left_eq : splitChild? row27074Orientation.signs box27074_10_gram4_run0 0 0 0 7 (68964585593736) false = box27074_10_gram4_left := by decide +kernel

private def box27074_10_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram4_run0 0 0 0 7 (68964585593736) true).map Grid.toRows)
private def box27074_10_gram4_right : Option (Grid 12) := box27074_10_gram4_rightRows.map Grid.ofRows
private theorem box27074_10_gram4_right_eq : splitChild? row27074Orientation.signs box27074_10_gram4_run0 0 0 0 7 (68964585593736) true = box27074_10_gram4_right := by decide +kernel

private def box27074_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_10_gram4_left.bind (run row27074Orientation.signs 10 0x321032404230213042a732a74231427032707340))).map Grid.toRows)
private def box27074_10_gram5_run0 : Option (Grid 12) := box27074_10_gram5_run0Rows.map Grid.ofRows
private theorem box27074_10_gram5_run0_eq : (box27074_10_gram4_left.bind (run row27074Orientation.signs 10 0x321032404230213042a732a74231427032707340)) = box27074_10_gram5_run0 := by decide +kernel

private theorem box27074_10_gram5_run : box27074_10_gram4_left.bind (run row27074Orientation.signs 10 0x321032404230213042a732a74231427032707340) = box27074_10_gram5_run0 :=
  box27074_10_gram5_run0_eq

def box27074_10_gram5 : Tree 12 := .close 10 0x321032404230213042a732a74231427032707340
private theorem box27074_10_gram5_checked : box27074_10_gram5.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram4_left = true :=
  Tree.checkToFrom_close_eq box27074_10_gram5_run (by decide +kernel)

private def box27074_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_10_gram4_right.bind (run row27074Orientation.signs 4 0xa07470a3a0727340))).map Grid.toRows)
private def box27074_10_gram6_run0 : Option (Grid 12) := box27074_10_gram6_run0Rows.map Grid.ofRows
private theorem box27074_10_gram6_run0_eq : (box27074_10_gram4_right.bind (run row27074Orientation.signs 4 0xa07470a3a0727340)) = box27074_10_gram6_run0 := by decide +kernel

private theorem box27074_10_gram6_run : box27074_10_gram4_right.bind (run row27074Orientation.signs 4 0xa07470a3a0727340) = box27074_10_gram6_run0 :=
  box27074_10_gram6_run0_eq

def box27074_10_gram6 : Tree 12 := .close 4 0xa07470a3a0727340
private theorem box27074_10_gram6_checked : box27074_10_gram6.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram4_right = true :=
  Tree.checkToFrom_close_eq box27074_10_gram6_run (by decide +kernel)

def box27074_10_gram4 : Tree 12 := .split 1 0xa074 0 7 (68964585593736) box27074_10_gram5 box27074_10_gram6
private theorem box27074_10_gram4_checked : box27074_10_gram4.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram2_right = true :=
  Tree.checkToFrom_split_eq box27074_10_gram4_run box27074_10_gram4_left_eq box27074_10_gram4_right_eq box27074_10_gram5_checked box27074_10_gram6_checked

def box27074_10_gram2 : Tree 12 := .split 0 0x0 4 7 (-161990188302143) box27074_10_gram3 box27074_10_gram4
private theorem box27074_10_gram2_checked : box27074_10_gram2.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram1_left = true :=
  Tree.checkToFrom_split_eq box27074_10_gram2_run box27074_10_gram2_left_eq box27074_10_gram2_right_eq box27074_10_gram3_checked box27074_10_gram4_checked

private def box27074_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_10_gram1_right.bind (run row27074Orientation.signs 1 0x9740))).map Grid.toRows)
private def box27074_10_gram7_run0 : Option (Grid 12) := box27074_10_gram7_run0Rows.map Grid.ofRows
private theorem box27074_10_gram7_run0_eq : (box27074_10_gram1_right.bind (run row27074Orientation.signs 1 0x9740)) = box27074_10_gram7_run0 := by decide +kernel

private theorem box27074_10_gram7_run : box27074_10_gram1_right.bind (run row27074Orientation.signs 1 0x9740) = box27074_10_gram7_run0 :=
  box27074_10_gram7_run0_eq

private def box27074_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram7_run0 0 0 4 7 (-161990188302143) false).map Grid.toRows)
private def box27074_10_gram7_left : Option (Grid 12) := box27074_10_gram7_leftRows.map Grid.ofRows
private theorem box27074_10_gram7_left_eq : splitChild? row27074Orientation.signs box27074_10_gram7_run0 0 0 4 7 (-161990188302143) false = box27074_10_gram7_left := by decide +kernel

private def box27074_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram7_run0 0 0 4 7 (-161990188302143) true).map Grid.toRows)
private def box27074_10_gram7_right : Option (Grid 12) := box27074_10_gram7_rightRows.map Grid.ofRows
private theorem box27074_10_gram7_right_eq : splitChild? row27074Orientation.signs box27074_10_gram7_run0 0 0 4 7 (-161990188302143) true = box27074_10_gram7_right := by decide +kernel

private def box27074_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_10_gram7_left.bind (run row27074Orientation.signs 3 0x732032a773a4))).map Grid.toRows)
private def box27074_10_gram8_run0 : Option (Grid 12) := box27074_10_gram8_run0Rows.map Grid.ofRows
private theorem box27074_10_gram8_run0_eq : (box27074_10_gram7_left.bind (run row27074Orientation.signs 3 0x732032a773a4)) = box27074_10_gram8_run0 := by decide +kernel

private theorem box27074_10_gram8_run : box27074_10_gram7_left.bind (run row27074Orientation.signs 3 0x732032a773a4) = box27074_10_gram8_run0 :=
  box27074_10_gram8_run0_eq

def box27074_10_gram8 : Tree 12 := .close 3 0x732032a773a4
private theorem box27074_10_gram8_checked : box27074_10_gram8.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box27074_10_gram8_run (by decide +kernel)

private def box27074_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_10_gram7_right.bind (run row27074Orientation.signs 8 0x429792a697a4a981a03142a7a1747140))).map Grid.toRows)
private def box27074_10_gram9_run0 : Option (Grid 12) := box27074_10_gram9_run0Rows.map Grid.ofRows
private theorem box27074_10_gram9_run0_eq : (box27074_10_gram7_right.bind (run row27074Orientation.signs 8 0x429792a697a4a981a03142a7a1747140)) = box27074_10_gram9_run0 := by decide +kernel

private theorem box27074_10_gram9_run : box27074_10_gram7_right.bind (run row27074Orientation.signs 8 0x429792a697a4a981a03142a7a1747140) = box27074_10_gram9_run0 :=
  box27074_10_gram9_run0_eq

private def box27074_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram9_run0 0 0 0 7 (158082319052708) false).map Grid.toRows)
private def box27074_10_gram9_left : Option (Grid 12) := box27074_10_gram9_leftRows.map Grid.ofRows
private theorem box27074_10_gram9_left_eq : splitChild? row27074Orientation.signs box27074_10_gram9_run0 0 0 0 7 (158082319052708) false = box27074_10_gram9_left := by decide +kernel

private def box27074_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram9_run0 0 0 0 7 (158082319052708) true).map Grid.toRows)
private def box27074_10_gram9_right : Option (Grid 12) := box27074_10_gram9_rightRows.map Grid.ofRows
private theorem box27074_10_gram9_right_eq : splitChild? row27074Orientation.signs box27074_10_gram9_run0 0 0 0 7 (158082319052708) true = box27074_10_gram9_right := by decide +kernel

private def box27074_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_10_gram9_left.bind (run row27074Orientation.signs 3 0x70a4a074a072))).map Grid.toRows)
private def box27074_10_gram10_run0 : Option (Grid 12) := box27074_10_gram10_run0Rows.map Grid.ofRows
private theorem box27074_10_gram10_run0_eq : (box27074_10_gram9_left.bind (run row27074Orientation.signs 3 0x70a4a074a072)) = box27074_10_gram10_run0 := by decide +kernel

private theorem box27074_10_gram10_run : box27074_10_gram9_left.bind (run row27074Orientation.signs 3 0x70a4a074a072) = box27074_10_gram10_run0 :=
  box27074_10_gram10_run0_eq

def box27074_10_gram10 : Tree 12 := .close 3 0x70a4a074a072
private theorem box27074_10_gram10_checked : box27074_10_gram10.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box27074_10_gram10_run (by decide +kernel)

private def box27074_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_10_gram9_right.bind (run row27074Orientation.signs 14 0xa094a072907270525042a97190515041423154703270974073407140))).map Grid.toRows)
private def box27074_10_gram11_run0 : Option (Grid 12) := box27074_10_gram11_run0Rows.map Grid.ofRows
private theorem box27074_10_gram11_run0_eq : (box27074_10_gram9_right.bind (run row27074Orientation.signs 14 0xa094a072907270525042a97190515041423154703270974073407140)) = box27074_10_gram11_run0 := by decide +kernel

private theorem box27074_10_gram11_run : box27074_10_gram9_right.bind (run row27074Orientation.signs 14 0xa094a072907270525042a97190515041423154703270974073407140) = box27074_10_gram11_run0 :=
  box27074_10_gram11_run0_eq

def box27074_10_gram11 : Tree 12 := .close 14 0xa094a072907270525042a97190515041423154703270974073407140
private theorem box27074_10_gram11_checked : box27074_10_gram11.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box27074_10_gram11_run (by decide +kernel)

def box27074_10_gram9 : Tree 12 := .split 8 0x429792a697a4a981a03142a7a1747140 0 7 (158082319052708) box27074_10_gram10 box27074_10_gram11
private theorem box27074_10_gram9_checked : box27074_10_gram9.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box27074_10_gram9_run box27074_10_gram9_left_eq box27074_10_gram9_right_eq box27074_10_gram10_checked box27074_10_gram11_checked

def box27074_10_gram7 : Tree 12 := .split 1 0x9740 4 7 (-161990188302143) box27074_10_gram8 box27074_10_gram9
private theorem box27074_10_gram7_checked : box27074_10_gram7.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box27074_10_gram7_run box27074_10_gram7_left_eq box27074_10_gram7_right_eq box27074_10_gram8_checked box27074_10_gram9_checked

def box27074_10_gram1 : Tree 12 := .split 0 0x0 0 7 (113523452323222) box27074_10_gram2 box27074_10_gram7
private theorem box27074_10_gram1_checked : box27074_10_gram1.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box27074_10_gram1_run box27074_10_gram1_left_eq box27074_10_gram1_right_eq box27074_10_gram2_checked box27074_10_gram7_checked

private def box27074_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_10_gram0_right.bind (run row27074Orientation.signs 1 0x7041))).map Grid.toRows)
private def box27074_10_gram12_run0 : Option (Grid 12) := box27074_10_gram12_run0Rows.map Grid.ofRows
private theorem box27074_10_gram12_run0_eq : (box27074_10_gram0_right.bind (run row27074Orientation.signs 1 0x7041)) = box27074_10_gram12_run0 := by decide +kernel

private theorem box27074_10_gram12_run : box27074_10_gram0_right.bind (run row27074Orientation.signs 1 0x7041) = box27074_10_gram12_run0 :=
  box27074_10_gram12_run0_eq

private def box27074_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram12_run0 0 0 0 7 (108672282277017) false).map Grid.toRows)
private def box27074_10_gram12_left : Option (Grid 12) := box27074_10_gram12_leftRows.map Grid.ofRows
private theorem box27074_10_gram12_left_eq : splitChild? row27074Orientation.signs box27074_10_gram12_run0 0 0 0 7 (108672282277017) false = box27074_10_gram12_left := by decide +kernel

private def box27074_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram12_run0 0 0 0 7 (108672282277017) true).map Grid.toRows)
private def box27074_10_gram12_right : Option (Grid 12) := box27074_10_gram12_rightRows.map Grid.ofRows
private theorem box27074_10_gram12_right_eq : splitChild? row27074Orientation.signs box27074_10_gram12_run0 0 0 0 7 (108672282277017) true = box27074_10_gram12_right := by decide +kernel

private theorem box27074_10_gram13_run : box27074_10_gram12_left.bind (run row27074Orientation.signs 0 0x0) = box27074_10_gram12_left :=
  run_from_zero row27074Orientation.signs 0 box27074_10_gram12_left

private def box27074_10_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram12_left 0 0 4 7 (-70267208676881) false).map Grid.toRows)
private def box27074_10_gram13_left : Option (Grid 12) := box27074_10_gram13_leftRows.map Grid.ofRows
private theorem box27074_10_gram13_left_eq : splitChild? row27074Orientation.signs box27074_10_gram12_left 0 0 4 7 (-70267208676881) false = box27074_10_gram13_left := by decide +kernel

private def box27074_10_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram12_left 0 0 4 7 (-70267208676881) true).map Grid.toRows)
private def box27074_10_gram13_right : Option (Grid 12) := box27074_10_gram13_rightRows.map Grid.ofRows
private theorem box27074_10_gram13_right_eq : splitChild? row27074Orientation.signs box27074_10_gram12_left 0 0 4 7 (-70267208676881) true = box27074_10_gram13_right := by decide +kernel

private theorem box27074_10_gram14_run : box27074_10_gram13_left.bind (run row27074Orientation.signs 0 0x0) = box27074_10_gram13_left :=
  run_from_zero row27074Orientation.signs 0 box27074_10_gram13_left

private def box27074_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram13_left 0 0 0 7 (66539000570633) false).map Grid.toRows)
private def box27074_10_gram14_left : Option (Grid 12) := box27074_10_gram14_leftRows.map Grid.ofRows
private theorem box27074_10_gram14_left_eq : splitChild? row27074Orientation.signs box27074_10_gram13_left 0 0 0 7 (66539000570633) false = box27074_10_gram14_left := by decide +kernel

private def box27074_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram13_left 0 0 0 7 (66539000570633) true).map Grid.toRows)
private def box27074_10_gram14_right : Option (Grid 12) := box27074_10_gram14_rightRows.map Grid.ofRows
private theorem box27074_10_gram14_right_eq : splitChild? row27074Orientation.signs box27074_10_gram13_left 0 0 0 7 (66539000570633) true = box27074_10_gram14_right := by decide +kernel

private def box27074_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_10_gram14_left.bind (run row27074Orientation.signs 8 0x4230321032414231213042a742703270))).map Grid.toRows)
private def box27074_10_gram15_run0 : Option (Grid 12) := box27074_10_gram15_run0Rows.map Grid.ofRows
private theorem box27074_10_gram15_run0_eq : (box27074_10_gram14_left.bind (run row27074Orientation.signs 8 0x4230321032414231213042a742703270)) = box27074_10_gram15_run0 := by decide +kernel

private theorem box27074_10_gram15_run : box27074_10_gram14_left.bind (run row27074Orientation.signs 8 0x4230321032414231213042a742703270) = box27074_10_gram15_run0 :=
  box27074_10_gram15_run0_eq

def box27074_10_gram15 : Tree 12 := .close 8 0x4230321032414231213042a742703270
private theorem box27074_10_gram15_checked : box27074_10_gram15.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box27074_10_gram15_run (by decide +kernel)

private def box27074_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_10_gram14_right.bind (run row27074Orientation.signs 3 0x40a770a4a072))).map Grid.toRows)
private def box27074_10_gram16_run0 : Option (Grid 12) := box27074_10_gram16_run0Rows.map Grid.ofRows
private theorem box27074_10_gram16_run0_eq : (box27074_10_gram14_right.bind (run row27074Orientation.signs 3 0x40a770a4a072)) = box27074_10_gram16_run0 := by decide +kernel

private theorem box27074_10_gram16_run : box27074_10_gram14_right.bind (run row27074Orientation.signs 3 0x40a770a4a072) = box27074_10_gram16_run0 :=
  box27074_10_gram16_run0_eq

def box27074_10_gram16 : Tree 12 := .close 3 0x40a770a4a072
private theorem box27074_10_gram16_checked : box27074_10_gram16.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box27074_10_gram16_run (by decide +kernel)

def box27074_10_gram14 : Tree 12 := .split 0 0x0 0 7 (66539000570633) box27074_10_gram15 box27074_10_gram16
private theorem box27074_10_gram14_checked : box27074_10_gram14.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram13_left = true :=
  Tree.checkToFrom_split_eq box27074_10_gram14_run box27074_10_gram14_left_eq box27074_10_gram14_right_eq box27074_10_gram15_checked box27074_10_gram16_checked

private theorem box27074_10_gram17_run : box27074_10_gram13_right.bind (run row27074Orientation.signs 0 0x0) = box27074_10_gram13_right :=
  run_from_zero row27074Orientation.signs 0 box27074_10_gram13_right

private def box27074_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram13_right 0 0 0 7 (66539000570633) false).map Grid.toRows)
private def box27074_10_gram17_left : Option (Grid 12) := box27074_10_gram17_leftRows.map Grid.ofRows
private theorem box27074_10_gram17_left_eq : splitChild? row27074Orientation.signs box27074_10_gram13_right 0 0 0 7 (66539000570633) false = box27074_10_gram17_left := by decide +kernel

private def box27074_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram13_right 0 0 0 7 (66539000570633) true).map Grid.toRows)
private def box27074_10_gram17_right : Option (Grid 12) := box27074_10_gram17_rightRows.map Grid.ofRows
private theorem box27074_10_gram17_right_eq : splitChild? row27074Orientation.signs box27074_10_gram13_right 0 0 0 7 (66539000570633) true = box27074_10_gram17_right := by decide +kernel

private def box27074_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_10_gram17_left.bind (run row27074Orientation.signs 25 0x50a4a5735473a043a372a07270425471a24142315321427071302130732054103210507450212130a1745471327073407140))).map Grid.toRows)
private def box27074_10_gram18_run0 : Option (Grid 12) := box27074_10_gram18_run0Rows.map Grid.ofRows
private theorem box27074_10_gram18_run0_eq : (box27074_10_gram17_left.bind (run row27074Orientation.signs 25 0x50a4a5735473a043a372a07270425471a24142315321427071302130732054103210507450212130a1745471327073407140)) = box27074_10_gram18_run0 := by decide +kernel

private theorem box27074_10_gram18_run : box27074_10_gram17_left.bind (run row27074Orientation.signs 25 0x50a4a5735473a043a372a07270425471a24142315321427071302130732054103210507450212130a1745471327073407140) = box27074_10_gram18_run0 :=
  box27074_10_gram18_run0_eq

def box27074_10_gram18 : Tree 12 := .close 25 0x50a4a5735473a043a372a07270425471a24142315321427071302130732054103210507450212130a1745471327073407140
private theorem box27074_10_gram18_checked : box27074_10_gram18.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box27074_10_gram18_run (by decide +kernel)

private def box27074_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_10_gram17_right.bind (run row27074Orientation.signs 14 0xa140a130a072a041a130a253a0723210a2532130a573807332707340))).map Grid.toRows)
private def box27074_10_gram19_run0 : Option (Grid 12) := box27074_10_gram19_run0Rows.map Grid.ofRows
private theorem box27074_10_gram19_run0_eq : (box27074_10_gram17_right.bind (run row27074Orientation.signs 14 0xa140a130a072a041a130a253a0723210a2532130a573807332707340)) = box27074_10_gram19_run0 := by decide +kernel

private theorem box27074_10_gram19_run : box27074_10_gram17_right.bind (run row27074Orientation.signs 14 0xa140a130a072a041a130a253a0723210a2532130a573807332707340) = box27074_10_gram19_run0 :=
  box27074_10_gram19_run0_eq

private def box27074_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram19_run0 0 0 4 7 (-47336463770566) false).map Grid.toRows)
private def box27074_10_gram19_left : Option (Grid 12) := box27074_10_gram19_leftRows.map Grid.ofRows
private theorem box27074_10_gram19_left_eq : splitChild? row27074Orientation.signs box27074_10_gram19_run0 0 0 4 7 (-47336463770566) false = box27074_10_gram19_left := by decide +kernel

private def box27074_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram19_run0 0 0 4 7 (-47336463770566) true).map Grid.toRows)
private def box27074_10_gram19_right : Option (Grid 12) := box27074_10_gram19_rightRows.map Grid.ofRows
private theorem box27074_10_gram19_right_eq : splitChild? row27074Orientation.signs box27074_10_gram19_run0 0 0 4 7 (-47336463770566) true = box27074_10_gram19_right := by decide +kernel

private def box27074_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_10_gram19_left.bind (run row27074Orientation.signs 5 0x741071a470a4a1747140))).map Grid.toRows)
private def box27074_10_gram20_run0 : Option (Grid 12) := box27074_10_gram20_run0Rows.map Grid.ofRows
private theorem box27074_10_gram20_run0_eq : (box27074_10_gram19_left.bind (run row27074Orientation.signs 5 0x741071a470a4a1747140)) = box27074_10_gram20_run0 := by decide +kernel

private theorem box27074_10_gram20_run : box27074_10_gram19_left.bind (run row27074Orientation.signs 5 0x741071a470a4a1747140) = box27074_10_gram20_run0 :=
  box27074_10_gram20_run0_eq

def box27074_10_gram20 : Tree 12 := .close 5 0x741071a470a4a1747140
private theorem box27074_10_gram20_checked : box27074_10_gram20.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box27074_10_gram20_run (by decide +kernel)

private def box27074_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_10_gram19_right.bind (run row27074Orientation.signs 18 0x321093212130321092a69753a25380438470213032108043847021308043847032707340))).map Grid.toRows)
private def box27074_10_gram21_run0 : Option (Grid 12) := box27074_10_gram21_run0Rows.map Grid.ofRows
private theorem box27074_10_gram21_run0_eq : (box27074_10_gram19_right.bind (run row27074Orientation.signs 18 0x321093212130321092a69753a25380438470213032108043847021308043847032707340)) = box27074_10_gram21_run0 := by decide +kernel

private theorem box27074_10_gram21_run : box27074_10_gram19_right.bind (run row27074Orientation.signs 18 0x321093212130321092a69753a25380438470213032108043847021308043847032707340) = box27074_10_gram21_run0 :=
  box27074_10_gram21_run0_eq

private def box27074_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram21_run0 0 0 0 7 (87605641423825) false).map Grid.toRows)
private def box27074_10_gram21_left : Option (Grid 12) := box27074_10_gram21_leftRows.map Grid.ofRows
private theorem box27074_10_gram21_left_eq : splitChild? row27074Orientation.signs box27074_10_gram21_run0 0 0 0 7 (87605641423825) false = box27074_10_gram21_left := by decide +kernel

private def box27074_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram21_run0 0 0 0 7 (87605641423825) true).map Grid.toRows)
private def box27074_10_gram21_right : Option (Grid 12) := box27074_10_gram21_rightRows.map Grid.ofRows
private theorem box27074_10_gram21_right_eq : splitChild? row27074Orientation.signs box27074_10_gram21_run0 0 0 0 7 (87605641423825) true = box27074_10_gram21_right := by decide +kernel

private def box27074_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_10_gram21_left.bind (run row27074Orientation.signs 32 0x20a7a29670a4a273a0737043a0727042928182714271423198217421a940823042302130732071203210917490748143804397429781a0419821972184704230213097b892a6a17442838273b753a2539843814380435321847042703270734071407320))).map Grid.toRows)
private def box27074_10_gram22_run0 : Option (Grid 12) := box27074_10_gram22_run0Rows.map Grid.ofRows
private theorem box27074_10_gram22_run0_eq : (box27074_10_gram21_left.bind (run row27074Orientation.signs 32 0x20a7a29670a4a273a0737043a0727042928182714271423198217421a940823042302130732071203210917490748143804397429781a0419821972184704230213097b892a6a17442838273b753a2539843814380435321847042703270734071407320)) = box27074_10_gram22_run0 := by decide +kernel

private def box27074_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_10_gram22_run0.bind (run row27074Orientation.signs 18 0x20a7a29670a4a273a0737043a0727042928182714271423198217421a940823042302130))).map Grid.toRows)
private def box27074_10_gram22_run32 : Option (Grid 12) := box27074_10_gram22_run32Rows.map Grid.ofRows
private theorem box27074_10_gram22_run32_eq : (box27074_10_gram22_run0.bind (run row27074Orientation.signs 18 0x20a7a29670a4a273a0737043a0727042928182714271423198217421a940823042302130)) = box27074_10_gram22_run32 := by decide +kernel

private theorem box27074_10_gram22_run : box27074_10_gram21_left.bind (run row27074Orientation.signs 50 0x20a7a29670a4a273a0737043a0727042928182714271423198217421a940823042302130732071203210917490748143804397429781a0419821972184704230213097b892a6a17442838273b753a2539843814380435321847042703270734071407320) = box27074_10_gram22_run32 :=
  run_from_eq row27074Orientation.signs 32 18 0x20a7a29670a4a273a0737043a0727042928182714271423198217421a940823042302130732071203210917490748143804397429781a0419821972184704230213097b892a6a17442838273b753a2539843814380435321847042703270734071407320 box27074_10_gram22_run0_eq (box27074_10_gram22_run32_eq)

def box27074_10_gram22 : Tree 12 := .close 50 0x20a7a29670a4a273a0737043a0727042928182714271423198217421a940823042302130732071203210917490748143804397429781a0419821972184704230213097b892a6a17442838273b753a2539843814380435321847042703270734071407320
private theorem box27074_10_gram22_checked : box27074_10_gram22.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box27074_10_gram22_run (by decide +kernel)

private def box27074_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_10_gram21_right.bind (run row27074Orientation.signs 32 0x42a7a296928182718270a94042302130321091749074974297819281a0414231982197214230213097b892a6a174b7538143804398218470a2708270327073407140))).map Grid.toRows)
private def box27074_10_gram23_run0 : Option (Grid 12) := box27074_10_gram23_run0Rows.map Grid.ofRows
private theorem box27074_10_gram23_run0_eq : (box27074_10_gram21_right.bind (run row27074Orientation.signs 32 0x42a7a296928182718270a94042302130321091749074974297819281a0414231982197214230213097b892a6a174b7538143804398218470a2708270327073407140)) = box27074_10_gram23_run0 := by decide +kernel

private def box27074_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_10_gram23_run0.bind (run row27074Orientation.signs 1 0x42a7))).map Grid.toRows)
private def box27074_10_gram23_run32 : Option (Grid 12) := box27074_10_gram23_run32Rows.map Grid.ofRows
private theorem box27074_10_gram23_run32_eq : (box27074_10_gram23_run0.bind (run row27074Orientation.signs 1 0x42a7)) = box27074_10_gram23_run32 := by decide +kernel

private theorem box27074_10_gram23_run : box27074_10_gram21_right.bind (run row27074Orientation.signs 33 0x42a7a296928182718270a94042302130321091749074974297819281a0414231982197214230213097b892a6a174b7538143804398218470a2708270327073407140) = box27074_10_gram23_run32 :=
  run_from_eq row27074Orientation.signs 32 1 0x42a7a296928182718270a94042302130321091749074974297819281a0414231982197214230213097b892a6a174b7538143804398218470a2708270327073407140 box27074_10_gram23_run0_eq (box27074_10_gram23_run32_eq)

def box27074_10_gram23 : Tree 12 := .close 33 0x42a7a296928182718270a94042302130321091749074974297819281a0414231982197214230213097b892a6a174b7538143804398218470a2708270327073407140
private theorem box27074_10_gram23_checked : box27074_10_gram23.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box27074_10_gram23_run (by decide +kernel)

def box27074_10_gram21 : Tree 12 := .split 18 0x321093212130321092a69753a25380438470213032108043847021308043847032707340 0 7 (87605641423825) box27074_10_gram22 box27074_10_gram23
private theorem box27074_10_gram21_checked : box27074_10_gram21.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box27074_10_gram21_run box27074_10_gram21_left_eq box27074_10_gram21_right_eq box27074_10_gram22_checked box27074_10_gram23_checked

def box27074_10_gram19 : Tree 12 := .split 14 0xa140a130a072a041a130a253a0723210a2532130a573807332707340 4 7 (-47336463770566) box27074_10_gram20 box27074_10_gram21
private theorem box27074_10_gram19_checked : box27074_10_gram19.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box27074_10_gram19_run box27074_10_gram19_left_eq box27074_10_gram19_right_eq box27074_10_gram20_checked box27074_10_gram21_checked

def box27074_10_gram17 : Tree 12 := .split 0 0x0 0 7 (66539000570633) box27074_10_gram18 box27074_10_gram19
private theorem box27074_10_gram17_checked : box27074_10_gram17.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram13_right = true :=
  Tree.checkToFrom_split_eq box27074_10_gram17_run box27074_10_gram17_left_eq box27074_10_gram17_right_eq box27074_10_gram18_checked box27074_10_gram19_checked

def box27074_10_gram13 : Tree 12 := .split 0 0x0 4 7 (-70267208676881) box27074_10_gram14 box27074_10_gram17
private theorem box27074_10_gram13_checked : box27074_10_gram13.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram12_left = true :=
  Tree.checkToFrom_split_eq box27074_10_gram13_run box27074_10_gram13_left_eq box27074_10_gram13_right_eq box27074_10_gram14_checked box27074_10_gram17_checked

private theorem box27074_10_gram24_run : box27074_10_gram12_right.bind (run row27074Orientation.signs 0 0x0) = box27074_10_gram12_right :=
  run_from_zero row27074Orientation.signs 0 box27074_10_gram12_right

private def box27074_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram12_right 0 0 4 7 (-70267208676881) false).map Grid.toRows)
private def box27074_10_gram24_left : Option (Grid 12) := box27074_10_gram24_leftRows.map Grid.ofRows
private theorem box27074_10_gram24_left_eq : splitChild? row27074Orientation.signs box27074_10_gram12_right 0 0 4 7 (-70267208676881) false = box27074_10_gram24_left := by decide +kernel

private def box27074_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram12_right 0 0 4 7 (-70267208676881) true).map Grid.toRows)
private def box27074_10_gram24_right : Option (Grid 12) := box27074_10_gram24_rightRows.map Grid.ofRows
private theorem box27074_10_gram24_right_eq : splitChild? row27074Orientation.signs box27074_10_gram12_right 0 0 4 7 (-70267208676881) true = box27074_10_gram24_right := by decide +kernel

private def box27074_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_10_gram24_left.bind (run row27074Orientation.signs 32 0x5042543254a132414231a14021404230a1302130321042a721a750a770a4a174a253a571a04132702150a3407140a13070a4a174a0725072a0417140a13070a4a174a0727341a0317140a13070a4a031a130a174a07270417140))).map Grid.toRows)
private def box27074_10_gram25_run0 : Option (Grid 12) := box27074_10_gram25_run0Rows.map Grid.ofRows
private theorem box27074_10_gram25_run0_eq : (box27074_10_gram24_left.bind (run row27074Orientation.signs 32 0x5042543254a132414231a14021404230a1302130321042a721a750a770a4a174a253a571a04132702150a3407140a13070a4a174a0725072a0417140a13070a4a174a0727341a0317140a13070a4a031a130a174a07270417140)) = box27074_10_gram25_run0 := by decide +kernel

private def box27074_10_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_10_gram25_run0.bind (run row27074Orientation.signs 13 0x5042543254a132414231a14021404230a1302130321042a721a7))).map Grid.toRows)
private def box27074_10_gram25_run32 : Option (Grid 12) := box27074_10_gram25_run32Rows.map Grid.ofRows
private theorem box27074_10_gram25_run32_eq : (box27074_10_gram25_run0.bind (run row27074Orientation.signs 13 0x5042543254a132414231a14021404230a1302130321042a721a7)) = box27074_10_gram25_run32 := by decide +kernel

private theorem box27074_10_gram25_run : box27074_10_gram24_left.bind (run row27074Orientation.signs 45 0x5042543254a132414231a14021404230a1302130321042a721a750a770a4a174a253a571a04132702150a3407140a13070a4a174a0725072a0417140a13070a4a174a0727341a0317140a13070a4a031a130a174a07270417140) = box27074_10_gram25_run32 :=
  run_from_eq row27074Orientation.signs 32 13 0x5042543254a132414231a14021404230a1302130321042a721a750a770a4a174a253a571a04132702150a3407140a13070a4a174a0725072a0417140a13070a4a174a0727341a0317140a13070a4a031a130a174a07270417140 box27074_10_gram25_run0_eq (box27074_10_gram25_run32_eq)

def box27074_10_gram25 : Tree 12 := .close 45 0x5042543254a132414231a14021404230a1302130321042a721a750a770a4a174a253a571a04132702150a3407140a13070a4a174a0725072a0417140a13070a4a174a0727341a0317140a13070a4a031a130a174a07270417140
private theorem box27074_10_gram25_checked : box27074_10_gram25.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram24_left = true :=
  Tree.checkToFrom_close_eq box27074_10_gram25_run (by decide +kernel)

private def box27074_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_10_gram24_right.bind (run row27074Orientation.signs 13 0x80a3a0724283a25384718270714080a3a573a072734170417140))).map Grid.toRows)
private def box27074_10_gram26_run0 : Option (Grid 12) := box27074_10_gram26_run0Rows.map Grid.ofRows
private theorem box27074_10_gram26_run0_eq : (box27074_10_gram24_right.bind (run row27074Orientation.signs 13 0x80a3a0724283a25384718270714080a3a573a072734170417140)) = box27074_10_gram26_run0 := by decide +kernel

private theorem box27074_10_gram26_run : box27074_10_gram24_right.bind (run row27074Orientation.signs 13 0x80a3a0724283a25384718270714080a3a573a072734170417140) = box27074_10_gram26_run0 :=
  box27074_10_gram26_run0_eq

private def box27074_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram26_run0 0 0 0 7 (135972534749659) false).map Grid.toRows)
private def box27074_10_gram26_left : Option (Grid 12) := box27074_10_gram26_leftRows.map Grid.ofRows
private theorem box27074_10_gram26_left_eq : splitChild? row27074Orientation.signs box27074_10_gram26_run0 0 0 0 7 (135972534749659) false = box27074_10_gram26_left := by decide +kernel

private def box27074_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram26_run0 0 0 0 7 (135972534749659) true).map Grid.toRows)
private def box27074_10_gram26_right : Option (Grid 12) := box27074_10_gram26_rightRows.map Grid.ofRows
private theorem box27074_10_gram26_right_eq : splitChild? row27074Orientation.signs box27074_10_gram26_run0 0 0 0 7 (135972534749659) true = box27074_10_gram26_right := by decide +kernel

private def box27074_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_10_gram26_left.bind (run row27074Orientation.signs 18 0x2130321092a6a270a140a041a1302130a17480a3a253a072423121808270327073407140))).map Grid.toRows)
private def box27074_10_gram27_run0 : Option (Grid 12) := box27074_10_gram27_run0Rows.map Grid.ofRows
private theorem box27074_10_gram27_run0_eq : (box27074_10_gram26_left.bind (run row27074Orientation.signs 18 0x2130321092a6a270a140a041a1302130a17480a3a253a072423121808270327073407140)) = box27074_10_gram27_run0 := by decide +kernel

private theorem box27074_10_gram27_run : box27074_10_gram26_left.bind (run row27074Orientation.signs 18 0x2130321092a6a270a140a041a1302130a17480a3a253a072423121808270327073407140) = box27074_10_gram27_run0 :=
  box27074_10_gram27_run0_eq

private def box27074_10_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram27_run0 0 0 4 7 (-47336463770566) false).map Grid.toRows)
private def box27074_10_gram27_left : Option (Grid 12) := box27074_10_gram27_leftRows.map Grid.ofRows
private theorem box27074_10_gram27_left_eq : splitChild? row27074Orientation.signs box27074_10_gram27_run0 0 0 4 7 (-47336463770566) false = box27074_10_gram27_left := by decide +kernel

private def box27074_10_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27074Orientation.signs box27074_10_gram27_run0 0 0 4 7 (-47336463770566) true).map Grid.toRows)
private def box27074_10_gram27_right : Option (Grid 12) := box27074_10_gram27_rightRows.map Grid.ofRows
private theorem box27074_10_gram27_right_eq : splitChild? row27074Orientation.signs box27074_10_gram27_run0 0 0 4 7 (-47336463770566) true = box27074_10_gram27_right := by decide +kernel

private def box27074_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_10_gram27_left.bind (run row27074Orientation.signs 1 0xa174))).map Grid.toRows)
private def box27074_10_gram28_run0 : Option (Grid 12) := box27074_10_gram28_run0Rows.map Grid.ofRows
private theorem box27074_10_gram28_run0_eq : (box27074_10_gram27_left.bind (run row27074Orientation.signs 1 0xa174)) = box27074_10_gram28_run0 := by decide +kernel

private theorem box27074_10_gram28_run : box27074_10_gram27_left.bind (run row27074Orientation.signs 1 0xa174) = box27074_10_gram28_run0 :=
  box27074_10_gram28_run0_eq

def box27074_10_gram28 : Tree 12 := .close 1 0xa174
private theorem box27074_10_gram28_checked : box27074_10_gram28.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram27_left = true :=
  Tree.checkToFrom_close_eq box27074_10_gram28_run (by decide +kernel)

private def box27074_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_10_gram27_right.bind (run row27074Orientation.signs 27 0x742042a7a296a9409074978192818271a0419821827021402130321097b842a7a1742174b75380438471982182704270327073407140))).map Grid.toRows)
private def box27074_10_gram29_run0 : Option (Grid 12) := box27074_10_gram29_run0Rows.map Grid.ofRows
private theorem box27074_10_gram29_run0_eq : (box27074_10_gram27_right.bind (run row27074Orientation.signs 27 0x742042a7a296a9409074978192818271a0419821827021402130321097b842a7a1742174b75380438471982182704270327073407140)) = box27074_10_gram29_run0 := by decide +kernel

private theorem box27074_10_gram29_run : box27074_10_gram27_right.bind (run row27074Orientation.signs 27 0x742042a7a296a9409074978192818271a0419821827021402130321097b842a7a1742174b75380438471982182704270327073407140) = box27074_10_gram29_run0 :=
  box27074_10_gram29_run0_eq

def box27074_10_gram29 : Tree 12 := .close 27 0x742042a7a296a9409074978192818271a0419821827021402130321097b842a7a1742174b75380438471982182704270327073407140
private theorem box27074_10_gram29_checked : box27074_10_gram29.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram27_right = true :=
  Tree.checkToFrom_close_eq box27074_10_gram29_run (by decide +kernel)

def box27074_10_gram27 : Tree 12 := .split 18 0x2130321092a6a270a140a041a1302130a17480a3a253a072423121808270327073407140 4 7 (-47336463770566) box27074_10_gram28 box27074_10_gram29
private theorem box27074_10_gram27_checked : box27074_10_gram27.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram26_left = true :=
  Tree.checkToFrom_split_eq box27074_10_gram27_run box27074_10_gram27_left_eq box27074_10_gram27_right_eq box27074_10_gram28_checked box27074_10_gram29_checked

private def box27074_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27074_10_gram26_right.bind (run row27074Orientation.signs 15 0x1075504154a0a530508780a350a3a072a253a05354718071507132707140))).map Grid.toRows)
private def box27074_10_gram30_run0 : Option (Grid 12) := box27074_10_gram30_run0Rows.map Grid.ofRows
private theorem box27074_10_gram30_run0_eq : (box27074_10_gram26_right.bind (run row27074Orientation.signs 15 0x1075504154a0a530508780a350a3a072a253a05354718071507132707140)) = box27074_10_gram30_run0 := by decide +kernel

private theorem box27074_10_gram30_run : box27074_10_gram26_right.bind (run row27074Orientation.signs 15 0x1075504154a0a530508780a350a3a072a253a05354718071507132707140) = box27074_10_gram30_run0 :=
  box27074_10_gram30_run0_eq

def box27074_10_gram30 : Tree 12 := .close 15 0x1075504154a0a530508780a350a3a072a253a05354718071507132707140
private theorem box27074_10_gram30_checked : box27074_10_gram30.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box27074_10_gram30_run (by decide +kernel)

def box27074_10_gram26 : Tree 12 := .split 13 0x80a3a0724283a25384718270714080a3a573a072734170417140 0 7 (135972534749659) box27074_10_gram27 box27074_10_gram30
private theorem box27074_10_gram26_checked : box27074_10_gram26.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box27074_10_gram26_run box27074_10_gram26_left_eq box27074_10_gram26_right_eq box27074_10_gram27_checked box27074_10_gram30_checked

def box27074_10_gram24 : Tree 12 := .split 0 0x0 4 7 (-70267208676881) box27074_10_gram25 box27074_10_gram26
private theorem box27074_10_gram24_checked : box27074_10_gram24.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box27074_10_gram24_run box27074_10_gram24_left_eq box27074_10_gram24_right_eq box27074_10_gram25_checked box27074_10_gram26_checked

def box27074_10_gram12 : Tree 12 := .split 1 0x7041 0 7 (108672282277017) box27074_10_gram13 box27074_10_gram24
private theorem box27074_10_gram12_checked : box27074_10_gram12.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box27074_10_gram12_run box27074_10_gram12_left_eq box27074_10_gram12_right_eq box27074_10_gram13_checked box27074_10_gram24_checked

def box27074_10_gram0 : Tree 12 := .split 10 0xa2533210215050212150a573a043705254919041 4 7 (-116128698489512) box27074_10_gram1 box27074_10_gram12
private theorem box27074_10_gram0_checked : box27074_10_gram0.checkToFrom row27074Orientation.signs (fun _ => false) box27074_10_start = true :=
  Tree.checkToFrom_split_eq box27074_10_gram0_run box27074_10_gram0_left_eq box27074_10_gram0_right_eq box27074_10_gram1_checked box27074_10_gram12_checked

def box27074_10 : CoherenceTree 12 := .box box27074_10_gram0

theorem box27074_10_checked : box27074_10.withAngles row27074Pattern row27074Orientation.signs row27074Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27074Pattern) (s := row27074Orientation.signs) (cuts := row27074Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box27074_10_gram0)
    box27074_10_start_eq box27074_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
