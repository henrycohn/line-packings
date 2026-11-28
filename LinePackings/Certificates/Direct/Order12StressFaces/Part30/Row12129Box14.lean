module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12129Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12129 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12129_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12129Pattern row12129Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box12129_14_start : Option (Grid 12) := box12129_14_startRows.map Grid.ofRows
private theorem box12129_14_start_eq : (some (angleStart row12129Pattern row12129Cuts (208959985835573, 209329421742506))) = box12129_14_start := by decide +kernel

private def box12129_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_14_start.bind (run row12129Orientation.signs 10 0xa1942130321091a4a1942130321091a463b74296))).map Grid.toRows)
private def box12129_14_gram0_run0 : Option (Grid 12) := box12129_14_gram0_run0Rows.map Grid.ofRows
private theorem box12129_14_gram0_run0_eq : (box12129_14_start.bind (run row12129Orientation.signs 10 0xa1942130321091a4a1942130321091a463b74296)) = box12129_14_gram0_run0 := by decide +kernel

private theorem box12129_14_gram0_run : box12129_14_start.bind (run row12129Orientation.signs 10 0xa1942130321091a4a1942130321091a463b74296) = box12129_14_gram0_run0 :=
  box12129_14_gram0_run0_eq

private def box12129_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_14_gram0_run0 0 0 3 10 (-119053892000608) false).map Grid.toRows)
private def box12129_14_gram0_left : Option (Grid 12) := box12129_14_gram0_leftRows.map Grid.ofRows
private theorem box12129_14_gram0_left_eq : splitChild? row12129Orientation.signs box12129_14_gram0_run0 0 0 3 10 (-119053892000608) false = box12129_14_gram0_left := by decide +kernel

private def box12129_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_14_gram0_run0 0 0 3 10 (-119053892000608) true).map Grid.toRows)
private def box12129_14_gram0_right : Option (Grid 12) := box12129_14_gram0_rightRows.map Grid.ofRows
private theorem box12129_14_gram0_right_eq : splitChild? row12129Orientation.signs box12129_14_gram0_run0 0 0 3 10 (-119053892000608) true = box12129_14_gram0_right := by decide +kernel

private def box12129_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_14_gram0_left.bind (run row12129Orientation.signs 2 0x63a743a7))).map Grid.toRows)
private def box12129_14_gram1_run0 : Option (Grid 12) := box12129_14_gram1_run0Rows.map Grid.ofRows
private theorem box12129_14_gram1_run0_eq : (box12129_14_gram0_left.bind (run row12129Orientation.signs 2 0x63a743a7)) = box12129_14_gram1_run0 := by decide +kernel

private theorem box12129_14_gram1_run : box12129_14_gram0_left.bind (run row12129Orientation.signs 2 0x63a743a7) = box12129_14_gram1_run0 :=
  box12129_14_gram1_run0_eq

private def box12129_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_14_gram1_run0 0 0 3 4 (80388609132414) false).map Grid.toRows)
private def box12129_14_gram1_left : Option (Grid 12) := box12129_14_gram1_leftRows.map Grid.ofRows
private theorem box12129_14_gram1_left_eq : splitChild? row12129Orientation.signs box12129_14_gram1_run0 0 0 3 4 (80388609132414) false = box12129_14_gram1_left := by decide +kernel

private def box12129_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_14_gram1_run0 0 0 3 4 (80388609132414) true).map Grid.toRows)
private def box12129_14_gram1_right : Option (Grid 12) := box12129_14_gram1_rightRows.map Grid.ofRows
private theorem box12129_14_gram1_right_eq : splitChild? row12129Orientation.signs box12129_14_gram1_run0 0 0 3 4 (80388609132414) true = box12129_14_gram1_right := by decide +kernel

private def box12129_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_14_gram1_left.bind (run row12129Orientation.signs 1 0x6374))).map Grid.toRows)
private def box12129_14_gram2_run0 : Option (Grid 12) := box12129_14_gram2_run0Rows.map Grid.ofRows
private theorem box12129_14_gram2_run0_eq : (box12129_14_gram1_left.bind (run row12129Orientation.signs 1 0x6374)) = box12129_14_gram2_run0 := by decide +kernel

private theorem box12129_14_gram2_run : box12129_14_gram1_left.bind (run row12129Orientation.signs 1 0x6374) = box12129_14_gram2_run0 :=
  box12129_14_gram2_run0_eq

private def box12129_14_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_14_gram2_run0 0 0 3 10 (-164191656871557) false).map Grid.toRows)
private def box12129_14_gram2_left : Option (Grid 12) := box12129_14_gram2_leftRows.map Grid.ofRows
private theorem box12129_14_gram2_left_eq : splitChild? row12129Orientation.signs box12129_14_gram2_run0 0 0 3 10 (-164191656871557) false = box12129_14_gram2_left := by decide +kernel

private def box12129_14_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_14_gram2_run0 0 0 3 10 (-164191656871557) true).map Grid.toRows)
private def box12129_14_gram2_right : Option (Grid 12) := box12129_14_gram2_rightRows.map Grid.ofRows
private theorem box12129_14_gram2_right_eq : splitChild? row12129Orientation.signs box12129_14_gram2_run0 0 0 3 10 (-164191656871557) true = box12129_14_gram2_right := by decide +kernel

private def box12129_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_14_gram2_left.bind (run row12129Orientation.signs 18 0x307470434031743070baa07340737063a043604343a1b0314031b3a743a7b1a7b1a3a173))).map Grid.toRows)
private def box12129_14_gram3_run0 : Option (Grid 12) := box12129_14_gram3_run0Rows.map Grid.ofRows
private theorem box12129_14_gram3_run0_eq : (box12129_14_gram2_left.bind (run row12129Orientation.signs 18 0x307470434031743070baa07340737063a043604343a1b0314031b3a743a7b1a7b1a3a173)) = box12129_14_gram3_run0 := by decide +kernel

private theorem box12129_14_gram3_run : box12129_14_gram2_left.bind (run row12129Orientation.signs 18 0x307470434031743070baa07340737063a043604343a1b0314031b3a743a7b1a7b1a3a173) = box12129_14_gram3_run0 :=
  box12129_14_gram3_run0_eq

def box12129_14_gram3 : Tree 12 := .close 18 0x307470434031743070baa07340737063a043604343a1b0314031b3a743a7b1a7b1a3a173
private theorem box12129_14_gram3_checked : box12129_14_gram3.checkToFrom row12129Orientation.signs (fun _ => false) box12129_14_gram2_left = true :=
  Tree.checkToFrom_close_eq box12129_14_gram3_run (by decide +kernel)

private theorem box12129_14_gram4_run : box12129_14_gram2_right.bind (run row12129Orientation.signs 0 0x0) = box12129_14_gram2_right :=
  run_from_zero row12129Orientation.signs 0 box12129_14_gram2_right

private def box12129_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_14_gram2_right 0 0 3 4 (54583485695562) false).map Grid.toRows)
private def box12129_14_gram4_left : Option (Grid 12) := box12129_14_gram4_leftRows.map Grid.ofRows
private theorem box12129_14_gram4_left_eq : splitChild? row12129Orientation.signs box12129_14_gram2_right 0 0 3 4 (54583485695562) false = box12129_14_gram4_left := by decide +kernel

private def box12129_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_14_gram2_right 0 0 3 4 (54583485695562) true).map Grid.toRows)
private def box12129_14_gram4_right : Option (Grid 12) := box12129_14_gram4_rightRows.map Grid.ofRows
private theorem box12129_14_gram4_right_eq : splitChild? row12129Orientation.signs box12129_14_gram2_right 0 0 3 4 (54583485695562) true = box12129_14_gram4_right := by decide +kernel

private def box12129_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_14_gram4_left.bind (run row12129Orientation.signs 7 0x3074704374304073706360434031))).map Grid.toRows)
private def box12129_14_gram5_run0 : Option (Grid 12) := box12129_14_gram5_run0Rows.map Grid.ofRows
private theorem box12129_14_gram5_run0_eq : (box12129_14_gram4_left.bind (run row12129Orientation.signs 7 0x3074704374304073706360434031)) = box12129_14_gram5_run0 := by decide +kernel

private theorem box12129_14_gram5_run : box12129_14_gram4_left.bind (run row12129Orientation.signs 7 0x3074704374304073706360434031) = box12129_14_gram5_run0 :=
  box12129_14_gram5_run0_eq

def box12129_14_gram5 : Tree 12 := .close 7 0x3074704374304073706360434031
private theorem box12129_14_gram5_checked : box12129_14_gram5.checkToFrom row12129Orientation.signs (fun _ => false) box12129_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box12129_14_gram5_run (by decide +kernel)

private def box12129_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_14_gram4_right.bind (run row12129Orientation.signs 4 0x7063704360434031))).map Grid.toRows)
private def box12129_14_gram6_run0 : Option (Grid 12) := box12129_14_gram6_run0Rows.map Grid.ofRows
private theorem box12129_14_gram6_run0_eq : (box12129_14_gram4_right.bind (run row12129Orientation.signs 4 0x7063704360434031)) = box12129_14_gram6_run0 := by decide +kernel

private theorem box12129_14_gram6_run : box12129_14_gram4_right.bind (run row12129Orientation.signs 4 0x7063704360434031) = box12129_14_gram6_run0 :=
  box12129_14_gram6_run0_eq

def box12129_14_gram6 : Tree 12 := .close 4 0x7063704360434031
private theorem box12129_14_gram6_checked : box12129_14_gram6.checkToFrom row12129Orientation.signs (fun _ => false) box12129_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box12129_14_gram6_run (by decide +kernel)

def box12129_14_gram4 : Tree 12 := .split 0 0x0 3 4 (54583485695562) box12129_14_gram5 box12129_14_gram6
private theorem box12129_14_gram4_checked : box12129_14_gram4.checkToFrom row12129Orientation.signs (fun _ => false) box12129_14_gram2_right = true :=
  Tree.checkToFrom_split_eq box12129_14_gram4_run box12129_14_gram4_left_eq box12129_14_gram4_right_eq box12129_14_gram5_checked box12129_14_gram6_checked

def box12129_14_gram2 : Tree 12 := .split 1 0x6374 3 10 (-164191656871557) box12129_14_gram3 box12129_14_gram4
private theorem box12129_14_gram2_checked : box12129_14_gram2.checkToFrom row12129Orientation.signs (fun _ => false) box12129_14_gram1_left = true :=
  Tree.checkToFrom_split_eq box12129_14_gram2_run box12129_14_gram2_left_eq box12129_14_gram2_right_eq box12129_14_gram3_checked box12129_14_gram4_checked

private def box12129_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_14_gram1_right.bind (run row12129Orientation.signs 3 0x432042a34031))).map Grid.toRows)
private def box12129_14_gram7_run0 : Option (Grid 12) := box12129_14_gram7_run0Rows.map Grid.ofRows
private theorem box12129_14_gram7_run0_eq : (box12129_14_gram1_right.bind (run row12129Orientation.signs 3 0x432042a34031)) = box12129_14_gram7_run0 := by decide +kernel

private theorem box12129_14_gram7_run : box12129_14_gram1_right.bind (run row12129Orientation.signs 3 0x432042a34031) = box12129_14_gram7_run0 :=
  box12129_14_gram7_run0_eq

def box12129_14_gram7 : Tree 12 := .close 3 0x432042a34031
private theorem box12129_14_gram7_checked : box12129_14_gram7.checkToFrom row12129Orientation.signs (fun _ => false) box12129_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box12129_14_gram7_run (by decide +kernel)

def box12129_14_gram1 : Tree 12 := .split 2 0x63a743a7 3 4 (80388609132414) box12129_14_gram2 box12129_14_gram7
private theorem box12129_14_gram1_checked : box12129_14_gram1.checkToFrom row12129Orientation.signs (fun _ => false) box12129_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box12129_14_gram1_run box12129_14_gram1_left_eq box12129_14_gram1_right_eq box12129_14_gram2_checked box12129_14_gram7_checked

private theorem box12129_14_gram8_run : box12129_14_gram0_right.bind (run row12129Orientation.signs 0 0x0) = box12129_14_gram0_right :=
  run_from_zero row12129Orientation.signs 0 box12129_14_gram0_right

private def box12129_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_14_gram0_right 0 0 3 4 (115280204358797) false).map Grid.toRows)
private def box12129_14_gram8_left : Option (Grid 12) := box12129_14_gram8_leftRows.map Grid.ofRows
private theorem box12129_14_gram8_left_eq : splitChild? row12129Orientation.signs box12129_14_gram0_right 0 0 3 4 (115280204358797) false = box12129_14_gram8_left := by decide +kernel

private def box12129_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_14_gram0_right 0 0 3 4 (115280204358797) true).map Grid.toRows)
private def box12129_14_gram8_right : Option (Grid 12) := box12129_14_gram8_rightRows.map Grid.ofRows
private theorem box12129_14_gram8_right_eq : splitChild? row12129Orientation.signs box12129_14_gram0_right 0 0 3 4 (115280204358797) true = box12129_14_gram8_right := by decide +kernel

private theorem box12129_14_gram9_run : box12129_14_gram8_left.bind (run row12129Orientation.signs 0 0x0) = box12129_14_gram8_left :=
  run_from_zero row12129Orientation.signs 0 box12129_14_gram8_left

private def box12129_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_14_gram8_left 0 0 3 10 (-73916127129659) false).map Grid.toRows)
private def box12129_14_gram9_left : Option (Grid 12) := box12129_14_gram9_leftRows.map Grid.ofRows
private theorem box12129_14_gram9_left_eq : splitChild? row12129Orientation.signs box12129_14_gram8_left 0 0 3 10 (-73916127129659) false = box12129_14_gram9_left := by decide +kernel

private def box12129_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_14_gram8_left 0 0 3 10 (-73916127129659) true).map Grid.toRows)
private def box12129_14_gram9_right : Option (Grid 12) := box12129_14_gram9_rightRows.map Grid.ofRows
private theorem box12129_14_gram9_right_eq : splitChild? row12129Orientation.signs box12129_14_gram8_left 0 0 3 10 (-73916127129659) true = box12129_14_gram9_right := by decide +kernel

private theorem box12129_14_gram10_run : box12129_14_gram9_left.bind (run row12129Orientation.signs 0 0x0) = box12129_14_gram9_left :=
  run_from_zero row12129Orientation.signs 0 box12129_14_gram9_left

private def box12129_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_14_gram9_left 0 0 3 4 (72029283308753) false).map Grid.toRows)
private def box12129_14_gram10_left : Option (Grid 12) := box12129_14_gram10_leftRows.map Grid.ofRows
private theorem box12129_14_gram10_left_eq : splitChild? row12129Orientation.signs box12129_14_gram9_left 0 0 3 4 (72029283308753) false = box12129_14_gram10_left := by decide +kernel

private def box12129_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_14_gram9_left 0 0 3 4 (72029283308753) true).map Grid.toRows)
private def box12129_14_gram10_right : Option (Grid 12) := box12129_14_gram10_rightRows.map Grid.ofRows
private theorem box12129_14_gram10_right_eq : splitChild? row12129Orientation.signs box12129_14_gram9_left 0 0 3 4 (72029283308753) true = box12129_14_gram10_right := by decide +kernel

private def box12129_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_14_gram10_left.bind (run row12129Orientation.signs 15 0x307440737043403174304310407370434031431040737063604363744031))).map Grid.toRows)
private def box12129_14_gram11_run0 : Option (Grid 12) := box12129_14_gram11_run0Rows.map Grid.ofRows
private theorem box12129_14_gram11_run0_eq : (box12129_14_gram10_left.bind (run row12129Orientation.signs 15 0x307440737043403174304310407370434031431040737063604363744031)) = box12129_14_gram11_run0 := by decide +kernel

private theorem box12129_14_gram11_run : box12129_14_gram10_left.bind (run row12129Orientation.signs 15 0x307440737043403174304310407370434031431040737063604363744031) = box12129_14_gram11_run0 :=
  box12129_14_gram11_run0_eq

def box12129_14_gram11 : Tree 12 := .close 15 0x307440737043403174304310407370434031431040737063604363744031
private theorem box12129_14_gram11_checked : box12129_14_gram11.checkToFrom row12129Orientation.signs (fun _ => false) box12129_14_gram10_left = true :=
  Tree.checkToFrom_close_eq box12129_14_gram11_run (by decide +kernel)

private def box12129_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_14_gram10_right.bind (run row12129Orientation.signs 10 0x3062634260424231421021303240214042104031))).map Grid.toRows)
private def box12129_14_gram12_run0 : Option (Grid 12) := box12129_14_gram12_run0Rows.map Grid.ofRows
private theorem box12129_14_gram12_run0_eq : (box12129_14_gram10_right.bind (run row12129Orientation.signs 10 0x3062634260424231421021303240214042104031)) = box12129_14_gram12_run0 := by decide +kernel

private theorem box12129_14_gram12_run : box12129_14_gram10_right.bind (run row12129Orientation.signs 10 0x3062634260424231421021303240214042104031) = box12129_14_gram12_run0 :=
  box12129_14_gram12_run0_eq

def box12129_14_gram12 : Tree 12 := .close 10 0x3062634260424231421021303240214042104031
private theorem box12129_14_gram12_checked : box12129_14_gram12.checkToFrom row12129Orientation.signs (fun _ => false) box12129_14_gram10_right = true :=
  Tree.checkToFrom_close_eq box12129_14_gram12_run (by decide +kernel)

def box12129_14_gram10 : Tree 12 := .split 0 0x0 3 4 (72029283308753) box12129_14_gram11 box12129_14_gram12
private theorem box12129_14_gram10_checked : box12129_14_gram10.checkToFrom row12129Orientation.signs (fun _ => false) box12129_14_gram9_left = true :=
  Tree.checkToFrom_split_eq box12129_14_gram10_run box12129_14_gram10_left_eq box12129_14_gram10_right_eq box12129_14_gram11_checked box12129_14_gram12_checked

private theorem box12129_14_gram13_run : box12129_14_gram9_right.bind (run row12129Orientation.signs 0 0x0) = box12129_14_gram9_right :=
  run_from_zero row12129Orientation.signs 0 box12129_14_gram9_right

private def box12129_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_14_gram9_right 0 0 3 4 (72029283308753) false).map Grid.toRows)
private def box12129_14_gram13_left : Option (Grid 12) := box12129_14_gram13_leftRows.map Grid.ofRows
private theorem box12129_14_gram13_left_eq : splitChild? row12129Orientation.signs box12129_14_gram9_right 0 0 3 4 (72029283308753) false = box12129_14_gram13_left := by decide +kernel

private def box12129_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12129Orientation.signs box12129_14_gram9_right 0 0 3 4 (72029283308753) true).map Grid.toRows)
private def box12129_14_gram13_right : Option (Grid 12) := box12129_14_gram13_rightRows.map Grid.ofRows
private theorem box12129_14_gram13_right_eq : splitChild? row12129Orientation.signs box12129_14_gram9_right 0 0 3 4 (72029283308753) true = box12129_14_gram13_right := by decide +kernel

private def box12129_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_14_gram13_left.bind (run row12129Orientation.signs 30 0x206442a3a263a643a241324121304310321064a921a4637442a34073a263a643704140313240431064a942a9a296407342637063a643604363744031))).map Grid.toRows)
private def box12129_14_gram14_run0 : Option (Grid 12) := box12129_14_gram14_run0Rows.map Grid.ofRows
private theorem box12129_14_gram14_run0_eq : (box12129_14_gram13_left.bind (run row12129Orientation.signs 30 0x206442a3a263a643a241324121304310321064a921a4637442a34073a263a643704140313240431064a942a9a296407342637063a643604363744031)) = box12129_14_gram14_run0 := by decide +kernel

private theorem box12129_14_gram14_run : box12129_14_gram13_left.bind (run row12129Orientation.signs 30 0x206442a3a263a643a241324121304310321064a921a4637442a34073a263a643704140313240431064a942a9a296407342637063a643604363744031) = box12129_14_gram14_run0 :=
  box12129_14_gram14_run0_eq

def box12129_14_gram14 : Tree 12 := .close 30 0x206442a3a263a643a241324121304310321064a921a4637442a34073a263a643704140313240431064a942a9a296407342637063a643604363744031
private theorem box12129_14_gram14_checked : box12129_14_gram14.checkToFrom row12129Orientation.signs (fun _ => false) box12129_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box12129_14_gram14_run (by decide +kernel)

private def box12129_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_14_gram13_right.bind (run row12129Orientation.signs 10 0x3062634260424231421021303240214042104031))).map Grid.toRows)
private def box12129_14_gram15_run0 : Option (Grid 12) := box12129_14_gram15_run0Rows.map Grid.ofRows
private theorem box12129_14_gram15_run0_eq : (box12129_14_gram13_right.bind (run row12129Orientation.signs 10 0x3062634260424231421021303240214042104031)) = box12129_14_gram15_run0 := by decide +kernel

private theorem box12129_14_gram15_run : box12129_14_gram13_right.bind (run row12129Orientation.signs 10 0x3062634260424231421021303240214042104031) = box12129_14_gram15_run0 :=
  box12129_14_gram15_run0_eq

def box12129_14_gram15 : Tree 12 := .close 10 0x3062634260424231421021303240214042104031
private theorem box12129_14_gram15_checked : box12129_14_gram15.checkToFrom row12129Orientation.signs (fun _ => false) box12129_14_gram13_right = true :=
  Tree.checkToFrom_close_eq box12129_14_gram15_run (by decide +kernel)

def box12129_14_gram13 : Tree 12 := .split 0 0x0 3 4 (72029283308753) box12129_14_gram14 box12129_14_gram15
private theorem box12129_14_gram13_checked : box12129_14_gram13.checkToFrom row12129Orientation.signs (fun _ => false) box12129_14_gram9_right = true :=
  Tree.checkToFrom_split_eq box12129_14_gram13_run box12129_14_gram13_left_eq box12129_14_gram13_right_eq box12129_14_gram14_checked box12129_14_gram15_checked

def box12129_14_gram9 : Tree 12 := .split 0 0x0 3 10 (-73916127129659) box12129_14_gram10 box12129_14_gram13
private theorem box12129_14_gram9_checked : box12129_14_gram9.checkToFrom row12129Orientation.signs (fun _ => false) box12129_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box12129_14_gram9_run box12129_14_gram9_left_eq box12129_14_gram9_right_eq box12129_14_gram10_checked box12129_14_gram13_checked

private def box12129_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12129_14_gram8_right.bind (run row12129Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12129_14_gram16_run0 : Option (Grid 12) := box12129_14_gram16_run0Rows.map Grid.ofRows
private theorem box12129_14_gram16_run0_eq : (box12129_14_gram8_right.bind (run row12129Orientation.signs 1 0x3041)) = box12129_14_gram16_run0 := by decide +kernel

private theorem box12129_14_gram16_run : box12129_14_gram8_right.bind (run row12129Orientation.signs 1 0x3041) = box12129_14_gram16_run0 :=
  box12129_14_gram16_run0_eq

def box12129_14_gram16 : Tree 12 := .close 1 0x3041
private theorem box12129_14_gram16_checked : box12129_14_gram16.checkToFrom row12129Orientation.signs (fun _ => false) box12129_14_gram8_right = true :=
  Tree.checkToFrom_close_eq box12129_14_gram16_run (by decide +kernel)

def box12129_14_gram8 : Tree 12 := .split 0 0x0 3 4 (115280204358797) box12129_14_gram9 box12129_14_gram16
private theorem box12129_14_gram8_checked : box12129_14_gram8.checkToFrom row12129Orientation.signs (fun _ => false) box12129_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box12129_14_gram8_run box12129_14_gram8_left_eq box12129_14_gram8_right_eq box12129_14_gram9_checked box12129_14_gram16_checked

def box12129_14_gram0 : Tree 12 := .split 10 0xa1942130321091a4a1942130321091a463b74296 3 10 (-119053892000608) box12129_14_gram1 box12129_14_gram8
private theorem box12129_14_gram0_checked : box12129_14_gram0.checkToFrom row12129Orientation.signs (fun _ => false) box12129_14_start = true :=
  Tree.checkToFrom_split_eq box12129_14_gram0_run box12129_14_gram0_left_eq box12129_14_gram0_right_eq box12129_14_gram1_checked box12129_14_gram8_checked

def box12129_14 : CoherenceTree 12 := .box box12129_14_gram0

theorem box12129_14_checked : box12129_14.withAngles row12129Pattern row12129Orientation.signs row12129Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12129Pattern) (s := row12129Orientation.signs) (cuts := row12129Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box12129_14_gram0)
    box12129_14_start_eq box12129_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
