module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13302Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13302Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13302 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13302_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13302Pattern row13302Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box13302_5_start : Option (Grid 12) := box13302_5_startRows.map Grid.ofRows
private theorem box13302_5_start_eq : (some (angleStart row13302Pattern row13302Cuts (205635062673177, 206004498580110))) = box13302_5_start := by decide +kernel

private def box13302_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_5_start.bind (run row13302Orientation.signs 11 0x6052213032105062605221303210428561a450626052))).map Grid.toRows)
private def box13302_5_gram0_run0 : Option (Grid 12) := box13302_5_gram0_run0Rows.map Grid.ofRows
private theorem box13302_5_gram0_run0_eq : (box13302_5_start.bind (run row13302Orientation.signs 11 0x6052213032105062605221303210428561a450626052)) = box13302_5_gram0_run0 := by decide +kernel

private theorem box13302_5_gram0_run : box13302_5_start.bind (run row13302Orientation.signs 11 0x6052213032105062605221303210428561a450626052) = box13302_5_gram0_run0 :=
  box13302_5_gram0_run0_eq

private def box13302_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_5_gram0_run0 0 0 3 10 (-112494026408898) false).map Grid.toRows)
private def box13302_5_gram0_left : Option (Grid 12) := box13302_5_gram0_leftRows.map Grid.ofRows
private theorem box13302_5_gram0_left_eq : splitChild? row13302Orientation.signs box13302_5_gram0_run0 0 0 3 10 (-112494026408898) false = box13302_5_gram0_left := by decide +kernel

private def box13302_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_5_gram0_run0 0 0 3 10 (-112494026408898) true).map Grid.toRows)
private def box13302_5_gram0_right : Option (Grid 12) := box13302_5_gram0_rightRows.map Grid.ofRows
private theorem box13302_5_gram0_right_eq : splitChild? row13302Orientation.signs box13302_5_gram0_run0 0 0 3 10 (-112494026408898) true = box13302_5_gram0_right := by decide +kernel

private def box13302_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_5_gram0_left.bind (run row13302Orientation.signs 8 0x84a9a8b3b3a7a39443a5ba43a54343a1))).map Grid.toRows)
private def box13302_5_gram1_run0 : Option (Grid 12) := box13302_5_gram1_run0Rows.map Grid.ofRows
private theorem box13302_5_gram1_run0_eq : (box13302_5_gram0_left.bind (run row13302Orientation.signs 8 0x84a9a8b3b3a7a39443a5ba43a54343a1)) = box13302_5_gram1_run0 := by decide +kernel

private theorem box13302_5_gram1_run : box13302_5_gram0_left.bind (run row13302Orientation.signs 8 0x84a9a8b3b3a7a39443a5ba43a54343a1) = box13302_5_gram1_run0 :=
  box13302_5_gram1_run0_eq

private def box13302_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_5_gram1_run0 0 0 3 4 (70371689695298) false).map Grid.toRows)
private def box13302_5_gram1_left : Option (Grid 12) := box13302_5_gram1_leftRows.map Grid.ofRows
private theorem box13302_5_gram1_left_eq : splitChild? row13302Orientation.signs box13302_5_gram1_run0 0 0 3 4 (70371689695298) false = box13302_5_gram1_left := by decide +kernel

private def box13302_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_5_gram1_run0 0 0 3 4 (70371689695298) true).map Grid.toRows)
private def box13302_5_gram1_right : Option (Grid 12) := box13302_5_gram1_rightRows.map Grid.ofRows
private theorem box13302_5_gram1_right_eq : splitChild? row13302Orientation.signs box13302_5_gram1_run0 0 0 3 4 (70371689695298) true = box13302_5_gram1_right := by decide +kernel

private def box13302_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_5_gram1_left.bind (run row13302Orientation.signs 22 0x6082806260528631603163808640634061306084506260526380864084a9a8b35062b3a763a4a39460844031))).map Grid.toRows)
private def box13302_5_gram2_run0 : Option (Grid 12) := box13302_5_gram2_run0Rows.map Grid.ofRows
private theorem box13302_5_gram2_run0_eq : (box13302_5_gram1_left.bind (run row13302Orientation.signs 22 0x6082806260528631603163808640634061306084506260526380864084a9a8b35062b3a763a4a39460844031)) = box13302_5_gram2_run0 := by decide +kernel

private theorem box13302_5_gram2_run : box13302_5_gram1_left.bind (run row13302Orientation.signs 22 0x6082806260528631603163808640634061306084506260526380864084a9a8b35062b3a763a4a39460844031) = box13302_5_gram2_run0 :=
  box13302_5_gram2_run0_eq

def box13302_5_gram2 : Tree 12 := .close 22 0x6082806260528631603163808640634061306084506260526380864084a9a8b35062b3a763a4a39460844031
private theorem box13302_5_gram2_checked : box13302_5_gram2.checkToFrom row13302Orientation.signs (fun _ => false) box13302_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box13302_5_gram2_run (by decide +kernel)

private def box13302_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_5_gram1_right.bind (run row13302Orientation.signs 5 0x408686a4a89484a34031))).map Grid.toRows)
private def box13302_5_gram3_run0 : Option (Grid 12) := box13302_5_gram3_run0Rows.map Grid.ofRows
private theorem box13302_5_gram3_run0_eq : (box13302_5_gram1_right.bind (run row13302Orientation.signs 5 0x408686a4a89484a34031)) = box13302_5_gram3_run0 := by decide +kernel

private theorem box13302_5_gram3_run : box13302_5_gram1_right.bind (run row13302Orientation.signs 5 0x408686a4a89484a34031) = box13302_5_gram3_run0 :=
  box13302_5_gram3_run0_eq

def box13302_5_gram3 : Tree 12 := .close 5 0x408686a4a89484a34031
private theorem box13302_5_gram3_checked : box13302_5_gram3.checkToFrom row13302Orientation.signs (fun _ => false) box13302_5_gram1_right = true :=
  Tree.checkToFrom_close_eq box13302_5_gram3_run (by decide +kernel)

def box13302_5_gram1 : Tree 12 := .split 8 0x84a9a8b3b3a7a39443a5ba43a54343a1 3 4 (70371689695298) box13302_5_gram2 box13302_5_gram3
private theorem box13302_5_gram1_checked : box13302_5_gram1.checkToFrom row13302Orientation.signs (fun _ => false) box13302_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box13302_5_gram1_run box13302_5_gram1_left_eq box13302_5_gram1_right_eq box13302_5_gram2_checked box13302_5_gram3_checked

private theorem box13302_5_gram4_run : box13302_5_gram0_right.bind (run row13302Orientation.signs 0 0x0) = box13302_5_gram0_right :=
  run_from_zero row13302Orientation.signs 0 box13302_5_gram0_right

private def box13302_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_5_gram0_right 0 0 3 4 (105616240065913) false).map Grid.toRows)
private def box13302_5_gram4_left : Option (Grid 12) := box13302_5_gram4_leftRows.map Grid.ofRows
private theorem box13302_5_gram4_left_eq : splitChild? row13302Orientation.signs box13302_5_gram0_right 0 0 3 4 (105616240065913) false = box13302_5_gram4_left := by decide +kernel

private def box13302_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_5_gram0_right 0 0 3 4 (105616240065913) true).map Grid.toRows)
private def box13302_5_gram4_right : Option (Grid 12) := box13302_5_gram4_rightRows.map Grid.ofRows
private theorem box13302_5_gram4_right_eq : splitChild? row13302Orientation.signs box13302_5_gram0_right 0 0 3 4 (105616240065913) true = box13302_5_gram4_right := by decide +kernel

private theorem box13302_5_gram5_run : box13302_5_gram4_left.bind (run row13302Orientation.signs 0 0x0) = box13302_5_gram4_left :=
  run_from_zero row13302Orientation.signs 0 box13302_5_gram4_left

private def box13302_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_5_gram4_left 0 0 3 10 (-65738790323292) false).map Grid.toRows)
private def box13302_5_gram5_left : Option (Grid 12) := box13302_5_gram5_leftRows.map Grid.ofRows
private theorem box13302_5_gram5_left_eq : splitChild? row13302Orientation.signs box13302_5_gram4_left 0 0 3 10 (-65738790323292) false = box13302_5_gram5_left := by decide +kernel

private def box13302_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_5_gram4_left 0 0 3 10 (-65738790323292) true).map Grid.toRows)
private def box13302_5_gram5_right : Option (Grid 12) := box13302_5_gram5_rightRows.map Grid.ofRows
private theorem box13302_5_gram5_right_eq : splitChild? row13302Orientation.signs box13302_5_gram4_left 0 0 3 10 (-65738790323292) true = box13302_5_gram5_right := by decide +kernel

private def box13302_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_5_gram5_left.bind (run row13302Orientation.signs 3 0x84a9a083a831))).map Grid.toRows)
private def box13302_5_gram6_run0 : Option (Grid 12) := box13302_5_gram6_run0Rows.map Grid.ofRows
private theorem box13302_5_gram6_run0_eq : (box13302_5_gram5_left.bind (run row13302Orientation.signs 3 0x84a9a083a831)) = box13302_5_gram6_run0 := by decide +kernel

private theorem box13302_5_gram6_run : box13302_5_gram5_left.bind (run row13302Orientation.signs 3 0x84a9a083a831) = box13302_5_gram6_run0 :=
  box13302_5_gram6_run0_eq

private def box13302_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_5_gram6_run0 0 0 3 4 (62299897151799) false).map Grid.toRows)
private def box13302_5_gram6_left : Option (Grid 12) := box13302_5_gram6_leftRows.map Grid.ofRows
private theorem box13302_5_gram6_left_eq : splitChild? row13302Orientation.signs box13302_5_gram6_run0 0 0 3 4 (62299897151799) false = box13302_5_gram6_left := by decide +kernel

private def box13302_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_5_gram6_run0 0 0 3 4 (62299897151799) true).map Grid.toRows)
private def box13302_5_gram6_right : Option (Grid 12) := box13302_5_gram6_rightRows.map Grid.ofRows
private theorem box13302_5_gram6_right_eq : splitChild? row13302Orientation.signs box13302_5_gram6_run0 0 0 3 4 (62299897151799) true = box13302_5_gram6_right := by decide +kernel

private def box13302_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_5_gram6_left.bind (run row13302Orientation.signs 5 0x6380864063a4a5434031))).map Grid.toRows)
private def box13302_5_gram7_run0 : Option (Grid 12) := box13302_5_gram7_run0Rows.map Grid.ofRows
private theorem box13302_5_gram7_run0_eq : (box13302_5_gram6_left.bind (run row13302Orientation.signs 5 0x6380864063a4a5434031)) = box13302_5_gram7_run0 := by decide +kernel

private theorem box13302_5_gram7_run : box13302_5_gram6_left.bind (run row13302Orientation.signs 5 0x6380864063a4a5434031) = box13302_5_gram7_run0 :=
  box13302_5_gram7_run0_eq

private def box13302_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_5_gram7_run0 0 0 3 10 (-89116408366095) false).map Grid.toRows)
private def box13302_5_gram7_left : Option (Grid 12) := box13302_5_gram7_leftRows.map Grid.ofRows
private theorem box13302_5_gram7_left_eq : splitChild? row13302Orientation.signs box13302_5_gram7_run0 0 0 3 10 (-89116408366095) false = box13302_5_gram7_left := by decide +kernel

private def box13302_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_5_gram7_run0 0 0 3 10 (-89116408366095) true).map Grid.toRows)
private def box13302_5_gram7_right : Option (Grid 12) := box13302_5_gram7_rightRows.map Grid.ofRows
private theorem box13302_5_gram7_right_eq : splitChild? row13302Orientation.signs box13302_5_gram7_run0 0 0 3 10 (-89116408366095) true = box13302_5_gram7_right := by decide +kernel

private def box13302_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_5_gram7_left.bind (run row13302Orientation.signs 12 0x60526031634061305062603163a0613060a3a03163a4a083))).map Grid.toRows)
private def box13302_5_gram8_run0 : Option (Grid 12) := box13302_5_gram8_run0Rows.map Grid.ofRows
private theorem box13302_5_gram8_run0_eq : (box13302_5_gram7_left.bind (run row13302Orientation.signs 12 0x60526031634061305062603163a0613060a3a03163a4a083)) = box13302_5_gram8_run0 := by decide +kernel

private theorem box13302_5_gram8_run : box13302_5_gram7_left.bind (run row13302Orientation.signs 12 0x60526031634061305062603163a0613060a3a03163a4a083) = box13302_5_gram8_run0 :=
  box13302_5_gram8_run0_eq

def box13302_5_gram8 : Tree 12 := .close 12 0x60526031634061305062603163a0613060a3a03163a4a083
private theorem box13302_5_gram8_checked : box13302_5_gram8.checkToFrom row13302Orientation.signs (fun _ => false) box13302_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box13302_5_gram8_run (by decide +kernel)

private def box13302_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_5_gram7_right.bind (run row13302Orientation.signs 17 0x3160613063106085506260526130862050a66043a562605263a0a23050a660a3a031))).map Grid.toRows)
private def box13302_5_gram9_run0 : Option (Grid 12) := box13302_5_gram9_run0Rows.map Grid.ofRows
private theorem box13302_5_gram9_run0_eq : (box13302_5_gram7_right.bind (run row13302Orientation.signs 17 0x3160613063106085506260526130862050a66043a562605263a0a23050a660a3a031)) = box13302_5_gram9_run0 := by decide +kernel

private theorem box13302_5_gram9_run : box13302_5_gram7_right.bind (run row13302Orientation.signs 17 0x3160613063106085506260526130862050a66043a562605263a0a23050a660a3a031) = box13302_5_gram9_run0 :=
  box13302_5_gram9_run0_eq

def box13302_5_gram9 : Tree 12 := .close 17 0x3160613063106085506260526130862050a66043a562605263a0a23050a660a3a031
private theorem box13302_5_gram9_checked : box13302_5_gram9.checkToFrom row13302Orientation.signs (fun _ => false) box13302_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box13302_5_gram9_run (by decide +kernel)

def box13302_5_gram7 : Tree 12 := .split 5 0x6380864063a4a5434031 3 10 (-89116408366095) box13302_5_gram8 box13302_5_gram9
private theorem box13302_5_gram7_checked : box13302_5_gram7.checkToFrom row13302Orientation.signs (fun _ => false) box13302_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box13302_5_gram7_run box13302_5_gram7_left_eq box13302_5_gram7_right_eq box13302_5_gram8_checked box13302_5_gram9_checked

private def box13302_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_5_gram6_right.bind (run row13302Orientation.signs 8 0x8362864063403240421063a460844031))).map Grid.toRows)
private def box13302_5_gram10_run0 : Option (Grid 12) := box13302_5_gram10_run0Rows.map Grid.ofRows
private theorem box13302_5_gram10_run0_eq : (box13302_5_gram6_right.bind (run row13302Orientation.signs 8 0x8362864063403240421063a460844031)) = box13302_5_gram10_run0 := by decide +kernel

private theorem box13302_5_gram10_run : box13302_5_gram6_right.bind (run row13302Orientation.signs 8 0x8362864063403240421063a460844031) = box13302_5_gram10_run0 :=
  box13302_5_gram10_run0_eq

def box13302_5_gram10 : Tree 12 := .close 8 0x8362864063403240421063a460844031
private theorem box13302_5_gram10_checked : box13302_5_gram10.checkToFrom row13302Orientation.signs (fun _ => false) box13302_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box13302_5_gram10_run (by decide +kernel)

def box13302_5_gram6 : Tree 12 := .split 3 0x84a9a083a831 3 4 (62299897151799) box13302_5_gram7 box13302_5_gram10
private theorem box13302_5_gram6_checked : box13302_5_gram6.checkToFrom row13302Orientation.signs (fun _ => false) box13302_5_gram5_left = true :=
  Tree.checkToFrom_split_eq box13302_5_gram6_run box13302_5_gram6_left_eq box13302_5_gram6_right_eq box13302_5_gram7_checked box13302_5_gram10_checked

private theorem box13302_5_gram11_run : box13302_5_gram5_right.bind (run row13302Orientation.signs 0 0x0) = box13302_5_gram5_right :=
  run_from_zero row13302Orientation.signs 0 box13302_5_gram5_right

private def box13302_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_5_gram5_right 0 0 3 4 (62299897151799) false).map Grid.toRows)
private def box13302_5_gram11_left : Option (Grid 12) := box13302_5_gram11_leftRows.map Grid.ofRows
private theorem box13302_5_gram11_left_eq : splitChild? row13302Orientation.signs box13302_5_gram5_right 0 0 3 4 (62299897151799) false = box13302_5_gram11_left := by decide +kernel

private def box13302_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_5_gram5_right 0 0 3 4 (62299897151799) true).map Grid.toRows)
private def box13302_5_gram11_right : Option (Grid 12) := box13302_5_gram11_rightRows.map Grid.ofRows
private theorem box13302_5_gram11_right_eq : splitChild? row13302Orientation.signs box13302_5_gram5_right 0 0 3 4 (62299897151799) true = box13302_5_gram11_right := by decide +kernel

private def box13302_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_5_gram11_left.bind (run row13302Orientation.signs 3 0x63a4a0414031))).map Grid.toRows)
private def box13302_5_gram12_run0 : Option (Grid 12) := box13302_5_gram12_run0Rows.map Grid.ofRows
private theorem box13302_5_gram12_run0_eq : (box13302_5_gram11_left.bind (run row13302Orientation.signs 3 0x63a4a0414031)) = box13302_5_gram12_run0 := by decide +kernel

private theorem box13302_5_gram12_run : box13302_5_gram11_left.bind (run row13302Orientation.signs 3 0x63a4a0414031) = box13302_5_gram12_run0 :=
  box13302_5_gram12_run0_eq

private def box13302_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_5_gram12_run0 0 0 3 10 (-42361172280489) false).map Grid.toRows)
private def box13302_5_gram12_left : Option (Grid 12) := box13302_5_gram12_leftRows.map Grid.ofRows
private theorem box13302_5_gram12_left_eq : splitChild? row13302Orientation.signs box13302_5_gram12_run0 0 0 3 10 (-42361172280489) false = box13302_5_gram12_left := by decide +kernel

private def box13302_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_5_gram12_run0 0 0 3 10 (-42361172280489) true).map Grid.toRows)
private def box13302_5_gram12_right : Option (Grid 12) := box13302_5_gram12_rightRows.map Grid.ofRows
private theorem box13302_5_gram12_right_eq : splitChild? row13302Orientation.signs box13302_5_gram12_run0 0 0 3 10 (-42361172280489) true = box13302_5_gram12_right := by decide +kernel

private def box13302_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_5_gram12_left.bind (run row13302Orientation.signs 32 0x219492a342a3928332a1a261a23021306120321092a66085a26596a321a36043a5625062605232a08640634050a6a2656043a56263a0a2309143a03193a463a4a083))).map Grid.toRows)
private def box13302_5_gram13_run0 : Option (Grid 12) := box13302_5_gram13_run0Rows.map Grid.ofRows
private theorem box13302_5_gram13_run0_eq : (box13302_5_gram12_left.bind (run row13302Orientation.signs 32 0x219492a342a3928332a1a261a23021306120321092a66085a26596a321a36043a5625062605232a08640634050a6a2656043a56263a0a2309143a03193a463a4a083)) = box13302_5_gram13_run0 := by decide +kernel

private def box13302_5_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_5_gram13_run0.bind (run row13302Orientation.signs 1 0x2194))).map Grid.toRows)
private def box13302_5_gram13_run32 : Option (Grid 12) := box13302_5_gram13_run32Rows.map Grid.ofRows
private theorem box13302_5_gram13_run32_eq : (box13302_5_gram13_run0.bind (run row13302Orientation.signs 1 0x2194)) = box13302_5_gram13_run32 := by decide +kernel

private theorem box13302_5_gram13_run : box13302_5_gram12_left.bind (run row13302Orientation.signs 33 0x219492a342a3928332a1a261a23021306120321092a66085a26596a321a36043a5625062605232a08640634050a6a2656043a56263a0a2309143a03193a463a4a083) = box13302_5_gram13_run32 :=
  run_from_eq row13302Orientation.signs 32 1 0x219492a342a3928332a1a261a23021306120321092a66085a26596a321a36043a5625062605232a08640634050a6a2656043a56263a0a2309143a03193a463a4a083 box13302_5_gram13_run0_eq (box13302_5_gram13_run32_eq)

def box13302_5_gram13 : Tree 12 := .close 33 0x219492a342a3928332a1a261a23021306120321092a66085a26596a321a36043a5625062605232a08640634050a6a2656043a56263a0a2309143a03193a463a4a083
private theorem box13302_5_gram13_checked : box13302_5_gram13.checkToFrom row13302Orientation.signs (fun _ => false) box13302_5_gram12_left = true :=
  Tree.checkToFrom_close_eq box13302_5_gram13_run (by decide +kernel)

private def box13302_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_5_gram12_right.bind (run row13302Orientation.signs 19 0xa261a231213061203210a26521a36043a562605232a050a6a26540a3a56263a0a230a043a031))).map Grid.toRows)
private def box13302_5_gram14_run0 : Option (Grid 12) := box13302_5_gram14_run0Rows.map Grid.ofRows
private theorem box13302_5_gram14_run0_eq : (box13302_5_gram12_right.bind (run row13302Orientation.signs 19 0xa261a231213061203210a26521a36043a562605232a050a6a26540a3a56263a0a230a043a031)) = box13302_5_gram14_run0 := by decide +kernel

private theorem box13302_5_gram14_run : box13302_5_gram12_right.bind (run row13302Orientation.signs 19 0xa261a231213061203210a26521a36043a562605232a050a6a26540a3a56263a0a230a043a031) = box13302_5_gram14_run0 :=
  box13302_5_gram14_run0_eq

def box13302_5_gram14 : Tree 12 := .close 19 0xa261a231213061203210a26521a36043a562605232a050a6a26540a3a56263a0a230a043a031
private theorem box13302_5_gram14_checked : box13302_5_gram14.checkToFrom row13302Orientation.signs (fun _ => false) box13302_5_gram12_right = true :=
  Tree.checkToFrom_close_eq box13302_5_gram14_run (by decide +kernel)

def box13302_5_gram12 : Tree 12 := .split 3 0x63a4a0414031 3 10 (-42361172280489) box13302_5_gram13 box13302_5_gram14
private theorem box13302_5_gram12_checked : box13302_5_gram12.checkToFrom row13302Orientation.signs (fun _ => false) box13302_5_gram11_left = true :=
  Tree.checkToFrom_split_eq box13302_5_gram12_run box13302_5_gram12_left_eq box13302_5_gram12_right_eq box13302_5_gram13_checked box13302_5_gram14_checked

private def box13302_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_5_gram11_right.bind (run row13302Orientation.signs 10 0x32414280213084a94285a8943240842042104031))).map Grid.toRows)
private def box13302_5_gram15_run0 : Option (Grid 12) := box13302_5_gram15_run0Rows.map Grid.ofRows
private theorem box13302_5_gram15_run0_eq : (box13302_5_gram11_right.bind (run row13302Orientation.signs 10 0x32414280213084a94285a8943240842042104031)) = box13302_5_gram15_run0 := by decide +kernel

private theorem box13302_5_gram15_run : box13302_5_gram11_right.bind (run row13302Orientation.signs 10 0x32414280213084a94285a8943240842042104031) = box13302_5_gram15_run0 :=
  box13302_5_gram15_run0_eq

def box13302_5_gram15 : Tree 12 := .close 10 0x32414280213084a94285a8943240842042104031
private theorem box13302_5_gram15_checked : box13302_5_gram15.checkToFrom row13302Orientation.signs (fun _ => false) box13302_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box13302_5_gram15_run (by decide +kernel)

def box13302_5_gram11 : Tree 12 := .split 0 0x0 3 4 (62299897151799) box13302_5_gram12 box13302_5_gram15
private theorem box13302_5_gram11_checked : box13302_5_gram11.checkToFrom row13302Orientation.signs (fun _ => false) box13302_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box13302_5_gram11_run box13302_5_gram11_left_eq box13302_5_gram11_right_eq box13302_5_gram12_checked box13302_5_gram15_checked

def box13302_5_gram5 : Tree 12 := .split 0 0x0 3 10 (-65738790323292) box13302_5_gram6 box13302_5_gram11
private theorem box13302_5_gram5_checked : box13302_5_gram5.checkToFrom row13302Orientation.signs (fun _ => false) box13302_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box13302_5_gram5_run box13302_5_gram5_left_eq box13302_5_gram5_right_eq box13302_5_gram6_checked box13302_5_gram11_checked

private def box13302_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_5_gram4_right.bind (run row13302Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13302_5_gram16_run0 : Option (Grid 12) := box13302_5_gram16_run0Rows.map Grid.ofRows
private theorem box13302_5_gram16_run0_eq : (box13302_5_gram4_right.bind (run row13302Orientation.signs 1 0x3041)) = box13302_5_gram16_run0 := by decide +kernel

private theorem box13302_5_gram16_run : box13302_5_gram4_right.bind (run row13302Orientation.signs 1 0x3041) = box13302_5_gram16_run0 :=
  box13302_5_gram16_run0_eq

def box13302_5_gram16 : Tree 12 := .close 1 0x3041
private theorem box13302_5_gram16_checked : box13302_5_gram16.checkToFrom row13302Orientation.signs (fun _ => false) box13302_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box13302_5_gram16_run (by decide +kernel)

def box13302_5_gram4 : Tree 12 := .split 0 0x0 3 4 (105616240065913) box13302_5_gram5 box13302_5_gram16
private theorem box13302_5_gram4_checked : box13302_5_gram4.checkToFrom row13302Orientation.signs (fun _ => false) box13302_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box13302_5_gram4_run box13302_5_gram4_left_eq box13302_5_gram4_right_eq box13302_5_gram5_checked box13302_5_gram16_checked

def box13302_5_gram0 : Tree 12 := .split 11 0x6052213032105062605221303210428561a450626052 3 10 (-112494026408898) box13302_5_gram1 box13302_5_gram4
private theorem box13302_5_gram0_checked : box13302_5_gram0.checkToFrom row13302Orientation.signs (fun _ => false) box13302_5_start = true :=
  Tree.checkToFrom_split_eq box13302_5_gram0_run box13302_5_gram0_left_eq box13302_5_gram0_right_eq box13302_5_gram1_checked box13302_5_gram4_checked

def box13302_5 : CoherenceTree 12 := .box box13302_5_gram0

theorem box13302_5_checked : box13302_5.withAngles row13302Pattern row13302Orientation.signs row13302Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13302Pattern) (s := row13302Orientation.signs) (cuts := row13302Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box13302_5_gram0)
    box13302_5_start_eq box13302_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
