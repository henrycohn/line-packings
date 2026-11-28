module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12806Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12806 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12806_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12806Pattern row12806Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box12806_5_start : Option (Grid 12) := box12806_5_startRows.map Grid.ofRows
private theorem box12806_5_start_eq : (some (angleStart row12806Pattern row12806Cuts (205635062673177, 206004498580110))) = box12806_5_start := by decide +kernel

private def box12806_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_5_start.bind (run row12806Orientation.signs 6 0x2130321021303210b9a5b1a4))).map Grid.toRows)
private def box12806_5_gram0_run0 : Option (Grid 12) := box12806_5_gram0_run0Rows.map Grid.ofRows
private theorem box12806_5_gram0_run0_eq : (box12806_5_start.bind (run row12806Orientation.signs 6 0x2130321021303210b9a5b1a4)) = box12806_5_gram0_run0 := by decide +kernel

private theorem box12806_5_gram0_run : box12806_5_start.bind (run row12806Orientation.signs 6 0x2130321021303210b9a5b1a4) = box12806_5_gram0_run0 :=
  box12806_5_gram0_run0_eq

private def box12806_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_5_gram0_run0 0 0 3 4 (112494026408898) false).map Grid.toRows)
private def box12806_5_gram0_left : Option (Grid 12) := box12806_5_gram0_leftRows.map Grid.ofRows
private theorem box12806_5_gram0_left_eq : splitChild? row12806Orientation.signs box12806_5_gram0_run0 0 0 3 4 (112494026408898) false = box12806_5_gram0_left := by decide +kernel

private def box12806_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_5_gram0_run0 0 0 3 4 (112494026408898) true).map Grid.toRows)
private def box12806_5_gram0_right : Option (Grid 12) := box12806_5_gram0_rightRows.map Grid.ofRows
private theorem box12806_5_gram0_right_eq : splitChild? row12806Orientation.signs box12806_5_gram0_run0 0 0 3 4 (112494026408898) true = box12806_5_gram0_right := by decide +kernel

private theorem box12806_5_gram1_run : box12806_5_gram0_left.bind (run row12806Orientation.signs 0 0x0) = box12806_5_gram0_left :=
  run_from_zero row12806Orientation.signs 0 box12806_5_gram0_left

private def box12806_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_5_gram0_left 0 0 3 11 (-112494026408898) false).map Grid.toRows)
private def box12806_5_gram1_left : Option (Grid 12) := box12806_5_gram1_leftRows.map Grid.ofRows
private theorem box12806_5_gram1_left_eq : splitChild? row12806Orientation.signs box12806_5_gram0_left 0 0 3 11 (-112494026408898) false = box12806_5_gram1_left := by decide +kernel

private def box12806_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_5_gram0_left 0 0 3 11 (-112494026408898) true).map Grid.toRows)
private def box12806_5_gram1_right : Option (Grid 12) := box12806_5_gram1_rightRows.map Grid.ofRows
private theorem box12806_5_gram1_right_eq : splitChild? row12806Orientation.signs box12806_5_gram0_left 0 0 3 11 (-112494026408898) true = box12806_5_gram1_right := by decide +kernel

private theorem box12806_5_gram2_run : box12806_5_gram1_left.bind (run row12806Orientation.signs 0 0x0) = box12806_5_gram1_left :=
  run_from_zero row12806Orientation.signs 0 box12806_5_gram1_left

private def box12806_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_5_gram1_left 0 0 3 4 (65738790323292) false).map Grid.toRows)
private def box12806_5_gram2_left : Option (Grid 12) := box12806_5_gram2_leftRows.map Grid.ofRows
private theorem box12806_5_gram2_left_eq : splitChild? row12806Orientation.signs box12806_5_gram1_left 0 0 3 4 (65738790323292) false = box12806_5_gram2_left := by decide +kernel

private def box12806_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_5_gram1_left 0 0 3 4 (65738790323292) true).map Grid.toRows)
private def box12806_5_gram2_right : Option (Grid 12) := box12806_5_gram2_rightRows.map Grid.ofRows
private theorem box12806_5_gram2_right_eq : splitChild? row12806Orientation.signs box12806_5_gram1_left 0 0 3 4 (65738790323292) true = box12806_5_gram2_right := by decide +kernel

private def box12806_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_5_gram2_left.bind (run row12806Orientation.signs 1 0x4031))).map Grid.toRows)
private def box12806_5_gram3_run0 : Option (Grid 12) := box12806_5_gram3_run0Rows.map Grid.ofRows
private theorem box12806_5_gram3_run0_eq : (box12806_5_gram2_left.bind (run row12806Orientation.signs 1 0x4031)) = box12806_5_gram3_run0 := by decide +kernel

private theorem box12806_5_gram3_run : box12806_5_gram2_left.bind (run row12806Orientation.signs 1 0x4031) = box12806_5_gram3_run0 :=
  box12806_5_gram3_run0_eq

private def box12806_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_5_gram3_run0 0 0 3 11 (-159249262494504) false).map Grid.toRows)
private def box12806_5_gram3_left : Option (Grid 12) := box12806_5_gram3_leftRows.map Grid.ofRows
private theorem box12806_5_gram3_left_eq : splitChild? row12806Orientation.signs box12806_5_gram3_run0 0 0 3 11 (-159249262494504) false = box12806_5_gram3_left := by decide +kernel

private def box12806_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_5_gram3_run0 0 0 3 11 (-159249262494504) true).map Grid.toRows)
private def box12806_5_gram3_right : Option (Grid 12) := box12806_5_gram3_rightRows.map Grid.ofRows
private theorem box12806_5_gram3_right_eq : splitChild? row12806Orientation.signs box12806_5_gram3_run0 0 0 3 11 (-159249262494504) true = box12806_5_gram3_right := by decide +kernel

private def box12806_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_5_gram3_left.bind (run row12806Orientation.signs 3 0x93b884b3b783))).map Grid.toRows)
private def box12806_5_gram4_run0 : Option (Grid 12) := box12806_5_gram4_run0Rows.map Grid.ofRows
private theorem box12806_5_gram4_run0_eq : (box12806_5_gram3_left.bind (run row12806Orientation.signs 3 0x93b884b3b783)) = box12806_5_gram4_run0 := by decide +kernel

private theorem box12806_5_gram4_run : box12806_5_gram3_left.bind (run row12806Orientation.signs 3 0x93b884b3b783) = box12806_5_gram4_run0 :=
  box12806_5_gram4_run0_eq

private def box12806_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_5_gram4_run0 0 0 3 4 (42361172280489) false).map Grid.toRows)
private def box12806_5_gram4_left : Option (Grid 12) := box12806_5_gram4_leftRows.map Grid.ofRows
private theorem box12806_5_gram4_left_eq : splitChild? row12806Orientation.signs box12806_5_gram4_run0 0 0 3 4 (42361172280489) false = box12806_5_gram4_left := by decide +kernel

private def box12806_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_5_gram4_run0 0 0 3 4 (42361172280489) true).map Grid.toRows)
private def box12806_5_gram4_right : Option (Grid 12) := box12806_5_gram4_rightRows.map Grid.ofRows
private theorem box12806_5_gram4_right_eq : splitChild? row12806Orientation.signs box12806_5_gram4_run0 0 0 3 4 (42361172280489) true = box12806_5_gram4_right := by decide +kernel

private def box12806_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_5_gram4_left.bind (run row12806Orientation.signs 8 0x537175bab7a151ba51b4b183b1438143))).map Grid.toRows)
private def box12806_5_gram5_run0 : Option (Grid 12) := box12806_5_gram5_run0Rows.map Grid.ofRows
private theorem box12806_5_gram5_run0_eq : (box12806_5_gram4_left.bind (run row12806Orientation.signs 8 0x537175bab7a151ba51b4b183b1438143)) = box12806_5_gram5_run0 := by decide +kernel

private theorem box12806_5_gram5_run : box12806_5_gram4_left.bind (run row12806Orientation.signs 8 0x537175bab7a151ba51b4b183b1438143) = box12806_5_gram5_run0 :=
  box12806_5_gram5_run0_eq

private def box12806_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_5_gram5_run0 0 0 3 11 (-182626880537307) false).map Grid.toRows)
private def box12806_5_gram5_left : Option (Grid 12) := box12806_5_gram5_leftRows.map Grid.ofRows
private theorem box12806_5_gram5_left_eq : splitChild? row12806Orientation.signs box12806_5_gram5_run0 0 0 3 11 (-182626880537307) false = box12806_5_gram5_left := by decide +kernel

private def box12806_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_5_gram5_run0 0 0 3 11 (-182626880537307) true).map Grid.toRows)
private def box12806_5_gram5_right : Option (Grid 12) := box12806_5_gram5_rightRows.map Grid.ofRows
private theorem box12806_5_gram5_right_eq : splitChild? row12806Orientation.signs box12806_5_gram5_run0 0 0 3 11 (-182626880537307) true = box12806_5_gram5_right := by decide +kernel

private def box12806_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_5_gram5_left.bind (run row12806Orientation.signs 6 0x754174ba51b4b783b183b173))).map Grid.toRows)
private def box12806_5_gram6_run0 : Option (Grid 12) := box12806_5_gram6_run0Rows.map Grid.ofRows
private theorem box12806_5_gram6_run0_eq : (box12806_5_gram5_left.bind (run row12806Orientation.signs 6 0x754174ba51b4b783b183b173)) = box12806_5_gram6_run0 := by decide +kernel

private theorem box12806_5_gram6_run : box12806_5_gram5_left.bind (run row12806Orientation.signs 6 0x754174ba51b4b783b183b173) = box12806_5_gram6_run0 :=
  box12806_5_gram6_run0_eq

def box12806_5_gram6 : Tree 12 := .close 6 0x754174ba51b4b783b183b173
private theorem box12806_5_gram6_checked : box12806_5_gram6.checkToFrom row12806Orientation.signs (fun _ => false) box12806_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box12806_5_gram6_run (by decide +kernel)

private def box12806_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_5_gram5_right.bind (run row12806Orientation.signs 15 0x21a772969753925395432130321093b82154b94393b853b451b4b183b943))).map Grid.toRows)
private def box12806_5_gram7_run0 : Option (Grid 12) := box12806_5_gram7_run0Rows.map Grid.ofRows
private theorem box12806_5_gram7_run0_eq : (box12806_5_gram5_right.bind (run row12806Orientation.signs 15 0x21a772969753925395432130321093b82154b94393b853b451b4b183b943)) = box12806_5_gram7_run0 := by decide +kernel

private theorem box12806_5_gram7_run : box12806_5_gram5_right.bind (run row12806Orientation.signs 15 0x21a772969753925395432130321093b82154b94393b853b451b4b183b943) = box12806_5_gram7_run0 :=
  box12806_5_gram7_run0_eq

def box12806_5_gram7 : Tree 12 := .close 15 0x21a772969753925395432130321093b82154b94393b853b451b4b183b943
private theorem box12806_5_gram7_checked : box12806_5_gram7.checkToFrom row12806Orientation.signs (fun _ => false) box12806_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box12806_5_gram7_run (by decide +kernel)

def box12806_5_gram5 : Tree 12 := .split 8 0x537175bab7a151ba51b4b183b1438143 3 11 (-182626880537307) box12806_5_gram6 box12806_5_gram7
private theorem box12806_5_gram5_checked : box12806_5_gram5.checkToFrom row12806Orientation.signs (fun _ => false) box12806_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box12806_5_gram5_run box12806_5_gram5_left_eq box12806_5_gram5_right_eq box12806_5_gram6_checked box12806_5_gram7_checked

private def box12806_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_5_gram4_right.bind (run row12806Orientation.signs 4 0x4320403143204031))).map Grid.toRows)
private def box12806_5_gram8_run0 : Option (Grid 12) := box12806_5_gram8_run0Rows.map Grid.ofRows
private theorem box12806_5_gram8_run0_eq : (box12806_5_gram4_right.bind (run row12806Orientation.signs 4 0x4320403143204031)) = box12806_5_gram8_run0 := by decide +kernel

private theorem box12806_5_gram8_run : box12806_5_gram4_right.bind (run row12806Orientation.signs 4 0x4320403143204031) = box12806_5_gram8_run0 :=
  box12806_5_gram8_run0_eq

def box12806_5_gram8 : Tree 12 := .close 4 0x4320403143204031
private theorem box12806_5_gram8_checked : box12806_5_gram8.checkToFrom row12806Orientation.signs (fun _ => false) box12806_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box12806_5_gram8_run (by decide +kernel)

def box12806_5_gram4 : Tree 12 := .split 3 0x93b884b3b783 3 4 (42361172280489) box12806_5_gram5 box12806_5_gram8
private theorem box12806_5_gram4_checked : box12806_5_gram4.checkToFrom row12806Orientation.signs (fun _ => false) box12806_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box12806_5_gram4_run box12806_5_gram4_left_eq box12806_5_gram4_right_eq box12806_5_gram5_checked box12806_5_gram8_checked

private def box12806_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_5_gram3_right.bind (run row12806Orientation.signs 31 0x42b5b243213042b5b243324042b521b4b2434253324042b5b2a1213032102154b07351b4b18342ba81b787b3b7a1b2a151ba53b4b183814353baa3b484b3))).map Grid.toRows)
private def box12806_5_gram9_run0 : Option (Grid 12) := box12806_5_gram9_run0Rows.map Grid.ofRows
private theorem box12806_5_gram9_run0_eq : (box12806_5_gram3_right.bind (run row12806Orientation.signs 31 0x42b5b243213042b5b243324042b521b4b2434253324042b5b2a1213032102154b07351b4b18342ba81b787b3b7a1b2a151ba53b4b183814353baa3b484b3)) = box12806_5_gram9_run0 := by decide +kernel

private theorem box12806_5_gram9_run : box12806_5_gram3_right.bind (run row12806Orientation.signs 31 0x42b5b243213042b5b243324042b521b4b2434253324042b5b2a1213032102154b07351b4b18342ba81b787b3b7a1b2a151ba53b4b183814353baa3b484b3) = box12806_5_gram9_run0 :=
  box12806_5_gram9_run0_eq

private def box12806_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_5_gram9_run0 0 0 3 4 (42361172280489) false).map Grid.toRows)
private def box12806_5_gram9_left : Option (Grid 12) := box12806_5_gram9_leftRows.map Grid.ofRows
private theorem box12806_5_gram9_left_eq : splitChild? row12806Orientation.signs box12806_5_gram9_run0 0 0 3 4 (42361172280489) false = box12806_5_gram9_left := by decide +kernel

private def box12806_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_5_gram9_run0 0 0 3 4 (42361172280489) true).map Grid.toRows)
private def box12806_5_gram9_right : Option (Grid 12) := box12806_5_gram9_rightRows.map Grid.ofRows
private theorem box12806_5_gram9_right_eq : splitChild? row12806Orientation.signs box12806_5_gram9_run0 0 0 3 4 (42361172280489) true = box12806_5_gram9_right := by decide +kernel

private def box12806_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_5_gram9_left.bind (run row12806Orientation.signs 32 0x927697539543924372a1324093b853b4a154b943b342a14240b12130a2b542b532b451b421b49384b1838453b243b342b04284b0324042b553b4b2438143b043b0424031))).map Grid.toRows)
private def box12806_5_gram10_run0 : Option (Grid 12) := box12806_5_gram10_run0Rows.map Grid.ofRows
private theorem box12806_5_gram10_run0_eq : (box12806_5_gram9_left.bind (run row12806Orientation.signs 32 0x927697539543924372a1324093b853b4a154b943b342a14240b12130a2b542b532b451b421b49384b1838453b243b342b04284b0324042b553b4b2438143b043b0424031)) = box12806_5_gram10_run0 := by decide +kernel

private def box12806_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_5_gram10_run0.bind (run row12806Orientation.signs 2 0x92769753))).map Grid.toRows)
private def box12806_5_gram10_run32 : Option (Grid 12) := box12806_5_gram10_run32Rows.map Grid.ofRows
private theorem box12806_5_gram10_run32_eq : (box12806_5_gram10_run0.bind (run row12806Orientation.signs 2 0x92769753)) = box12806_5_gram10_run32 := by decide +kernel

private theorem box12806_5_gram10_run : box12806_5_gram9_left.bind (run row12806Orientation.signs 34 0x927697539543924372a1324093b853b4a154b943b342a14240b12130a2b542b532b451b421b49384b1838453b243b342b04284b0324042b553b4b2438143b043b0424031) = box12806_5_gram10_run32 :=
  run_from_eq row12806Orientation.signs 32 2 0x927697539543924372a1324093b853b4a154b943b342a14240b12130a2b542b532b451b421b49384b1838453b243b342b04284b0324042b553b4b2438143b043b0424031 box12806_5_gram10_run0_eq (box12806_5_gram10_run32_eq)

def box12806_5_gram10 : Tree 12 := .close 34 0x927697539543924372a1324093b853b4a154b943b342a14240b12130a2b542b532b451b421b49384b1838453b243b342b04284b0324042b553b4b2438143b043b0424031
private theorem box12806_5_gram10_checked : box12806_5_gram10.checkToFrom row12806Orientation.signs (fun _ => false) box12806_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box12806_5_gram10_run (by decide +kernel)

private def box12806_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_5_gram9_right.bind (run row12806Orientation.signs 29 0x74a2743272a1723174a0a2403240743021304320321040ba42b5a1b421b4a073b243b143b342a342b042a042703272a13241a041423140313240))).map Grid.toRows)
private def box12806_5_gram11_run0 : Option (Grid 12) := box12806_5_gram11_run0Rows.map Grid.ofRows
private theorem box12806_5_gram11_run0_eq : (box12806_5_gram9_right.bind (run row12806Orientation.signs 29 0x74a2743272a1723174a0a2403240743021304320321040ba42b5a1b421b4a073b243b143b342a342b042a042703272a13241a041423140313240)) = box12806_5_gram11_run0 := by decide +kernel

private theorem box12806_5_gram11_run : box12806_5_gram9_right.bind (run row12806Orientation.signs 29 0x74a2743272a1723174a0a2403240743021304320321040ba42b5a1b421b4a073b243b143b342a342b042a042703272a13241a041423140313240) = box12806_5_gram11_run0 :=
  box12806_5_gram11_run0_eq

def box12806_5_gram11 : Tree 12 := .close 29 0x74a2743272a1723174a0a2403240743021304320321040ba42b5a1b421b4a073b243b143b342a342b042a042703272a13241a041423140313240
private theorem box12806_5_gram11_checked : box12806_5_gram11.checkToFrom row12806Orientation.signs (fun _ => false) box12806_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box12806_5_gram11_run (by decide +kernel)

def box12806_5_gram9 : Tree 12 := .split 31 0x42b5b243213042b5b243324042b521b4b2434253324042b5b2a1213032102154b07351b4b18342ba81b787b3b7a1b2a151ba53b4b183814353baa3b484b3 3 4 (42361172280489) box12806_5_gram10 box12806_5_gram11
private theorem box12806_5_gram9_checked : box12806_5_gram9.checkToFrom row12806Orientation.signs (fun _ => false) box12806_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box12806_5_gram9_run box12806_5_gram9_left_eq box12806_5_gram9_right_eq box12806_5_gram10_checked box12806_5_gram11_checked

def box12806_5_gram3 : Tree 12 := .split 1 0x4031 3 11 (-159249262494504) box12806_5_gram4 box12806_5_gram9
private theorem box12806_5_gram3_checked : box12806_5_gram3.checkToFrom row12806Orientation.signs (fun _ => false) box12806_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box12806_5_gram3_run box12806_5_gram3_left_eq box12806_5_gram3_right_eq box12806_5_gram4_checked box12806_5_gram9_checked

private def box12806_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_5_gram2_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_5_gram12_run0 : Option (Grid 12) := box12806_5_gram12_run0Rows.map Grid.ofRows
private theorem box12806_5_gram12_run0_eq : (box12806_5_gram2_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_5_gram12_run0 := by decide +kernel

private theorem box12806_5_gram12_run : box12806_5_gram2_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_5_gram12_run0 :=
  box12806_5_gram12_run0_eq

def box12806_5_gram12 : Tree 12 := .close 2 0x43204031
private theorem box12806_5_gram12_checked : box12806_5_gram12.checkToFrom row12806Orientation.signs (fun _ => false) box12806_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box12806_5_gram12_run (by decide +kernel)

def box12806_5_gram2 : Tree 12 := .split 0 0x0 3 4 (65738790323292) box12806_5_gram3 box12806_5_gram12
private theorem box12806_5_gram2_checked : box12806_5_gram2.checkToFrom row12806Orientation.signs (fun _ => false) box12806_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box12806_5_gram2_run box12806_5_gram2_left_eq box12806_5_gram2_right_eq box12806_5_gram3_checked box12806_5_gram12_checked

private def box12806_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_5_gram1_right.bind (run row12806Orientation.signs 1 0xb083))).map Grid.toRows)
private def box12806_5_gram13_run0 : Option (Grid 12) := box12806_5_gram13_run0Rows.map Grid.ofRows
private theorem box12806_5_gram13_run0_eq : (box12806_5_gram1_right.bind (run row12806Orientation.signs 1 0xb083)) = box12806_5_gram13_run0 := by decide +kernel

private theorem box12806_5_gram13_run : box12806_5_gram1_right.bind (run row12806Orientation.signs 1 0xb083) = box12806_5_gram13_run0 :=
  box12806_5_gram13_run0_eq

private def box12806_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_5_gram13_run0 0 0 3 4 (65738790323292) false).map Grid.toRows)
private def box12806_5_gram13_left : Option (Grid 12) := box12806_5_gram13_leftRows.map Grid.ofRows
private theorem box12806_5_gram13_left_eq : splitChild? row12806Orientation.signs box12806_5_gram13_run0 0 0 3 4 (65738790323292) false = box12806_5_gram13_left := by decide +kernel

private def box12806_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_5_gram13_run0 0 0 3 4 (65738790323292) true).map Grid.toRows)
private def box12806_5_gram13_right : Option (Grid 12) := box12806_5_gram13_rightRows.map Grid.ofRows
private theorem box12806_5_gram13_right_eq : splitChild? row12806Orientation.signs box12806_5_gram13_run0 0 0 3 4 (65738790323292) true = box12806_5_gram13_right := by decide +kernel

private def box12806_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_5_gram13_left.bind (run row12806Orientation.signs 3 0x53baa3b44031))).map Grid.toRows)
private def box12806_5_gram14_run0 : Option (Grid 12) := box12806_5_gram14_run0Rows.map Grid.ofRows
private theorem box12806_5_gram14_run0_eq : (box12806_5_gram13_left.bind (run row12806Orientation.signs 3 0x53baa3b44031)) = box12806_5_gram14_run0 := by decide +kernel

private theorem box12806_5_gram14_run : box12806_5_gram13_left.bind (run row12806Orientation.signs 3 0x53baa3b44031) = box12806_5_gram14_run0 :=
  box12806_5_gram14_run0_eq

private def box12806_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_5_gram14_run0 0 0 3 11 (-65738790323292) false).map Grid.toRows)
private def box12806_5_gram14_left : Option (Grid 12) := box12806_5_gram14_leftRows.map Grid.ofRows
private theorem box12806_5_gram14_left_eq : splitChild? row12806Orientation.signs box12806_5_gram14_run0 0 0 3 11 (-65738790323292) false = box12806_5_gram14_left := by decide +kernel

private def box12806_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_5_gram14_run0 0 0 3 11 (-65738790323292) true).map Grid.toRows)
private def box12806_5_gram14_right : Option (Grid 12) := box12806_5_gram14_rightRows.map Grid.ofRows
private theorem box12806_5_gram14_right_eq : splitChild? row12806Orientation.signs box12806_5_gram14_run0 0 0 3 11 (-65738790323292) true = box12806_5_gram14_right := by decide +kernel

private def box12806_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_5_gram14_left.bind (run row12806Orientation.signs 6 0xb2a151bab183814353b484b3))).map Grid.toRows)
private def box12806_5_gram15_run0 : Option (Grid 12) := box12806_5_gram15_run0Rows.map Grid.ofRows
private theorem box12806_5_gram15_run0_eq : (box12806_5_gram14_left.bind (run row12806Orientation.signs 6 0xb2a151bab183814353b484b3)) = box12806_5_gram15_run0 := by decide +kernel

private theorem box12806_5_gram15_run : box12806_5_gram14_left.bind (run row12806Orientation.signs 6 0xb2a151bab183814353b484b3) = box12806_5_gram15_run0 :=
  box12806_5_gram15_run0_eq

private def box12806_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_5_gram15_run0 0 0 3 4 (42361172280489) false).map Grid.toRows)
private def box12806_5_gram15_left : Option (Grid 12) := box12806_5_gram15_leftRows.map Grid.ofRows
private theorem box12806_5_gram15_left_eq : splitChild? row12806Orientation.signs box12806_5_gram15_run0 0 0 3 4 (42361172280489) false = box12806_5_gram15_left := by decide +kernel

private def box12806_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12806Orientation.signs box12806_5_gram15_run0 0 0 3 4 (42361172280489) true).map Grid.toRows)
private def box12806_5_gram15_right : Option (Grid 12) := box12806_5_gram15_rightRows.map Grid.ofRows
private theorem box12806_5_gram15_right_eq : splitChild? row12806Orientation.signs box12806_5_gram15_run0 0 0 3 4 (42361172280489) true = box12806_5_gram15_right := by decide +kernel

private def box12806_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_5_gram15_left.bind (run row12806Orientation.signs 12 0xb432324042b5b2a121a042baa0b4b1838143b043a0414031))).map Grid.toRows)
private def box12806_5_gram16_run0 : Option (Grid 12) := box12806_5_gram16_run0Rows.map Grid.ofRows
private theorem box12806_5_gram16_run0_eq : (box12806_5_gram15_left.bind (run row12806Orientation.signs 12 0xb432324042b5b2a121a042baa0b4b1838143b043a0414031)) = box12806_5_gram16_run0 := by decide +kernel

private theorem box12806_5_gram16_run : box12806_5_gram15_left.bind (run row12806Orientation.signs 12 0xb432324042b5b2a121a042baa0b4b1838143b043a0414031) = box12806_5_gram16_run0 :=
  box12806_5_gram16_run0_eq

def box12806_5_gram16 : Tree 12 := .close 12 0xb432324042b5b2a121a042baa0b4b1838143b043a0414031
private theorem box12806_5_gram16_checked : box12806_5_gram16.checkToFrom row12806Orientation.signs (fun _ => false) box12806_5_gram15_left = true :=
  Tree.checkToFrom_close_eq box12806_5_gram16_run (by decide +kernel)

private def box12806_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_5_gram15_right.bind (run row12806Orientation.signs 4 0x432032b442535341))).map Grid.toRows)
private def box12806_5_gram17_run0 : Option (Grid 12) := box12806_5_gram17_run0Rows.map Grid.ofRows
private theorem box12806_5_gram17_run0_eq : (box12806_5_gram15_right.bind (run row12806Orientation.signs 4 0x432032b442535341)) = box12806_5_gram17_run0 := by decide +kernel

private theorem box12806_5_gram17_run : box12806_5_gram15_right.bind (run row12806Orientation.signs 4 0x432032b442535341) = box12806_5_gram17_run0 :=
  box12806_5_gram17_run0_eq

def box12806_5_gram17 : Tree 12 := .close 4 0x432032b442535341
private theorem box12806_5_gram17_checked : box12806_5_gram17.checkToFrom row12806Orientation.signs (fun _ => false) box12806_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box12806_5_gram17_run (by decide +kernel)

def box12806_5_gram15 : Tree 12 := .split 6 0xb2a151bab183814353b484b3 3 4 (42361172280489) box12806_5_gram16 box12806_5_gram17
private theorem box12806_5_gram15_checked : box12806_5_gram15.checkToFrom row12806Orientation.signs (fun _ => false) box12806_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box12806_5_gram15_run box12806_5_gram15_left_eq box12806_5_gram15_right_eq box12806_5_gram16_checked box12806_5_gram17_checked

private def box12806_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_5_gram14_right.bind (run row12806Orientation.signs 6 0xb432324042b5b24342bab243))).map Grid.toRows)
private def box12806_5_gram18_run0 : Option (Grid 12) := box12806_5_gram18_run0Rows.map Grid.ofRows
private theorem box12806_5_gram18_run0_eq : (box12806_5_gram14_right.bind (run row12806Orientation.signs 6 0xb432324042b5b24342bab243)) = box12806_5_gram18_run0 := by decide +kernel

private theorem box12806_5_gram18_run : box12806_5_gram14_right.bind (run row12806Orientation.signs 6 0xb432324042b5b24342bab243) = box12806_5_gram18_run0 :=
  box12806_5_gram18_run0_eq

def box12806_5_gram18 : Tree 12 := .close 6 0xb432324042b5b24342bab243
private theorem box12806_5_gram18_checked : box12806_5_gram18.checkToFrom row12806Orientation.signs (fun _ => false) box12806_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box12806_5_gram18_run (by decide +kernel)

def box12806_5_gram14 : Tree 12 := .split 3 0x53baa3b44031 3 11 (-65738790323292) box12806_5_gram15 box12806_5_gram18
private theorem box12806_5_gram14_checked : box12806_5_gram14.checkToFrom row12806Orientation.signs (fun _ => false) box12806_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box12806_5_gram14_run box12806_5_gram14_left_eq box12806_5_gram14_right_eq box12806_5_gram15_checked box12806_5_gram18_checked

private def box12806_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_5_gram13_right.bind (run row12806Orientation.signs 2 0x43204031))).map Grid.toRows)
private def box12806_5_gram19_run0 : Option (Grid 12) := box12806_5_gram19_run0Rows.map Grid.ofRows
private theorem box12806_5_gram19_run0_eq : (box12806_5_gram13_right.bind (run row12806Orientation.signs 2 0x43204031)) = box12806_5_gram19_run0 := by decide +kernel

private theorem box12806_5_gram19_run : box12806_5_gram13_right.bind (run row12806Orientation.signs 2 0x43204031) = box12806_5_gram19_run0 :=
  box12806_5_gram19_run0_eq

def box12806_5_gram19 : Tree 12 := .close 2 0x43204031
private theorem box12806_5_gram19_checked : box12806_5_gram19.checkToFrom row12806Orientation.signs (fun _ => false) box12806_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box12806_5_gram19_run (by decide +kernel)

def box12806_5_gram13 : Tree 12 := .split 1 0xb083 3 4 (65738790323292) box12806_5_gram14 box12806_5_gram19
private theorem box12806_5_gram13_checked : box12806_5_gram13.checkToFrom row12806Orientation.signs (fun _ => false) box12806_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box12806_5_gram13_run box12806_5_gram13_left_eq box12806_5_gram13_right_eq box12806_5_gram14_checked box12806_5_gram19_checked

def box12806_5_gram1 : Tree 12 := .split 0 0x0 3 11 (-112494026408898) box12806_5_gram2 box12806_5_gram13
private theorem box12806_5_gram1_checked : box12806_5_gram1.checkToFrom row12806Orientation.signs (fun _ => false) box12806_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box12806_5_gram1_run box12806_5_gram1_left_eq box12806_5_gram1_right_eq box12806_5_gram2_checked box12806_5_gram13_checked

private def box12806_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12806_5_gram0_right.bind (run row12806Orientation.signs 1 0x3041))).map Grid.toRows)
private def box12806_5_gram20_run0 : Option (Grid 12) := box12806_5_gram20_run0Rows.map Grid.ofRows
private theorem box12806_5_gram20_run0_eq : (box12806_5_gram0_right.bind (run row12806Orientation.signs 1 0x3041)) = box12806_5_gram20_run0 := by decide +kernel

private theorem box12806_5_gram20_run : box12806_5_gram0_right.bind (run row12806Orientation.signs 1 0x3041) = box12806_5_gram20_run0 :=
  box12806_5_gram20_run0_eq

def box12806_5_gram20 : Tree 12 := .close 1 0x3041
private theorem box12806_5_gram20_checked : box12806_5_gram20.checkToFrom row12806Orientation.signs (fun _ => false) box12806_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box12806_5_gram20_run (by decide +kernel)

def box12806_5_gram0 : Tree 12 := .split 6 0x2130321021303210b9a5b1a4 3 4 (112494026408898) box12806_5_gram1 box12806_5_gram20
private theorem box12806_5_gram0_checked : box12806_5_gram0.checkToFrom row12806Orientation.signs (fun _ => false) box12806_5_start = true :=
  Tree.checkToFrom_split_eq box12806_5_gram0_run box12806_5_gram0_left_eq box12806_5_gram0_right_eq box12806_5_gram1_checked box12806_5_gram20_checked

def box12806_5 : CoherenceTree 12 := .box box12806_5_gram0

theorem box12806_5_checked : box12806_5.withAngles row12806Pattern row12806Orientation.signs row12806Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12806Pattern) (s := row12806Orientation.signs) (cuts := row12806Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box12806_5_gram0)
    box12806_5_start_eq box12806_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
