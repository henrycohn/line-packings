module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13302Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13302Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13302 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13302_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13302Pattern row13302Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box13302_14_start : Option (Grid 12) := box13302_14_startRows.map Grid.ofRows
private theorem box13302_14_start_eq : (some (angleStart row13302Pattern row13302Cuts (208959985835573, 209329421742506))) = box13302_14_start := by decide +kernel

private def box13302_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_14_start.bind (run row13302Orientation.signs 14 0x32106052213032105062605221303210428561a4a083506260522130))).map Grid.toRows)
private def box13302_14_gram0_run0 : Option (Grid 12) := box13302_14_gram0_run0Rows.map Grid.ofRows
private theorem box13302_14_gram0_run0_eq : (box13302_14_start.bind (run row13302Orientation.signs 14 0x32106052213032105062605221303210428561a4a083506260522130)) = box13302_14_gram0_run0 := by decide +kernel

private theorem box13302_14_gram0_run : box13302_14_start.bind (run row13302Orientation.signs 14 0x32106052213032105062605221303210428561a4a083506260522130) = box13302_14_gram0_run0 :=
  box13302_14_gram0_run0_eq

private def box13302_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_14_gram0_run0 0 0 3 10 (-112611713634906) false).map Grid.toRows)
private def box13302_14_gram0_left : Option (Grid 12) := box13302_14_gram0_leftRows.map Grid.ofRows
private theorem box13302_14_gram0_left_eq : splitChild? row13302Orientation.signs box13302_14_gram0_run0 0 0 3 10 (-112611713634906) false = box13302_14_gram0_left := by decide +kernel

private def box13302_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_14_gram0_run0 0 0 3 10 (-112611713634906) true).map Grid.toRows)
private def box13302_14_gram0_right : Option (Grid 12) := box13302_14_gram0_rightRows.map Grid.ofRows
private theorem box13302_14_gram0_right_eq : splitChild? row13302Orientation.signs box13302_14_gram0_run0 0 0 3 10 (-112611713634906) true = box13302_14_gram0_right := by decide +kernel

private def box13302_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_14_gram0_left.bind (run row13302Orientation.signs 32 0x60525062605260a3a082506263808640a89460a360526380864084a95062605240315062605260a3a0825062a265a89460a3a543a082a03184a963a4a894a39484a943a5a265a894a54384a963b543a5a8b3a543b3a743a5a39484a3a083ba43a54343a1))).map Grid.toRows)
private def box13302_14_gram1_run0 : Option (Grid 12) := box13302_14_gram1_run0Rows.map Grid.ofRows
private theorem box13302_14_gram1_run0_eq : (box13302_14_gram0_left.bind (run row13302Orientation.signs 32 0x60525062605260a3a082506263808640a89460a360526380864084a95062605240315062605260a3a0825062a265a89460a3a543a082a03184a963a4a894a39484a943a5a265a894a54384a963b543a5a8b3a543b3a743a5a39484a3a083ba43a54343a1)) = box13302_14_gram1_run0 := by decide +kernel

private def box13302_14_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_14_gram1_run0.bind (run row13302Orientation.signs 18 0x60525062605260a3a082506263808640a89460a360526380864084a95062605240315062))).map Grid.toRows)
private def box13302_14_gram1_run32 : Option (Grid 12) := box13302_14_gram1_run32Rows.map Grid.ofRows
private theorem box13302_14_gram1_run32_eq : (box13302_14_gram1_run0.bind (run row13302Orientation.signs 18 0x60525062605260a3a082506263808640a89460a360526380864084a95062605240315062)) = box13302_14_gram1_run32 := by decide +kernel

private theorem box13302_14_gram1_run : box13302_14_gram0_left.bind (run row13302Orientation.signs 50 0x60525062605260a3a082506263808640a89460a360526380864084a95062605240315062605260a3a0825062a265a89460a3a543a082a03184a963a4a894a39484a943a5a265a894a54384a963b543a5a8b3a543b3a743a5a39484a3a083ba43a54343a1) = box13302_14_gram1_run32 :=
  run_from_eq row13302Orientation.signs 32 18 0x60525062605260a3a082506263808640a89460a360526380864084a95062605240315062605260a3a0825062a265a89460a3a543a082a03184a963a4a894a39484a943a5a265a894a54384a963b543a5a8b3a543b3a743a5a39484a3a083ba43a54343a1 box13302_14_gram1_run0_eq (box13302_14_gram1_run32_eq)

private def box13302_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_14_gram1_run32 0 0 3 4 (56668812683528) false).map Grid.toRows)
private def box13302_14_gram1_left : Option (Grid 12) := box13302_14_gram1_leftRows.map Grid.ofRows
private theorem box13302_14_gram1_left_eq : splitChild? row13302Orientation.signs box13302_14_gram1_run32 0 0 3 4 (56668812683528) false = box13302_14_gram1_left := by decide +kernel

private def box13302_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_14_gram1_run32 0 0 3 4 (56668812683528) true).map Grid.toRows)
private def box13302_14_gram1_right : Option (Grid 12) := box13302_14_gram1_rightRows.map Grid.ofRows
private theorem box13302_14_gram1_right_eq : splitChild? row13302Orientation.signs box13302_14_gram1_run32 0 0 3 4 (56668812683528) true = box13302_14_gram1_right := by decide +kernel

private def box13302_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_14_gram1_left.bind (run row13302Orientation.signs 5 0x64306043403163808640))).map Grid.toRows)
private def box13302_14_gram2_run0 : Option (Grid 12) := box13302_14_gram2_run0Rows.map Grid.ofRows
private theorem box13302_14_gram2_run0_eq : (box13302_14_gram1_left.bind (run row13302Orientation.signs 5 0x64306043403163808640)) = box13302_14_gram2_run0 := by decide +kernel

private theorem box13302_14_gram2_run : box13302_14_gram1_left.bind (run row13302Orientation.signs 5 0x64306043403163808640) = box13302_14_gram2_run0 :=
  box13302_14_gram2_run0_eq

def box13302_14_gram2 : Tree 12 := .close 5 0x64306043403163808640
private theorem box13302_14_gram2_checked : box13302_14_gram2.checkToFrom row13302Orientation.signs (fun _ => false) box13302_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box13302_14_gram2_run (by decide +kernel)

private def box13302_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_14_gram1_right.bind (run row13302Orientation.signs 5 0x60434031638086406340))).map Grid.toRows)
private def box13302_14_gram3_run0 : Option (Grid 12) := box13302_14_gram3_run0Rows.map Grid.ofRows
private theorem box13302_14_gram3_run0_eq : (box13302_14_gram1_right.bind (run row13302Orientation.signs 5 0x60434031638086406340)) = box13302_14_gram3_run0 := by decide +kernel

private theorem box13302_14_gram3_run : box13302_14_gram1_right.bind (run row13302Orientation.signs 5 0x60434031638086406340) = box13302_14_gram3_run0 :=
  box13302_14_gram3_run0_eq

def box13302_14_gram3 : Tree 12 := .close 5 0x60434031638086406340
private theorem box13302_14_gram3_checked : box13302_14_gram3.checkToFrom row13302Orientation.signs (fun _ => false) box13302_14_gram1_right = true :=
  Tree.checkToFrom_close_eq box13302_14_gram3_run (by decide +kernel)

def box13302_14_gram1 : Tree 12 := .split 50 0x60525062605260a3a082506263808640a89460a360526380864084a95062605240315062605260a3a0825062a265a89460a3a543a082a03184a963a4a894a39484a943a5a265a894a54384a963b543a5a8b3a543b3a743a5a39484a3a083ba43a54343a1 3 4 (56668812683528) box13302_14_gram2 box13302_14_gram3
private theorem box13302_14_gram1_checked : box13302_14_gram1.checkToFrom row13302Orientation.signs (fun _ => false) box13302_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box13302_14_gram1_run box13302_14_gram1_left_eq box13302_14_gram1_right_eq box13302_14_gram2_checked box13302_14_gram3_checked

private theorem box13302_14_gram4_run : box13302_14_gram0_right.bind (run row13302Orientation.signs 0 0x0) = box13302_14_gram0_right :=
  run_from_zero row13302Orientation.signs 0 box13302_14_gram0_right

private def box13302_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_14_gram0_right 0 0 3 4 (107029183785389) false).map Grid.toRows)
private def box13302_14_gram4_left : Option (Grid 12) := box13302_14_gram4_leftRows.map Grid.ofRows
private theorem box13302_14_gram4_left_eq : splitChild? row13302Orientation.signs box13302_14_gram0_right 0 0 3 4 (107029183785389) false = box13302_14_gram4_left := by decide +kernel

private def box13302_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_14_gram0_right 0 0 3 4 (107029183785389) true).map Grid.toRows)
private def box13302_14_gram4_right : Option (Grid 12) := box13302_14_gram4_rightRows.map Grid.ofRows
private theorem box13302_14_gram4_right_eq : splitChild? row13302Orientation.signs box13302_14_gram0_right 0 0 3 4 (107029183785389) true = box13302_14_gram4_right := by decide +kernel

private theorem box13302_14_gram5_run : box13302_14_gram4_left.bind (run row13302Orientation.signs 0 0x0) = box13302_14_gram4_left :=
  run_from_zero row13302Orientation.signs 0 box13302_14_gram4_left

private def box13302_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_14_gram4_left 0 0 3 10 (-70695037946808) false).map Grid.toRows)
private def box13302_14_gram5_left : Option (Grid 12) := box13302_14_gram5_leftRows.map Grid.ofRows
private theorem box13302_14_gram5_left_eq : splitChild? row13302Orientation.signs box13302_14_gram4_left 0 0 3 10 (-70695037946808) false = box13302_14_gram5_left := by decide +kernel

private def box13302_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_14_gram4_left 0 0 3 10 (-70695037946808) true).map Grid.toRows)
private def box13302_14_gram5_right : Option (Grid 12) := box13302_14_gram5_rightRows.map Grid.ofRows
private theorem box13302_14_gram5_right_eq : splitChild? row13302Orientation.signs box13302_14_gram4_left 0 0 3 10 (-70695037946808) true = box13302_14_gram5_right := by decide +kernel

private def box13302_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_14_gram5_left.bind (run row13302Orientation.signs 1 0xa083))).map Grid.toRows)
private def box13302_14_gram6_run0 : Option (Grid 12) := box13302_14_gram6_run0Rows.map Grid.ofRows
private theorem box13302_14_gram6_run0_eq : (box13302_14_gram5_left.bind (run row13302Orientation.signs 1 0xa083)) = box13302_14_gram6_run0 := by decide +kernel

private theorem box13302_14_gram6_run : box13302_14_gram5_left.bind (run row13302Orientation.signs 1 0xa083) = box13302_14_gram6_run0 :=
  box13302_14_gram6_run0_eq

private def box13302_14_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_14_gram6_run0 0 0 3 4 (67903773022049) false).map Grid.toRows)
private def box13302_14_gram6_left : Option (Grid 12) := box13302_14_gram6_leftRows.map Grid.ofRows
private theorem box13302_14_gram6_left_eq : splitChild? row13302Orientation.signs box13302_14_gram6_run0 0 0 3 4 (67903773022049) false = box13302_14_gram6_left := by decide +kernel

private def box13302_14_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_14_gram6_run0 0 0 3 4 (67903773022049) true).map Grid.toRows)
private def box13302_14_gram6_right : Option (Grid 12) := box13302_14_gram6_rightRows.map Grid.ofRows
private theorem box13302_14_gram6_right_eq : splitChild? row13302Orientation.signs box13302_14_gram6_run0 0 0 3 4 (67903773022049) true = box13302_14_gram6_right := by decide +kernel

private def box13302_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_14_gram6_left.bind (run row13302Orientation.signs 2 0x63a44031))).map Grid.toRows)
private def box13302_14_gram7_run0 : Option (Grid 12) := box13302_14_gram7_run0Rows.map Grid.ofRows
private theorem box13302_14_gram7_run0_eq : (box13302_14_gram6_left.bind (run row13302Orientation.signs 2 0x63a44031)) = box13302_14_gram7_run0 := by decide +kernel

private theorem box13302_14_gram7_run : box13302_14_gram6_left.bind (run row13302Orientation.signs 2 0x63a44031) = box13302_14_gram7_run0 :=
  box13302_14_gram7_run0_eq

private def box13302_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_14_gram7_run0 0 0 3 10 (-91653375790857) false).map Grid.toRows)
private def box13302_14_gram7_left : Option (Grid 12) := box13302_14_gram7_leftRows.map Grid.ofRows
private theorem box13302_14_gram7_left_eq : splitChild? row13302Orientation.signs box13302_14_gram7_run0 0 0 3 10 (-91653375790857) false = box13302_14_gram7_left := by decide +kernel

private def box13302_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_14_gram7_run0 0 0 3 10 (-91653375790857) true).map Grid.toRows)
private def box13302_14_gram7_right : Option (Grid 12) := box13302_14_gram7_rightRows.map Grid.ofRows
private theorem box13302_14_gram7_right_eq : splitChild? row13302Orientation.signs box13302_14_gram7_run0 0 0 3 10 (-91653375790857) true = box13302_14_gram7_right := by decide +kernel

private def box13302_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_14_gram7_left.bind (run row13302Orientation.signs 21 0x63106385605286508620608550626052613086206043506263a060a3a0316380864084a963a4a083a831))).map Grid.toRows)
private def box13302_14_gram8_run0 : Option (Grid 12) := box13302_14_gram8_run0Rows.map Grid.ofRows
private theorem box13302_14_gram8_run0_eq : (box13302_14_gram7_left.bind (run row13302Orientation.signs 21 0x63106385605286508620608550626052613086206043506263a060a3a0316380864084a963a4a083a831)) = box13302_14_gram8_run0 := by decide +kernel

private theorem box13302_14_gram8_run : box13302_14_gram7_left.bind (run row13302Orientation.signs 21 0x63106385605286508620608550626052613086206043506263a060a3a0316380864084a963a4a083a831) = box13302_14_gram8_run0 :=
  box13302_14_gram8_run0_eq

def box13302_14_gram8 : Tree 12 := .close 21 0x63106385605286508620608550626052613086206043506263a060a3a0316380864084a963a4a083a831
private theorem box13302_14_gram8_checked : box13302_14_gram8.checkToFrom row13302Orientation.signs (fun _ => false) box13302_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box13302_14_gram8_run (by decide +kernel)

private def box13302_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_14_gram7_right.bind (run row13302Orientation.signs 10 0x6130631060436052613050626340604363a0a031))).map Grid.toRows)
private def box13302_14_gram9_run0 : Option (Grid 12) := box13302_14_gram9_run0Rows.map Grid.ofRows
private theorem box13302_14_gram9_run0_eq : (box13302_14_gram7_right.bind (run row13302Orientation.signs 10 0x6130631060436052613050626340604363a0a031)) = box13302_14_gram9_run0 := by decide +kernel

private theorem box13302_14_gram9_run : box13302_14_gram7_right.bind (run row13302Orientation.signs 10 0x6130631060436052613050626340604363a0a031) = box13302_14_gram9_run0 :=
  box13302_14_gram9_run0_eq

def box13302_14_gram9 : Tree 12 := .close 10 0x6130631060436052613050626340604363a0a031
private theorem box13302_14_gram9_checked : box13302_14_gram9.checkToFrom row13302Orientation.signs (fun _ => false) box13302_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box13302_14_gram9_run (by decide +kernel)

def box13302_14_gram7 : Tree 12 := .split 2 0x63a44031 3 10 (-91653375790857) box13302_14_gram8 box13302_14_gram9
private theorem box13302_14_gram7_checked : box13302_14_gram7.checkToFrom row13302Orientation.signs (fun _ => false) box13302_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box13302_14_gram7_run box13302_14_gram7_left_eq box13302_14_gram7_right_eq box13302_14_gram8_checked box13302_14_gram9_checked

private def box13302_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_14_gram6_right.bind (run row13302Orientation.signs 10 0x604360326380864063403240421084a963a44031))).map Grid.toRows)
private def box13302_14_gram10_run0 : Option (Grid 12) := box13302_14_gram10_run0Rows.map Grid.ofRows
private theorem box13302_14_gram10_run0_eq : (box13302_14_gram6_right.bind (run row13302Orientation.signs 10 0x604360326380864063403240421084a963a44031)) = box13302_14_gram10_run0 := by decide +kernel

private theorem box13302_14_gram10_run : box13302_14_gram6_right.bind (run row13302Orientation.signs 10 0x604360326380864063403240421084a963a44031) = box13302_14_gram10_run0 :=
  box13302_14_gram10_run0_eq

def box13302_14_gram10 : Tree 12 := .close 10 0x604360326380864063403240421084a963a44031
private theorem box13302_14_gram10_checked : box13302_14_gram10.checkToFrom row13302Orientation.signs (fun _ => false) box13302_14_gram6_right = true :=
  Tree.checkToFrom_close_eq box13302_14_gram10_run (by decide +kernel)

def box13302_14_gram6 : Tree 12 := .split 1 0xa083 3 4 (67903773022049) box13302_14_gram7 box13302_14_gram10
private theorem box13302_14_gram6_checked : box13302_14_gram6.checkToFrom row13302Orientation.signs (fun _ => false) box13302_14_gram5_left = true :=
  Tree.checkToFrom_split_eq box13302_14_gram6_run box13302_14_gram6_left_eq box13302_14_gram6_right_eq box13302_14_gram7_checked box13302_14_gram10_checked

private theorem box13302_14_gram11_run : box13302_14_gram5_right.bind (run row13302Orientation.signs 0 0x0) = box13302_14_gram5_right :=
  run_from_zero row13302Orientation.signs 0 box13302_14_gram5_right

private def box13302_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_14_gram5_right 0 0 3 4 (67903773022049) false).map Grid.toRows)
private def box13302_14_gram11_left : Option (Grid 12) := box13302_14_gram11_leftRows.map Grid.ofRows
private theorem box13302_14_gram11_left_eq : splitChild? row13302Orientation.signs box13302_14_gram5_right 0 0 3 4 (67903773022049) false = box13302_14_gram11_left := by decide +kernel

private def box13302_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_14_gram5_right 0 0 3 4 (67903773022049) true).map Grid.toRows)
private def box13302_14_gram11_right : Option (Grid 12) := box13302_14_gram11_rightRows.map Grid.ofRows
private theorem box13302_14_gram11_right_eq : splitChild? row13302Orientation.signs box13302_14_gram5_right 0 0 3 4 (67903773022049) true = box13302_14_gram11_right := by decide +kernel

private def box13302_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_14_gram11_left.bind (run row13302Orientation.signs 4 0xa26563a4a5434031))).map Grid.toRows)
private def box13302_14_gram12_run0 : Option (Grid 12) := box13302_14_gram12_run0Rows.map Grid.ofRows
private theorem box13302_14_gram12_run0_eq : (box13302_14_gram11_left.bind (run row13302Orientation.signs 4 0xa26563a4a5434031)) = box13302_14_gram12_run0 := by decide +kernel

private theorem box13302_14_gram12_run : box13302_14_gram11_left.bind (run row13302Orientation.signs 4 0xa26563a4a5434031) = box13302_14_gram12_run0 :=
  box13302_14_gram12_run0_eq

private def box13302_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_14_gram12_run0 0 0 3 10 (-49736700102759) false).map Grid.toRows)
private def box13302_14_gram12_left : Option (Grid 12) := box13302_14_gram12_leftRows.map Grid.ofRows
private theorem box13302_14_gram12_left_eq : splitChild? row13302Orientation.signs box13302_14_gram12_run0 0 0 3 10 (-49736700102759) false = box13302_14_gram12_left := by decide +kernel

private def box13302_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_14_gram12_run0 0 0 3 10 (-49736700102759) true).map Grid.toRows)
private def box13302_14_gram12_right : Option (Grid 12) := box13302_14_gram12_rightRows.map Grid.ofRows
private theorem box13302_14_gram12_right_eq : splitChild? row13302Orientation.signs box13302_14_gram12_run0 0 0 3 10 (-49736700102759) true = box13302_14_gram12_right := by decide +kernel

private def box13302_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_14_gram12_left.bind (run row13302Orientation.signs 29 0x63206310608550626052603161308620604350626052406186406340613050626052604350626052634050a66043605263a050a6a03163a4a083))).map Grid.toRows)
private def box13302_14_gram13_run0 : Option (Grid 12) := box13302_14_gram13_run0Rows.map Grid.ofRows
private theorem box13302_14_gram13_run0_eq : (box13302_14_gram12_left.bind (run row13302Orientation.signs 29 0x63206310608550626052603161308620604350626052406186406340613050626052604350626052634050a66043605263a050a6a03163a4a083)) = box13302_14_gram13_run0 := by decide +kernel

private theorem box13302_14_gram13_run : box13302_14_gram12_left.bind (run row13302Orientation.signs 29 0x63206310608550626052603161308620604350626052406186406340613050626052604350626052634050a66043605263a050a6a03163a4a083) = box13302_14_gram13_run0 :=
  box13302_14_gram13_run0_eq

def box13302_14_gram13 : Tree 12 := .close 29 0x63206310608550626052603161308620604350626052406186406340613050626052604350626052634050a66043605263a050a6a03163a4a083
private theorem box13302_14_gram13_checked : box13302_14_gram13.checkToFrom row13302Orientation.signs (fun _ => false) box13302_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box13302_14_gram13_run (by decide +kernel)

private def box13302_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_14_gram12_right.bind (run row13302Orientation.signs 32 0xa261a23121306120321021a6a265604363a2a562a231213061203210a26521a36043a56260526340a2302130321050a6a26521a3a562605232a050a6a265a562605263a0a23050a6a043a031))).map Grid.toRows)
private def box13302_14_gram14_run0 : Option (Grid 12) := box13302_14_gram14_run0Rows.map Grid.ofRows
private theorem box13302_14_gram14_run0_eq : (box13302_14_gram12_right.bind (run row13302Orientation.signs 32 0xa261a23121306120321021a6a265604363a2a562a231213061203210a26521a36043a56260526340a2302130321050a6a26521a3a562605232a050a6a265a562605263a0a23050a6a043a031)) = box13302_14_gram14_run0 := by decide +kernel

private def box13302_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_14_gram14_run0.bind (run row13302Orientation.signs 6 0xa261a23121306120321021a6))).map Grid.toRows)
private def box13302_14_gram14_run32 : Option (Grid 12) := box13302_14_gram14_run32Rows.map Grid.ofRows
private theorem box13302_14_gram14_run32_eq : (box13302_14_gram14_run0.bind (run row13302Orientation.signs 6 0xa261a23121306120321021a6)) = box13302_14_gram14_run32 := by decide +kernel

private theorem box13302_14_gram14_run : box13302_14_gram12_right.bind (run row13302Orientation.signs 38 0xa261a23121306120321021a6a265604363a2a562a231213061203210a26521a36043a56260526340a2302130321050a6a26521a3a562605232a050a6a265a562605263a0a23050a6a043a031) = box13302_14_gram14_run32 :=
  run_from_eq row13302Orientation.signs 32 6 0xa261a23121306120321021a6a265604363a2a562a231213061203210a26521a36043a56260526340a2302130321050a6a26521a3a562605232a050a6a265a562605263a0a23050a6a043a031 box13302_14_gram14_run0_eq (box13302_14_gram14_run32_eq)

def box13302_14_gram14 : Tree 12 := .close 38 0xa261a23121306120321021a6a265604363a2a562a231213061203210a26521a36043a56260526340a2302130321050a6a26521a3a562605232a050a6a265a562605263a0a23050a6a043a031
private theorem box13302_14_gram14_checked : box13302_14_gram14.checkToFrom row13302Orientation.signs (fun _ => false) box13302_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box13302_14_gram14_run (by decide +kernel)

def box13302_14_gram12 : Tree 12 := .split 4 0xa26563a4a5434031 3 10 (-49736700102759) box13302_14_gram13 box13302_14_gram14
private theorem box13302_14_gram12_checked : box13302_14_gram12.checkToFrom row13302Orientation.signs (fun _ => false) box13302_14_gram11_left = true :=
  Tree.checkToFrom_split_eq box13302_14_gram12_run box13302_14_gram12_left_eq box13302_14_gram12_right_eq box13302_14_gram13_checked box13302_14_gram14_checked

private def box13302_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_14_gram11_right.bind (run row13302Orientation.signs 14 0x40636042603263404210604363a02130a0313240421063a4a0414031))).map Grid.toRows)
private def box13302_14_gram15_run0 : Option (Grid 12) := box13302_14_gram15_run0Rows.map Grid.ofRows
private theorem box13302_14_gram15_run0_eq : (box13302_14_gram11_right.bind (run row13302Orientation.signs 14 0x40636042603263404210604363a02130a0313240421063a4a0414031)) = box13302_14_gram15_run0 := by decide +kernel

private theorem box13302_14_gram15_run : box13302_14_gram11_right.bind (run row13302Orientation.signs 14 0x40636042603263404210604363a02130a0313240421063a4a0414031) = box13302_14_gram15_run0 :=
  box13302_14_gram15_run0_eq

def box13302_14_gram15 : Tree 12 := .close 14 0x40636042603263404210604363a02130a0313240421063a4a0414031
private theorem box13302_14_gram15_checked : box13302_14_gram15.checkToFrom row13302Orientation.signs (fun _ => false) box13302_14_gram11_right = true :=
  Tree.checkToFrom_close_eq box13302_14_gram15_run (by decide +kernel)

def box13302_14_gram11 : Tree 12 := .split 0 0x0 3 4 (67903773022049) box13302_14_gram12 box13302_14_gram15
private theorem box13302_14_gram11_checked : box13302_14_gram11.checkToFrom row13302Orientation.signs (fun _ => false) box13302_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box13302_14_gram11_run box13302_14_gram11_left_eq box13302_14_gram11_right_eq box13302_14_gram12_checked box13302_14_gram15_checked

def box13302_14_gram5 : Tree 12 := .split 0 0x0 3 10 (-70695037946808) box13302_14_gram6 box13302_14_gram11
private theorem box13302_14_gram5_checked : box13302_14_gram5.checkToFrom row13302Orientation.signs (fun _ => false) box13302_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box13302_14_gram5_run box13302_14_gram5_left_eq box13302_14_gram5_right_eq box13302_14_gram6_checked box13302_14_gram11_checked

private def box13302_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_14_gram4_right.bind (run row13302Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13302_14_gram16_run0 : Option (Grid 12) := box13302_14_gram16_run0Rows.map Grid.ofRows
private theorem box13302_14_gram16_run0_eq : (box13302_14_gram4_right.bind (run row13302Orientation.signs 1 0x3041)) = box13302_14_gram16_run0 := by decide +kernel

private theorem box13302_14_gram16_run : box13302_14_gram4_right.bind (run row13302Orientation.signs 1 0x3041) = box13302_14_gram16_run0 :=
  box13302_14_gram16_run0_eq

def box13302_14_gram16 : Tree 12 := .close 1 0x3041
private theorem box13302_14_gram16_checked : box13302_14_gram16.checkToFrom row13302Orientation.signs (fun _ => false) box13302_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box13302_14_gram16_run (by decide +kernel)

def box13302_14_gram4 : Tree 12 := .split 0 0x0 3 4 (107029183785389) box13302_14_gram5 box13302_14_gram16
private theorem box13302_14_gram4_checked : box13302_14_gram4.checkToFrom row13302Orientation.signs (fun _ => false) box13302_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box13302_14_gram4_run box13302_14_gram4_left_eq box13302_14_gram4_right_eq box13302_14_gram5_checked box13302_14_gram16_checked

def box13302_14_gram0 : Tree 12 := .split 14 0x32106052213032105062605221303210428561a4a083506260522130 3 10 (-112611713634906) box13302_14_gram1 box13302_14_gram4
private theorem box13302_14_gram0_checked : box13302_14_gram0.checkToFrom row13302Orientation.signs (fun _ => false) box13302_14_start = true :=
  Tree.checkToFrom_split_eq box13302_14_gram0_run box13302_14_gram0_left_eq box13302_14_gram0_right_eq box13302_14_gram1_checked box13302_14_gram4_checked

def box13302_14 : CoherenceTree 12 := .box box13302_14_gram0

theorem box13302_14_checked : box13302_14.withAngles row13302Pattern row13302Orientation.signs row13302Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13302Pattern) (s := row13302Orientation.signs) (cuts := row13302Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box13302_14_gram0)
    box13302_14_start_eq box13302_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
