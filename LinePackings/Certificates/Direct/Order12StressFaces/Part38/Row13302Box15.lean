module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13302Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13302Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13302 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13302_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13302Pattern row13302Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box13302_15_start : Option (Grid 12) := box13302_15_startRows.map Grid.ofRows
private theorem box13302_15_start_eq : (some (angleStart row13302Pattern row13302Cuts (209329421742506, 209698857649439))) = box13302_15_start := by decide +kernel

private def box13302_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_15_start.bind (run row13302Orientation.signs 14 0x32106052213032105062605221303210428561a4a083506221303210))).map Grid.toRows)
private def box13302_15_gram0_run0 : Option (Grid 12) := box13302_15_gram0_run0Rows.map Grid.ofRows
private theorem box13302_15_gram0_run0_eq : (box13302_15_start.bind (run row13302Orientation.signs 14 0x32106052213032105062605221303210428561a4a083506221303210)) = box13302_15_gram0_run0 := by decide +kernel

private theorem box13302_15_gram0_run : box13302_15_start.bind (run row13302Orientation.signs 14 0x32106052213032105062605221303210428561a4a083506221303210) = box13302_15_gram0_run0 :=
  box13302_15_gram0_run0_eq

private def box13302_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_15_gram0_run0 0 0 3 10 (-112202732696810) false).map Grid.toRows)
private def box13302_15_gram0_left : Option (Grid 12) := box13302_15_gram0_leftRows.map Grid.ofRows
private theorem box13302_15_gram0_left_eq : splitChild? row13302Orientation.signs box13302_15_gram0_run0 0 0 3 10 (-112202732696810) false = box13302_15_gram0_left := by decide +kernel

private def box13302_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_15_gram0_run0 0 0 3 10 (-112202732696810) true).map Grid.toRows)
private def box13302_15_gram0_right : Option (Grid 12) := box13302_15_gram0_rightRows.map Grid.ofRows
private theorem box13302_15_gram0_right_eq : splitChild? row13302Orientation.signs box13302_15_gram0_run0 0 0 3 10 (-112202732696810) true = box13302_15_gram0_right := by decide +kernel

private def box13302_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_15_gram0_left.bind (run row13302Orientation.signs 32 0x30414360634063a44063604360526380864060a3a082506260524031a89460a3a0825062a03184a943a5a894a39460a3a543a082a03184a943a5a26563a4a894a394a54384a963b543a5a8b3a543b3a743a5a39484a3a083ba43a54343a1))).map Grid.toRows)
private def box13302_15_gram1_run0 : Option (Grid 12) := box13302_15_gram1_run0Rows.map Grid.ofRows
private theorem box13302_15_gram1_run0_eq : (box13302_15_gram0_left.bind (run row13302Orientation.signs 32 0x30414360634063a44063604360526380864060a3a082506260524031a89460a3a0825062a03184a943a5a894a39460a3a543a082a03184a943a5a26563a4a894a394a54384a963b543a5a8b3a543b3a743a5a39484a3a083ba43a54343a1)) = box13302_15_gram1_run0 := by decide +kernel

private def box13302_15_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_15_gram1_run0.bind (run row13302Orientation.signs 15 0x30414360634063a44063604360526380864060a3a082506260524031a894))).map Grid.toRows)
private def box13302_15_gram1_run32 : Option (Grid 12) := box13302_15_gram1_run32Rows.map Grid.ofRows
private theorem box13302_15_gram1_run32_eq : (box13302_15_gram1_run0.bind (run row13302Orientation.signs 15 0x30414360634063a44063604360526380864060a3a082506260524031a894)) = box13302_15_gram1_run32 := by decide +kernel

private theorem box13302_15_gram1_run : box13302_15_gram0_left.bind (run row13302Orientation.signs 47 0x30414360634063a44063604360526380864060a3a082506260524031a89460a3a0825062a03184a943a5a894a39460a3a543a082a03184a943a5a26563a4a894a394a54384a963b543a5a8b3a543b3a743a5a39484a3a083ba43a54343a1) = box13302_15_gram1_run32 :=
  run_from_eq row13302Orientation.signs 32 15 0x30414360634063a44063604360526380864060a3a082506260524031a89460a3a0825062a03184a943a5a894a39460a3a543a082a03184a943a5a26563a4a894a394a54384a963b543a5a8b3a543b3a743a5a39484a3a083ba43a54343a1 box13302_15_gram1_run0_eq (box13302_15_gram1_run32_eq)

def box13302_15_gram1 : Tree 12 := .close 47 0x30414360634063a44063604360526380864060a3a082506260524031a89460a3a0825062a03184a943a5a894a39460a3a543a082a03184a943a5a26563a4a894a394a54384a963b543a5a8b3a543b3a743a5a39484a3a083ba43a54343a1
private theorem box13302_15_gram1_checked : box13302_15_gram1.checkToFrom row13302Orientation.signs (fun _ => false) box13302_15_gram0_left = true :=
  Tree.checkToFrom_close_eq box13302_15_gram1_run (by decide +kernel)

private theorem box13302_15_gram2_run : box13302_15_gram0_right.bind (run row13302Orientation.signs 0 0x0) = box13302_15_gram0_right :=
  run_from_zero row13302Orientation.signs 0 box13302_15_gram0_right

private def box13302_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_15_gram0_right 0 0 3 4 (107157470436225) false).map Grid.toRows)
private def box13302_15_gram2_left : Option (Grid 12) := box13302_15_gram2_leftRows.map Grid.ofRows
private theorem box13302_15_gram2_left_eq : splitChild? row13302Orientation.signs box13302_15_gram0_right 0 0 3 4 (107157470436225) false = box13302_15_gram2_left := by decide +kernel

private def box13302_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_15_gram0_right 0 0 3 4 (107157470436225) true).map Grid.toRows)
private def box13302_15_gram2_right : Option (Grid 12) := box13302_15_gram2_rightRows.map Grid.ofRows
private theorem box13302_15_gram2_right_eq : splitChild? row13302Orientation.signs box13302_15_gram0_right 0 0 3 4 (107157470436225) true = box13302_15_gram2_right := by decide +kernel

private theorem box13302_15_gram3_run : box13302_15_gram2_left.bind (run row13302Orientation.signs 0 0x0) = box13302_15_gram2_left :=
  run_from_zero row13302Orientation.signs 0 box13302_15_gram2_left

private def box13302_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_15_gram2_left 0 0 3 10 (-71039552325206) false).map Grid.toRows)
private def box13302_15_gram3_left : Option (Grid 12) := box13302_15_gram3_leftRows.map Grid.ofRows
private theorem box13302_15_gram3_left_eq : splitChild? row13302Orientation.signs box13302_15_gram2_left 0 0 3 10 (-71039552325206) false = box13302_15_gram3_left := by decide +kernel

private def box13302_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_15_gram2_left 0 0 3 10 (-71039552325206) true).map Grid.toRows)
private def box13302_15_gram3_right : Option (Grid 12) := box13302_15_gram3_rightRows.map Grid.ofRows
private theorem box13302_15_gram3_right_eq : splitChild? row13302Orientation.signs box13302_15_gram2_left 0 0 3 10 (-71039552325206) true = box13302_15_gram3_right := by decide +kernel

private def box13302_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_15_gram3_left.bind (run row13302Orientation.signs 2 0x84a9a083))).map Grid.toRows)
private def box13302_15_gram4_run0 : Option (Grid 12) := box13302_15_gram4_run0Rows.map Grid.ofRows
private theorem box13302_15_gram4_run0_eq : (box13302_15_gram3_left.bind (run row13302Orientation.signs 2 0x84a9a083)) = box13302_15_gram4_run0 := by decide +kernel

private theorem box13302_15_gram4_run : box13302_15_gram3_left.bind (run row13302Orientation.signs 2 0x84a9a083) = box13302_15_gram4_run0 :=
  box13302_15_gram4_run0_eq

private def box13302_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_15_gram4_run0 0 0 3 4 (68516921194913) false).map Grid.toRows)
private def box13302_15_gram4_left : Option (Grid 12) := box13302_15_gram4_leftRows.map Grid.ofRows
private theorem box13302_15_gram4_left_eq : splitChild? row13302Orientation.signs box13302_15_gram4_run0 0 0 3 4 (68516921194913) false = box13302_15_gram4_left := by decide +kernel

private def box13302_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_15_gram4_run0 0 0 3 4 (68516921194913) true).map Grid.toRows)
private def box13302_15_gram4_right : Option (Grid 12) := box13302_15_gram4_rightRows.map Grid.ofRows
private theorem box13302_15_gram4_right_eq : splitChild? row13302Orientation.signs box13302_15_gram4_run0 0 0 3 4 (68516921194913) true = box13302_15_gram4_right := by decide +kernel

private def box13302_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_15_gram4_left.bind (run row13302Orientation.signs 3 0x864063a44031))).map Grid.toRows)
private def box13302_15_gram5_run0 : Option (Grid 12) := box13302_15_gram5_run0Rows.map Grid.ofRows
private theorem box13302_15_gram5_run0_eq : (box13302_15_gram4_left.bind (run row13302Orientation.signs 3 0x864063a44031)) = box13302_15_gram5_run0 := by decide +kernel

private theorem box13302_15_gram5_run : box13302_15_gram4_left.bind (run row13302Orientation.signs 3 0x864063a44031) = box13302_15_gram5_run0 :=
  box13302_15_gram5_run0_eq

private def box13302_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_15_gram5_run0 0 0 3 10 (-91621142511008) false).map Grid.toRows)
private def box13302_15_gram5_left : Option (Grid 12) := box13302_15_gram5_leftRows.map Grid.ofRows
private theorem box13302_15_gram5_left_eq : splitChild? row13302Orientation.signs box13302_15_gram5_run0 0 0 3 10 (-91621142511008) false = box13302_15_gram5_left := by decide +kernel

private def box13302_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_15_gram5_run0 0 0 3 10 (-91621142511008) true).map Grid.toRows)
private def box13302_15_gram5_right : Option (Grid 12) := box13302_15_gram5_rightRows.map Grid.ofRows
private theorem box13302_15_gram5_right_eq : splitChild? row13302Orientation.signs box13302_15_gram5_run0 0 0 3 10 (-91621142511008) true = box13302_15_gram5_right := by decide +kernel

private def box13302_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_15_gram5_left.bind (run row13302Orientation.signs 14 0x6430605263a0506260526043506263a060a3a03163a4635454a3a083))).map Grid.toRows)
private def box13302_15_gram6_run0 : Option (Grid 12) := box13302_15_gram6_run0Rows.map Grid.ofRows
private theorem box13302_15_gram6_run0_eq : (box13302_15_gram5_left.bind (run row13302Orientation.signs 14 0x6430605263a0506260526043506263a060a3a03163a4635454a3a083)) = box13302_15_gram6_run0 := by decide +kernel

private theorem box13302_15_gram6_run : box13302_15_gram5_left.bind (run row13302Orientation.signs 14 0x6430605263a0506260526043506263a060a3a03163a4635454a3a083) = box13302_15_gram6_run0 :=
  box13302_15_gram6_run0_eq

def box13302_15_gram6 : Tree 12 := .close 14 0x6430605263a0506260526043506263a060a3a03163a4635454a3a083
private theorem box13302_15_gram6_checked : box13302_15_gram6.checkToFrom row13302Orientation.signs (fun _ => false) box13302_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box13302_15_gram6_run (by decide +kernel)

private def box13302_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_15_gram5_right.bind (run row13302Orientation.signs 13 0x6130631060855062605261308620604350626340604363a0a031))).map Grid.toRows)
private def box13302_15_gram7_run0 : Option (Grid 12) := box13302_15_gram7_run0Rows.map Grid.ofRows
private theorem box13302_15_gram7_run0_eq : (box13302_15_gram5_right.bind (run row13302Orientation.signs 13 0x6130631060855062605261308620604350626340604363a0a031)) = box13302_15_gram7_run0 := by decide +kernel

private theorem box13302_15_gram7_run : box13302_15_gram5_right.bind (run row13302Orientation.signs 13 0x6130631060855062605261308620604350626340604363a0a031) = box13302_15_gram7_run0 :=
  box13302_15_gram7_run0_eq

def box13302_15_gram7 : Tree 12 := .close 13 0x6130631060855062605261308620604350626340604363a0a031
private theorem box13302_15_gram7_checked : box13302_15_gram7.checkToFrom row13302Orientation.signs (fun _ => false) box13302_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box13302_15_gram7_run (by decide +kernel)

def box13302_15_gram5 : Tree 12 := .split 3 0x864063a44031 3 10 (-91621142511008) box13302_15_gram6 box13302_15_gram7
private theorem box13302_15_gram5_checked : box13302_15_gram5.checkToFrom row13302Orientation.signs (fun _ => false) box13302_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box13302_15_gram5_run box13302_15_gram5_left_eq box13302_15_gram5_right_eq box13302_15_gram6_checked box13302_15_gram7_checked

private def box13302_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_15_gram4_right.bind (run row13302Orientation.signs 9 0x604360326380864063403240421063a44031))).map Grid.toRows)
private def box13302_15_gram8_run0 : Option (Grid 12) := box13302_15_gram8_run0Rows.map Grid.ofRows
private theorem box13302_15_gram8_run0_eq : (box13302_15_gram4_right.bind (run row13302Orientation.signs 9 0x604360326380864063403240421063a44031)) = box13302_15_gram8_run0 := by decide +kernel

private theorem box13302_15_gram8_run : box13302_15_gram4_right.bind (run row13302Orientation.signs 9 0x604360326380864063403240421063a44031) = box13302_15_gram8_run0 :=
  box13302_15_gram8_run0_eq

def box13302_15_gram8 : Tree 12 := .close 9 0x604360326380864063403240421063a44031
private theorem box13302_15_gram8_checked : box13302_15_gram8.checkToFrom row13302Orientation.signs (fun _ => false) box13302_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box13302_15_gram8_run (by decide +kernel)

def box13302_15_gram4 : Tree 12 := .split 2 0x84a9a083 3 4 (68516921194913) box13302_15_gram5 box13302_15_gram8
private theorem box13302_15_gram4_checked : box13302_15_gram4.checkToFrom row13302Orientation.signs (fun _ => false) box13302_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box13302_15_gram4_run box13302_15_gram4_left_eq box13302_15_gram4_right_eq box13302_15_gram5_checked box13302_15_gram8_checked

private theorem box13302_15_gram9_run : box13302_15_gram3_right.bind (run row13302Orientation.signs 0 0x0) = box13302_15_gram3_right :=
  run_from_zero row13302Orientation.signs 0 box13302_15_gram3_right

private def box13302_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_15_gram3_right 0 0 3 4 (68516921194913) false).map Grid.toRows)
private def box13302_15_gram9_left : Option (Grid 12) := box13302_15_gram9_leftRows.map Grid.ofRows
private theorem box13302_15_gram9_left_eq : splitChild? row13302Orientation.signs box13302_15_gram3_right 0 0 3 4 (68516921194913) false = box13302_15_gram9_left := by decide +kernel

private def box13302_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_15_gram3_right 0 0 3 4 (68516921194913) true).map Grid.toRows)
private def box13302_15_gram9_right : Option (Grid 12) := box13302_15_gram9_rightRows.map Grid.ofRows
private theorem box13302_15_gram9_right_eq : splitChild? row13302Orientation.signs box13302_15_gram3_right 0 0 3 4 (68516921194913) true = box13302_15_gram9_right := by decide +kernel

private def box13302_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_15_gram9_left.bind (run row13302Orientation.signs 3 0xa265a5434031))).map Grid.toRows)
private def box13302_15_gram10_run0 : Option (Grid 12) := box13302_15_gram10_run0Rows.map Grid.ofRows
private theorem box13302_15_gram10_run0_eq : (box13302_15_gram9_left.bind (run row13302Orientation.signs 3 0xa265a5434031)) = box13302_15_gram10_run0 := by decide +kernel

private theorem box13302_15_gram10_run : box13302_15_gram9_left.bind (run row13302Orientation.signs 3 0xa265a5434031) = box13302_15_gram10_run0 :=
  box13302_15_gram10_run0_eq

private def box13302_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_15_gram10_run0 0 0 3 10 (-50457962139404) false).map Grid.toRows)
private def box13302_15_gram10_left : Option (Grid 12) := box13302_15_gram10_leftRows.map Grid.ofRows
private theorem box13302_15_gram10_left_eq : splitChild? row13302Orientation.signs box13302_15_gram10_run0 0 0 3 10 (-50457962139404) false = box13302_15_gram10_left := by decide +kernel

private def box13302_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_15_gram10_run0 0 0 3 10 (-50457962139404) true).map Grid.toRows)
private def box13302_15_gram10_right : Option (Grid 12) := box13302_15_gram10_rightRows.map Grid.ofRows
private theorem box13302_15_gram10_right_eq : splitChild? row13302Orientation.signs box13302_15_gram10_run0 0 0 3 10 (-50457962139404) true = box13302_15_gram10_right := by decide +kernel

private def box13302_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_15_gram10_left.bind (run row13302Orientation.signs 29 0x6320631060855062605260316130862063106085506260528640613050626052604350626052634050a66043605263a050a6a03184a963a4a083))).map Grid.toRows)
private def box13302_15_gram11_run0 : Option (Grid 12) := box13302_15_gram11_run0Rows.map Grid.ofRows
private theorem box13302_15_gram11_run0_eq : (box13302_15_gram10_left.bind (run row13302Orientation.signs 29 0x6320631060855062605260316130862063106085506260528640613050626052604350626052634050a66043605263a050a6a03184a963a4a083)) = box13302_15_gram11_run0 := by decide +kernel

private theorem box13302_15_gram11_run : box13302_15_gram10_left.bind (run row13302Orientation.signs 29 0x6320631060855062605260316130862063106085506260528640613050626052604350626052634050a66043605263a050a6a03184a963a4a083) = box13302_15_gram11_run0 :=
  box13302_15_gram11_run0_eq

def box13302_15_gram11 : Tree 12 := .close 29 0x6320631060855062605260316130862063106085506260528640613050626052604350626052634050a66043605263a050a6a03184a963a4a083
private theorem box13302_15_gram11_checked : box13302_15_gram11.checkToFrom row13302Orientation.signs (fun _ => false) box13302_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box13302_15_gram11_run (by decide +kernel)

private def box13302_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_15_gram10_right.bind (run row13302Orientation.signs 24 0x4398843242a1a2312130321021a321303210a26521a3a562a2303210a26521a3a56232a0a265a562a23093a4a043a031))).map Grid.toRows)
private def box13302_15_gram12_run0 : Option (Grid 12) := box13302_15_gram12_run0Rows.map Grid.ofRows
private theorem box13302_15_gram12_run0_eq : (box13302_15_gram10_right.bind (run row13302Orientation.signs 24 0x4398843242a1a2312130321021a321303210a26521a3a562a2303210a26521a3a56232a0a265a562a23093a4a043a031)) = box13302_15_gram12_run0 := by decide +kernel

private theorem box13302_15_gram12_run : box13302_15_gram10_right.bind (run row13302Orientation.signs 24 0x4398843242a1a2312130321021a321303210a26521a3a562a2303210a26521a3a56232a0a265a562a23093a4a043a031) = box13302_15_gram12_run0 :=
  box13302_15_gram12_run0_eq

def box13302_15_gram12 : Tree 12 := .close 24 0x4398843242a1a2312130321021a321303210a26521a3a562a2303210a26521a3a56232a0a265a562a23093a4a043a031
private theorem box13302_15_gram12_checked : box13302_15_gram12.checkToFrom row13302Orientation.signs (fun _ => false) box13302_15_gram10_right = true :=
  Tree.checkToFrom_close_eq box13302_15_gram12_run (by decide +kernel)

def box13302_15_gram10 : Tree 12 := .split 3 0xa265a5434031 3 10 (-50457962139404) box13302_15_gram11 box13302_15_gram12
private theorem box13302_15_gram10_checked : box13302_15_gram10.checkToFrom row13302Orientation.signs (fun _ => false) box13302_15_gram9_left = true :=
  Tree.checkToFrom_split_eq box13302_15_gram10_run box13302_15_gram10_left_eq box13302_15_gram10_right_eq box13302_15_gram11_checked box13302_15_gram12_checked

private def box13302_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_15_gram9_right.bind (run row13302Orientation.signs 18 0x4063604260326340324042106043605263a0213050a6a0313240421063a4a543a0414031))).map Grid.toRows)
private def box13302_15_gram13_run0 : Option (Grid 12) := box13302_15_gram13_run0Rows.map Grid.ofRows
private theorem box13302_15_gram13_run0_eq : (box13302_15_gram9_right.bind (run row13302Orientation.signs 18 0x4063604260326340324042106043605263a0213050a6a0313240421063a4a543a0414031)) = box13302_15_gram13_run0 := by decide +kernel

private theorem box13302_15_gram13_run : box13302_15_gram9_right.bind (run row13302Orientation.signs 18 0x4063604260326340324042106043605263a0213050a6a0313240421063a4a543a0414031) = box13302_15_gram13_run0 :=
  box13302_15_gram13_run0_eq

def box13302_15_gram13 : Tree 12 := .close 18 0x4063604260326340324042106043605263a0213050a6a0313240421063a4a543a0414031
private theorem box13302_15_gram13_checked : box13302_15_gram13.checkToFrom row13302Orientation.signs (fun _ => false) box13302_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box13302_15_gram13_run (by decide +kernel)

def box13302_15_gram9 : Tree 12 := .split 0 0x0 3 4 (68516921194913) box13302_15_gram10 box13302_15_gram13
private theorem box13302_15_gram9_checked : box13302_15_gram9.checkToFrom row13302Orientation.signs (fun _ => false) box13302_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box13302_15_gram9_run box13302_15_gram9_left_eq box13302_15_gram9_right_eq box13302_15_gram10_checked box13302_15_gram13_checked

def box13302_15_gram3 : Tree 12 := .split 0 0x0 3 10 (-71039552325206) box13302_15_gram4 box13302_15_gram9
private theorem box13302_15_gram3_checked : box13302_15_gram3.checkToFrom row13302Orientation.signs (fun _ => false) box13302_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box13302_15_gram3_run box13302_15_gram3_left_eq box13302_15_gram3_right_eq box13302_15_gram4_checked box13302_15_gram9_checked

private def box13302_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_15_gram2_right.bind (run row13302Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13302_15_gram14_run0 : Option (Grid 12) := box13302_15_gram14_run0Rows.map Grid.ofRows
private theorem box13302_15_gram14_run0_eq : (box13302_15_gram2_right.bind (run row13302Orientation.signs 1 0x3041)) = box13302_15_gram14_run0 := by decide +kernel

private theorem box13302_15_gram14_run : box13302_15_gram2_right.bind (run row13302Orientation.signs 1 0x3041) = box13302_15_gram14_run0 :=
  box13302_15_gram14_run0_eq

def box13302_15_gram14 : Tree 12 := .close 1 0x3041
private theorem box13302_15_gram14_checked : box13302_15_gram14.checkToFrom row13302Orientation.signs (fun _ => false) box13302_15_gram2_right = true :=
  Tree.checkToFrom_close_eq box13302_15_gram14_run (by decide +kernel)

def box13302_15_gram2 : Tree 12 := .split 0 0x0 3 4 (107157470436225) box13302_15_gram3 box13302_15_gram14
private theorem box13302_15_gram2_checked : box13302_15_gram2.checkToFrom row13302Orientation.signs (fun _ => false) box13302_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box13302_15_gram2_run box13302_15_gram2_left_eq box13302_15_gram2_right_eq box13302_15_gram3_checked box13302_15_gram14_checked

def box13302_15_gram0 : Tree 12 := .split 14 0x32106052213032105062605221303210428561a4a083506221303210 3 10 (-112202732696810) box13302_15_gram1 box13302_15_gram2
private theorem box13302_15_gram0_checked : box13302_15_gram0.checkToFrom row13302Orientation.signs (fun _ => false) box13302_15_start = true :=
  Tree.checkToFrom_split_eq box13302_15_gram0_run box13302_15_gram0_left_eq box13302_15_gram0_right_eq box13302_15_gram1_checked box13302_15_gram2_checked

def box13302_15 : CoherenceTree 12 := .box box13302_15_gram0

theorem box13302_15_checked : box13302_15.withAngles row13302Pattern row13302Orientation.signs row13302Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13302Pattern) (s := row13302Orientation.signs) (cuts := row13302Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box13302_15_gram0)
    box13302_15_start_eq box13302_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
