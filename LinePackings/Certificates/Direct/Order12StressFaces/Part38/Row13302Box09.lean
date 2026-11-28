module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13302Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13302Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13302 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13302_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13302Pattern row13302Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box13302_9_start : Option (Grid 12) := box13302_9_startRows.map Grid.ofRows
private theorem box13302_9_start_eq : (some (angleStart row13302Pattern row13302Cuts (207112806300908, 207482242207841))) = box13302_9_start := by decide +kernel

private def box13302_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_9_start.bind (run row13302Orientation.signs 16 0x60525062605221303210506260522130321050626052213084a9428561a4a083))).map Grid.toRows)
private def box13302_9_gram0_run0 : Option (Grid 12) := box13302_9_gram0_run0Rows.map Grid.ofRows
private theorem box13302_9_gram0_run0_eq : (box13302_9_start.bind (run row13302Orientation.signs 16 0x60525062605221303210506260522130321050626052213084a9428561a4a083)) = box13302_9_gram0_run0 := by decide +kernel

private theorem box13302_9_gram0_run : box13302_9_start.bind (run row13302Orientation.signs 16 0x60525062605221303210506260522130321050626052213084a9428561a4a083) = box13302_9_gram0_run0 :=
  box13302_9_gram0_run0_eq

private def box13302_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_9_gram0_run0 0 0 3 10 (-114554523230125) false).map Grid.toRows)
private def box13302_9_gram0_left : Option (Grid 12) := box13302_9_gram0_leftRows.map Grid.ofRows
private theorem box13302_9_gram0_left_eq : splitChild? row13302Orientation.signs box13302_9_gram0_run0 0 0 3 10 (-114554523230125) false = box13302_9_gram0_left := by decide +kernel

private def box13302_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_9_gram0_run0 0 0 3 10 (-114554523230125) true).map Grid.toRows)
private def box13302_9_gram0_right : Option (Grid 12) := box13302_9_gram0_rightRows.map Grid.ofRows
private theorem box13302_9_gram0_right_eq : splitChild? row13302Orientation.signs box13302_9_gram0_run0 0 0 3 10 (-114554523230125) true = box13302_9_gram0_right := by decide +kernel

private def box13302_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_9_gram0_left.bind (run row13302Orientation.signs 24 0x60525062605263a4a39460845062403143a5608481a3a543403184a943a5a8b3a543b3a743a5a39484a3ba43a54343a1))).map Grid.toRows)
private def box13302_9_gram1_run0 : Option (Grid 12) := box13302_9_gram1_run0Rows.map Grid.ofRows
private theorem box13302_9_gram1_run0_eq : (box13302_9_gram0_left.bind (run row13302Orientation.signs 24 0x60525062605263a4a39460845062403143a5608481a3a543403184a943a5a8b3a543b3a743a5a39484a3ba43a54343a1)) = box13302_9_gram1_run0 := by decide +kernel

private theorem box13302_9_gram1_run : box13302_9_gram0_left.bind (run row13302Orientation.signs 24 0x60525062605263a4a39460845062403143a5608481a3a543403184a943a5a8b3a543b3a743a5a39484a3ba43a54343a1) = box13302_9_gram1_run0 :=
  box13302_9_gram1_run0_eq

private def box13302_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_9_gram1_run0 0 0 3 4 (60677266619045) false).map Grid.toRows)
private def box13302_9_gram1_left : Option (Grid 12) := box13302_9_gram1_leftRows.map Grid.ofRows
private theorem box13302_9_gram1_left_eq : splitChild? row13302Orientation.signs box13302_9_gram1_run0 0 0 3 4 (60677266619045) false = box13302_9_gram1_left := by decide +kernel

private def box13302_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_9_gram1_run0 0 0 3 4 (60677266619045) true).map Grid.toRows)
private def box13302_9_gram1_right : Option (Grid 12) := box13302_9_gram1_rightRows.map Grid.ofRows
private theorem box13302_9_gram1_right_eq : splitChild? row13302Orientation.signs box13302_9_gram1_run0 0 0 3 4 (60677266619045) true = box13302_9_gram1_right := by decide +kernel

private def box13302_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_9_gram1_left.bind (run row13302Orientation.signs 8 0x63806340862063a46043403163808640))).map Grid.toRows)
private def box13302_9_gram2_run0 : Option (Grid 12) := box13302_9_gram2_run0Rows.map Grid.ofRows
private theorem box13302_9_gram2_run0_eq : (box13302_9_gram1_left.bind (run row13302Orientation.signs 8 0x63806340862063a46043403163808640)) = box13302_9_gram2_run0 := by decide +kernel

private theorem box13302_9_gram2_run : box13302_9_gram1_left.bind (run row13302Orientation.signs 8 0x63806340862063a46043403163808640) = box13302_9_gram2_run0 :=
  box13302_9_gram2_run0_eq

def box13302_9_gram2 : Tree 12 := .close 8 0x63806340862063a46043403163808640
private theorem box13302_9_gram2_checked : box13302_9_gram2.checkToFrom row13302Orientation.signs (fun _ => false) box13302_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box13302_9_gram2_run (by decide +kernel)

private def box13302_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_9_gram1_right.bind (run row13302Orientation.signs 11 0x806586a4a8945064605484a354a38043843140318640))).map Grid.toRows)
private def box13302_9_gram3_run0 : Option (Grid 12) := box13302_9_gram3_run0Rows.map Grid.ofRows
private theorem box13302_9_gram3_run0_eq : (box13302_9_gram1_right.bind (run row13302Orientation.signs 11 0x806586a4a8945064605484a354a38043843140318640)) = box13302_9_gram3_run0 := by decide +kernel

private theorem box13302_9_gram3_run : box13302_9_gram1_right.bind (run row13302Orientation.signs 11 0x806586a4a8945064605484a354a38043843140318640) = box13302_9_gram3_run0 :=
  box13302_9_gram3_run0_eq

def box13302_9_gram3 : Tree 12 := .close 11 0x806586a4a8945064605484a354a38043843140318640
private theorem box13302_9_gram3_checked : box13302_9_gram3.checkToFrom row13302Orientation.signs (fun _ => false) box13302_9_gram1_right = true :=
  Tree.checkToFrom_close_eq box13302_9_gram3_run (by decide +kernel)

def box13302_9_gram1 : Tree 12 := .split 24 0x60525062605263a4a39460845062403143a5608481a3a543403184a943a5a8b3a543b3a743a5a39484a3ba43a54343a1 3 4 (60677266619045) box13302_9_gram2 box13302_9_gram3
private theorem box13302_9_gram1_checked : box13302_9_gram1.checkToFrom row13302Orientation.signs (fun _ => false) box13302_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box13302_9_gram1_run box13302_9_gram1_left_eq box13302_9_gram1_right_eq box13302_9_gram2_checked box13302_9_gram3_checked

private theorem box13302_9_gram4_run : box13302_9_gram0_right.bind (run row13302Orientation.signs 0 0x0) = box13302_9_gram0_right :=
  run_from_zero row13302Orientation.signs 0 box13302_9_gram0_right

private def box13302_9_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_9_gram0_right 0 0 3 4 (106298422839242) false).map Grid.toRows)
private def box13302_9_gram4_left : Option (Grid 12) := box13302_9_gram4_leftRows.map Grid.ofRows
private theorem box13302_9_gram4_left_eq : splitChild? row13302Orientation.signs box13302_9_gram0_right 0 0 3 4 (106298422839242) false = box13302_9_gram4_left := by decide +kernel

private def box13302_9_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_9_gram0_right 0 0 3 4 (106298422839242) true).map Grid.toRows)
private def box13302_9_gram4_right : Option (Grid 12) := box13302_9_gram4_rightRows.map Grid.ofRows
private theorem box13302_9_gram4_right_eq : splitChild? row13302Orientation.signs box13302_9_gram0_right 0 0 3 4 (106298422839242) true = box13302_9_gram4_right := by decide +kernel

private theorem box13302_9_gram5_run : box13302_9_gram4_left.bind (run row13302Orientation.signs 0 0x0) = box13302_9_gram4_left :=
  run_from_zero row13302Orientation.signs 0 box13302_9_gram4_left

private def box13302_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_9_gram4_left 0 0 3 10 (-68935965046020) false).map Grid.toRows)
private def box13302_9_gram5_left : Option (Grid 12) := box13302_9_gram5_leftRows.map Grid.ofRows
private theorem box13302_9_gram5_left_eq : splitChild? row13302Orientation.signs box13302_9_gram4_left 0 0 3 10 (-68935965046020) false = box13302_9_gram5_left := by decide +kernel

private def box13302_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_9_gram4_left 0 0 3 10 (-68935965046020) true).map Grid.toRows)
private def box13302_9_gram5_right : Option (Grid 12) := box13302_9_gram5_rightRows.map Grid.ofRows
private theorem box13302_9_gram5_right_eq : splitChild? row13302Orientation.signs box13302_9_gram4_left 0 0 3 10 (-68935965046020) true = box13302_9_gram5_right := by decide +kernel

private def box13302_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_9_gram5_left.bind (run row13302Orientation.signs 1 0xa083))).map Grid.toRows)
private def box13302_9_gram6_run0 : Option (Grid 12) := box13302_9_gram6_run0Rows.map Grid.ofRows
private theorem box13302_9_gram6_run0_eq : (box13302_9_gram5_left.bind (run row13302Orientation.signs 1 0xa083)) = box13302_9_gram6_run0 := by decide +kernel

private theorem box13302_9_gram6_run : box13302_9_gram5_left.bind (run row13302Orientation.signs 1 0xa083) = box13302_9_gram6_run0 :=
  box13302_9_gram6_run0_eq

private def box13302_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_9_gram6_run0 0 0 3 4 (64807914850578) false).map Grid.toRows)
private def box13302_9_gram6_left : Option (Grid 12) := box13302_9_gram6_leftRows.map Grid.ofRows
private theorem box13302_9_gram6_left_eq : splitChild? row13302Orientation.signs box13302_9_gram6_run0 0 0 3 4 (64807914850578) false = box13302_9_gram6_left := by decide +kernel

private def box13302_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_9_gram6_run0 0 0 3 4 (64807914850578) true).map Grid.toRows)
private def box13302_9_gram6_right : Option (Grid 12) := box13302_9_gram6_rightRows.map Grid.ofRows
private theorem box13302_9_gram6_right_eq : splitChild? row13302Orientation.signs box13302_9_gram6_run0 0 0 3 4 (64807914850578) true = box13302_9_gram6_right := by decide +kernel

private def box13302_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_9_gram6_left.bind (run row13302Orientation.signs 4 0x6380864063a44031))).map Grid.toRows)
private def box13302_9_gram7_run0 : Option (Grid 12) := box13302_9_gram7_run0Rows.map Grid.ofRows
private theorem box13302_9_gram7_run0_eq : (box13302_9_gram6_left.bind (run row13302Orientation.signs 4 0x6380864063a44031)) = box13302_9_gram7_run0 := by decide +kernel

private theorem box13302_9_gram7_run : box13302_9_gram6_left.bind (run row13302Orientation.signs 4 0x6380864063a44031) = box13302_9_gram7_run0 :=
  box13302_9_gram7_run0_eq

private def box13302_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_9_gram7_run0 0 0 3 10 (-91745244138073) false).map Grid.toRows)
private def box13302_9_gram7_left : Option (Grid 12) := box13302_9_gram7_leftRows.map Grid.ofRows
private theorem box13302_9_gram7_left_eq : splitChild? row13302Orientation.signs box13302_9_gram7_run0 0 0 3 10 (-91745244138073) false = box13302_9_gram7_left := by decide +kernel

private def box13302_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_9_gram7_run0 0 0 3 10 (-91745244138073) true).map Grid.toRows)
private def box13302_9_gram7_right : Option (Grid 12) := box13302_9_gram7_rightRows.map Grid.ofRows
private theorem box13302_9_gram7_right_eq : splitChild? row13302Orientation.signs box13302_9_gram7_run0 0 0 3 10 (-91745244138073) true = box13302_9_gram7_right := by decide +kernel

private def box13302_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_9_gram7_left.bind (run row13302Orientation.signs 19 0x6130631060855062605263a0613086206043506263a060a3a0316380864084a963a4a083a831))).map Grid.toRows)
private def box13302_9_gram8_run0 : Option (Grid 12) := box13302_9_gram8_run0Rows.map Grid.ofRows
private theorem box13302_9_gram8_run0_eq : (box13302_9_gram7_left.bind (run row13302Orientation.signs 19 0x6130631060855062605263a0613086206043506263a060a3a0316380864084a963a4a083a831)) = box13302_9_gram8_run0 := by decide +kernel

private theorem box13302_9_gram8_run : box13302_9_gram7_left.bind (run row13302Orientation.signs 19 0x6130631060855062605263a0613086206043506263a060a3a0316380864084a963a4a083a831) = box13302_9_gram8_run0 :=
  box13302_9_gram8_run0_eq

def box13302_9_gram8 : Tree 12 := .close 19 0x6130631060855062605263a0613086206043506263a060a3a0316380864084a963a4a083a831
private theorem box13302_9_gram8_checked : box13302_9_gram8.checkToFrom row13302Orientation.signs (fun _ => false) box13302_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box13302_9_gram8_run (by decide +kernel)

private def box13302_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_9_gram7_right.bind (run row13302Orientation.signs 14 0x8065506260526031613086205062605263406043506263a060a3a031))).map Grid.toRows)
private def box13302_9_gram9_run0 : Option (Grid 12) := box13302_9_gram9_run0Rows.map Grid.ofRows
private theorem box13302_9_gram9_run0_eq : (box13302_9_gram7_right.bind (run row13302Orientation.signs 14 0x8065506260526031613086205062605263406043506263a060a3a031)) = box13302_9_gram9_run0 := by decide +kernel

private theorem box13302_9_gram9_run : box13302_9_gram7_right.bind (run row13302Orientation.signs 14 0x8065506260526031613086205062605263406043506263a060a3a031) = box13302_9_gram9_run0 :=
  box13302_9_gram9_run0_eq

def box13302_9_gram9 : Tree 12 := .close 14 0x8065506260526031613086205062605263406043506263a060a3a031
private theorem box13302_9_gram9_checked : box13302_9_gram9.checkToFrom row13302Orientation.signs (fun _ => false) box13302_9_gram7_right = true :=
  Tree.checkToFrom_close_eq box13302_9_gram9_run (by decide +kernel)

def box13302_9_gram7 : Tree 12 := .split 4 0x6380864063a44031 3 10 (-91745244138073) box13302_9_gram8 box13302_9_gram9
private theorem box13302_9_gram7_checked : box13302_9_gram7.checkToFrom row13302Orientation.signs (fun _ => false) box13302_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box13302_9_gram7_run box13302_9_gram7_left_eq box13302_9_gram7_right_eq box13302_9_gram8_checked box13302_9_gram9_checked

private def box13302_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_9_gram6_right.bind (run row13302Orientation.signs 6 0x604363808640634063a44031))).map Grid.toRows)
private def box13302_9_gram10_run0 : Option (Grid 12) := box13302_9_gram10_run0Rows.map Grid.ofRows
private theorem box13302_9_gram10_run0_eq : (box13302_9_gram6_right.bind (run row13302Orientation.signs 6 0x604363808640634063a44031)) = box13302_9_gram10_run0 := by decide +kernel

private theorem box13302_9_gram10_run : box13302_9_gram6_right.bind (run row13302Orientation.signs 6 0x604363808640634063a44031) = box13302_9_gram10_run0 :=
  box13302_9_gram10_run0_eq

def box13302_9_gram10 : Tree 12 := .close 6 0x604363808640634063a44031
private theorem box13302_9_gram10_checked : box13302_9_gram10.checkToFrom row13302Orientation.signs (fun _ => false) box13302_9_gram6_right = true :=
  Tree.checkToFrom_close_eq box13302_9_gram10_run (by decide +kernel)

def box13302_9_gram6 : Tree 12 := .split 1 0xa083 3 4 (64807914850578) box13302_9_gram7 box13302_9_gram10
private theorem box13302_9_gram6_checked : box13302_9_gram6.checkToFrom row13302Orientation.signs (fun _ => false) box13302_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box13302_9_gram6_run box13302_9_gram6_left_eq box13302_9_gram6_right_eq box13302_9_gram7_checked box13302_9_gram10_checked

private theorem box13302_9_gram11_run : box13302_9_gram5_right.bind (run row13302Orientation.signs 0 0x0) = box13302_9_gram5_right :=
  run_from_zero row13302Orientation.signs 0 box13302_9_gram5_right

private def box13302_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_9_gram5_right 0 0 3 4 (64807914850578) false).map Grid.toRows)
private def box13302_9_gram11_left : Option (Grid 12) := box13302_9_gram11_leftRows.map Grid.ofRows
private theorem box13302_9_gram11_left_eq : splitChild? row13302Orientation.signs box13302_9_gram5_right 0 0 3 4 (64807914850578) false = box13302_9_gram11_left := by decide +kernel

private def box13302_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_9_gram5_right 0 0 3 4 (64807914850578) true).map Grid.toRows)
private def box13302_9_gram11_right : Option (Grid 12) := box13302_9_gram11_rightRows.map Grid.ofRows
private theorem box13302_9_gram11_right_eq : splitChild? row13302Orientation.signs box13302_9_gram5_right 0 0 3 4 (64807914850578) true = box13302_9_gram11_right := by decide +kernel

private def box13302_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_9_gram11_left.bind (run row13302Orientation.signs 1 0x4031))).map Grid.toRows)
private def box13302_9_gram12_run0 : Option (Grid 12) := box13302_9_gram12_run0Rows.map Grid.ofRows
private theorem box13302_9_gram12_run0_eq : (box13302_9_gram11_left.bind (run row13302Orientation.signs 1 0x4031)) = box13302_9_gram12_run0 := by decide +kernel

private theorem box13302_9_gram12_run : box13302_9_gram11_left.bind (run row13302Orientation.signs 1 0x4031) = box13302_9_gram12_run0 :=
  box13302_9_gram12_run0_eq

private def box13302_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_9_gram12_run0 0 0 3 10 (-46126685953967) false).map Grid.toRows)
private def box13302_9_gram12_left : Option (Grid 12) := box13302_9_gram12_leftRows.map Grid.ofRows
private theorem box13302_9_gram12_left_eq : splitChild? row13302Orientation.signs box13302_9_gram12_run0 0 0 3 10 (-46126685953967) false = box13302_9_gram12_left := by decide +kernel

private def box13302_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_9_gram12_run0 0 0 3 10 (-46126685953967) true).map Grid.toRows)
private def box13302_9_gram12_right : Option (Grid 12) := box13302_9_gram12_rightRows.map Grid.ofRows
private theorem box13302_9_gram12_right_eq : splitChild? row13302Orientation.signs box13302_9_gram12_run0 0 0 3 10 (-46126685953967) true = box13302_9_gram12_right := by decide +kernel

private def box13302_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_9_gram12_left.bind (run row13302Orientation.signs 22 0x316061306320631060855062605286206120608550626052864050a66043605263a050a6a03163a4a083a543))).map Grid.toRows)
private def box13302_9_gram13_run0 : Option (Grid 12) := box13302_9_gram13_run0Rows.map Grid.ofRows
private theorem box13302_9_gram13_run0_eq : (box13302_9_gram12_left.bind (run row13302Orientation.signs 22 0x316061306320631060855062605286206120608550626052864050a66043605263a050a6a03163a4a083a543)) = box13302_9_gram13_run0 := by decide +kernel

private theorem box13302_9_gram13_run : box13302_9_gram12_left.bind (run row13302Orientation.signs 22 0x316061306320631060855062605286206120608550626052864050a66043605263a050a6a03163a4a083a543) = box13302_9_gram13_run0 :=
  box13302_9_gram13_run0_eq

def box13302_9_gram13 : Tree 12 := .close 22 0x316061306320631060855062605286206120608550626052864050a66043605263a050a6a03163a4a083a543
private theorem box13302_9_gram13_checked : box13302_9_gram13.checkToFrom row13302Orientation.signs (fun _ => false) box13302_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box13302_9_gram13_run (by decide +kernel)

private def box13302_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_9_gram12_right.bind (run row13302Orientation.signs 11 0x52a6a2312130321021a332a0a265a562a230a043a031))).map Grid.toRows)
private def box13302_9_gram14_run0 : Option (Grid 12) := box13302_9_gram14_run0Rows.map Grid.ofRows
private theorem box13302_9_gram14_run0_eq : (box13302_9_gram12_right.bind (run row13302Orientation.signs 11 0x52a6a2312130321021a332a0a265a562a230a043a031)) = box13302_9_gram14_run0 := by decide +kernel

private theorem box13302_9_gram14_run : box13302_9_gram12_right.bind (run row13302Orientation.signs 11 0x52a6a2312130321021a332a0a265a562a230a043a031) = box13302_9_gram14_run0 :=
  box13302_9_gram14_run0_eq

def box13302_9_gram14 : Tree 12 := .close 11 0x52a6a2312130321021a332a0a265a562a230a043a031
private theorem box13302_9_gram14_checked : box13302_9_gram14.checkToFrom row13302Orientation.signs (fun _ => false) box13302_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box13302_9_gram14_run (by decide +kernel)

def box13302_9_gram12 : Tree 12 := .split 1 0x4031 3 10 (-46126685953967) box13302_9_gram13 box13302_9_gram14
private theorem box13302_9_gram12_checked : box13302_9_gram12.checkToFrom row13302Orientation.signs (fun _ => false) box13302_9_gram11_left = true :=
  Tree.checkToFrom_split_eq box13302_9_gram12_run box13302_9_gram12_left_eq box13302_9_gram12_right_eq box13302_9_gram13_checked box13302_9_gram14_checked

private def box13302_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_9_gram11_right.bind (run row13302Orientation.signs 29 0x4031432140214280218021304210321084a921a8a265a89481438043a562a2302130842084a94285a265a894a543a031324084204210a0414031))).map Grid.toRows)
private def box13302_9_gram15_run0 : Option (Grid 12) := box13302_9_gram15_run0Rows.map Grid.ofRows
private theorem box13302_9_gram15_run0_eq : (box13302_9_gram11_right.bind (run row13302Orientation.signs 29 0x4031432140214280218021304210321084a921a8a265a89481438043a562a2302130842084a94285a265a894a543a031324084204210a0414031)) = box13302_9_gram15_run0 := by decide +kernel

private theorem box13302_9_gram15_run : box13302_9_gram11_right.bind (run row13302Orientation.signs 29 0x4031432140214280218021304210321084a921a8a265a89481438043a562a2302130842084a94285a265a894a543a031324084204210a0414031) = box13302_9_gram15_run0 :=
  box13302_9_gram15_run0_eq

def box13302_9_gram15 : Tree 12 := .close 29 0x4031432140214280218021304210321084a921a8a265a89481438043a562a2302130842084a94285a265a894a543a031324084204210a0414031
private theorem box13302_9_gram15_checked : box13302_9_gram15.checkToFrom row13302Orientation.signs (fun _ => false) box13302_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box13302_9_gram15_run (by decide +kernel)

def box13302_9_gram11 : Tree 12 := .split 0 0x0 3 4 (64807914850578) box13302_9_gram12 box13302_9_gram15
private theorem box13302_9_gram11_checked : box13302_9_gram11.checkToFrom row13302Orientation.signs (fun _ => false) box13302_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box13302_9_gram11_run box13302_9_gram11_left_eq box13302_9_gram11_right_eq box13302_9_gram12_checked box13302_9_gram15_checked

def box13302_9_gram5 : Tree 12 := .split 0 0x0 3 10 (-68935965046020) box13302_9_gram6 box13302_9_gram11
private theorem box13302_9_gram5_checked : box13302_9_gram5.checkToFrom row13302Orientation.signs (fun _ => false) box13302_9_gram4_left = true :=
  Tree.checkToFrom_split_eq box13302_9_gram5_run box13302_9_gram5_left_eq box13302_9_gram5_right_eq box13302_9_gram6_checked box13302_9_gram11_checked

private def box13302_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_9_gram4_right.bind (run row13302Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13302_9_gram16_run0 : Option (Grid 12) := box13302_9_gram16_run0Rows.map Grid.ofRows
private theorem box13302_9_gram16_run0_eq : (box13302_9_gram4_right.bind (run row13302Orientation.signs 1 0x3041)) = box13302_9_gram16_run0 := by decide +kernel

private theorem box13302_9_gram16_run : box13302_9_gram4_right.bind (run row13302Orientation.signs 1 0x3041) = box13302_9_gram16_run0 :=
  box13302_9_gram16_run0_eq

def box13302_9_gram16 : Tree 12 := .close 1 0x3041
private theorem box13302_9_gram16_checked : box13302_9_gram16.checkToFrom row13302Orientation.signs (fun _ => false) box13302_9_gram4_right = true :=
  Tree.checkToFrom_close_eq box13302_9_gram16_run (by decide +kernel)

def box13302_9_gram4 : Tree 12 := .split 0 0x0 3 4 (106298422839242) box13302_9_gram5 box13302_9_gram16
private theorem box13302_9_gram4_checked : box13302_9_gram4.checkToFrom row13302Orientation.signs (fun _ => false) box13302_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box13302_9_gram4_run box13302_9_gram4_left_eq box13302_9_gram4_right_eq box13302_9_gram5_checked box13302_9_gram16_checked

def box13302_9_gram0 : Tree 12 := .split 16 0x60525062605221303210506260522130321050626052213084a9428561a4a083 3 10 (-114554523230125) box13302_9_gram1 box13302_9_gram4
private theorem box13302_9_gram0_checked : box13302_9_gram0.checkToFrom row13302Orientation.signs (fun _ => false) box13302_9_start = true :=
  Tree.checkToFrom_split_eq box13302_9_gram0_run box13302_9_gram0_left_eq box13302_9_gram0_right_eq box13302_9_gram1_checked box13302_9_gram4_checked

def box13302_9 : CoherenceTree 12 := .box box13302_9_gram0

theorem box13302_9_checked : box13302_9.withAngles row13302Pattern row13302Orientation.signs row13302Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13302Pattern) (s := row13302Orientation.signs) (cuts := row13302Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box13302_9_gram0)
    box13302_9_start_eq box13302_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
