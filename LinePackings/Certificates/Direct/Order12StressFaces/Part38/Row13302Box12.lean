module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13302Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part38.Row13302Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 13302 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box13302_12_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row13302Pattern row13302Cuts (208221114021707, 208590549928640)))).map Grid.toRows)
private def box13302_12_start : Option (Grid 12) := box13302_12_startRows.map Grid.ofRows
private theorem box13302_12_start_eq : (some (angleStart row13302Pattern row13302Cuts (208221114021707, 208590549928640))) = box13302_12_start := by decide +kernel

private def box13302_12_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_12_start.bind (run row13302Orientation.signs 19 0x21303210605221303210506260522130321050622130321021303210213084a9428561a4a083))).map Grid.toRows)
private def box13302_12_gram0_run0 : Option (Grid 12) := box13302_12_gram0_run0Rows.map Grid.ofRows
private theorem box13302_12_gram0_run0_eq : (box13302_12_start.bind (run row13302Orientation.signs 19 0x21303210605221303210506260522130321050622130321021303210213084a9428561a4a083)) = box13302_12_gram0_run0 := by decide +kernel

private theorem box13302_12_gram0_run : box13302_12_start.bind (run row13302Orientation.signs 19 0x21303210605221303210506260522130321050622130321021303210213084a9428561a4a083) = box13302_12_gram0_run0 :=
  box13302_12_gram0_run0_eq

private def box13302_12_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_12_gram0_run0 0 0 3 10 (-113409012149655) false).map Grid.toRows)
private def box13302_12_gram0_left : Option (Grid 12) := box13302_12_gram0_leftRows.map Grid.ofRows
private theorem box13302_12_gram0_left_eq : splitChild? row13302Orientation.signs box13302_12_gram0_run0 0 0 3 10 (-113409012149655) false = box13302_12_gram0_left := by decide +kernel

private def box13302_12_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_12_gram0_run0 0 0 3 10 (-113409012149655) true).map Grid.toRows)
private def box13302_12_gram0_right : Option (Grid 12) := box13302_12_gram0_rightRows.map Grid.ofRows
private theorem box13302_12_gram0_right_eq : splitChild? row13302Orientation.signs box13302_12_gram0_run0 0 0 3 10 (-113409012149655) true = box13302_12_gram0_right := by decide +kernel

private def box13302_12_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_12_gram0_left.bind (run row13302Orientation.signs 14 0x84a943a5a8b3a54343a5a394a543b3a743a5a39484a3ba43a54343a1))).map Grid.toRows)
private def box13302_12_gram1_run0 : Option (Grid 12) := box13302_12_gram1_run0Rows.map Grid.ofRows
private theorem box13302_12_gram1_run0_eq : (box13302_12_gram0_left.bind (run row13302Orientation.signs 14 0x84a943a5a8b3a54343a5a394a543b3a743a5a39484a3ba43a54343a1)) = box13302_12_gram1_run0 := by decide +kernel

private theorem box13302_12_gram1_run : box13302_12_gram0_left.bind (run row13302Orientation.signs 14 0x84a943a5a8b3a54343a5a394a543b3a743a5a39484a3ba43a54343a1) = box13302_12_gram1_run0 :=
  box13302_12_gram1_run0_eq

private def box13302_12_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_12_gram1_run0 0 0 3 4 (58161654901382) false).map Grid.toRows)
private def box13302_12_gram1_left : Option (Grid 12) := box13302_12_gram1_leftRows.map Grid.ofRows
private theorem box13302_12_gram1_left_eq : splitChild? row13302Orientation.signs box13302_12_gram1_run0 0 0 3 4 (58161654901382) false = box13302_12_gram1_left := by decide +kernel

private def box13302_12_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_12_gram1_run0 0 0 3 4 (58161654901382) true).map Grid.toRows)
private def box13302_12_gram1_right : Option (Grid 12) := box13302_12_gram1_rightRows.map Grid.ofRows
private theorem box13302_12_gram1_right_eq : splitChild? row13302Orientation.signs box13302_12_gram1_run0 0 0 3 4 (58161654901382) true = box13302_12_gram1_right := by decide +kernel

private def box13302_12_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_12_gram1_left.bind (run row13302Orientation.signs 13 0x652060435062605263808620604350626380864063a460844031))).map Grid.toRows)
private def box13302_12_gram2_run0 : Option (Grid 12) := box13302_12_gram2_run0Rows.map Grid.ofRows
private theorem box13302_12_gram2_run0_eq : (box13302_12_gram1_left.bind (run row13302Orientation.signs 13 0x652060435062605263808620604350626380864063a460844031)) = box13302_12_gram2_run0 := by decide +kernel

private theorem box13302_12_gram2_run : box13302_12_gram1_left.bind (run row13302Orientation.signs 13 0x652060435062605263808620604350626380864063a460844031) = box13302_12_gram2_run0 :=
  box13302_12_gram2_run0_eq

def box13302_12_gram2 : Tree 12 := .close 13 0x652060435062605263808620604350626380864063a460844031
private theorem box13302_12_gram2_checked : box13302_12_gram2.checkToFrom row13302Orientation.signs (fun _ => false) box13302_12_gram1_left = true :=
  Tree.checkToFrom_close_eq box13302_12_gram2_run (by decide +kernel)

private def box13302_12_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_12_gram1_right.bind (run row13302Orientation.signs 8 0x408686a4a8946084865484a380434031))).map Grid.toRows)
private def box13302_12_gram3_run0 : Option (Grid 12) := box13302_12_gram3_run0Rows.map Grid.ofRows
private theorem box13302_12_gram3_run0_eq : (box13302_12_gram1_right.bind (run row13302Orientation.signs 8 0x408686a4a8946084865484a380434031)) = box13302_12_gram3_run0 := by decide +kernel

private theorem box13302_12_gram3_run : box13302_12_gram1_right.bind (run row13302Orientation.signs 8 0x408686a4a8946084865484a380434031) = box13302_12_gram3_run0 :=
  box13302_12_gram3_run0_eq

def box13302_12_gram3 : Tree 12 := .close 8 0x408686a4a8946084865484a380434031
private theorem box13302_12_gram3_checked : box13302_12_gram3.checkToFrom row13302Orientation.signs (fun _ => false) box13302_12_gram1_right = true :=
  Tree.checkToFrom_close_eq box13302_12_gram3_run (by decide +kernel)

def box13302_12_gram1 : Tree 12 := .split 14 0x84a943a5a8b3a54343a5a394a543b3a743a5a39484a3ba43a54343a1 3 4 (58161654901382) box13302_12_gram2 box13302_12_gram3
private theorem box13302_12_gram1_checked : box13302_12_gram1.checkToFrom row13302Orientation.signs (fun _ => false) box13302_12_gram0_left = true :=
  Tree.checkToFrom_split_eq box13302_12_gram1_run box13302_12_gram1_left_eq box13302_12_gram1_right_eq box13302_12_gram2_checked box13302_12_gram3_checked

private theorem box13302_12_gram4_run : box13302_12_gram0_right.bind (run row13302Orientation.signs 0 0x0) = box13302_12_gram0_right :=
  run_from_zero row13302Orientation.signs 0 box13302_12_gram0_right

private def box13302_12_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_12_gram0_right 0 0 3 4 (106754226827830) false).map Grid.toRows)
private def box13302_12_gram4_left : Option (Grid 12) := box13302_12_gram4_leftRows.map Grid.ofRows
private theorem box13302_12_gram4_left_eq : splitChild? row13302Orientation.signs box13302_12_gram0_right 0 0 3 4 (106754226827830) false = box13302_12_gram4_left := by decide +kernel

private def box13302_12_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_12_gram0_right 0 0 3 4 (106754226827830) true).map Grid.toRows)
private def box13302_12_gram4_right : Option (Grid 12) := box13302_12_gram4_rightRows.map Grid.ofRows
private theorem box13302_12_gram4_right_eq : splitChild? row13302Orientation.signs box13302_12_gram0_right 0 0 3 4 (106754226827830) true = box13302_12_gram4_right := by decide +kernel

private theorem box13302_12_gram5_run : box13302_12_gram4_left.bind (run row13302Orientation.signs 0 0x0) = box13302_12_gram4_left :=
  run_from_zero row13302Orientation.signs 0 box13302_12_gram4_left

private def box13302_12_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_12_gram4_left 0 0 3 10 (-69998586817057) false).map Grid.toRows)
private def box13302_12_gram5_left : Option (Grid 12) := box13302_12_gram5_leftRows.map Grid.ofRows
private theorem box13302_12_gram5_left_eq : splitChild? row13302Orientation.signs box13302_12_gram4_left 0 0 3 10 (-69998586817057) false = box13302_12_gram5_left := by decide +kernel

private def box13302_12_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_12_gram4_left 0 0 3 10 (-69998586817057) true).map Grid.toRows)
private def box13302_12_gram5_right : Option (Grid 12) := box13302_12_gram5_rightRows.map Grid.ofRows
private theorem box13302_12_gram5_right_eq : splitChild? row13302Orientation.signs box13302_12_gram4_left 0 0 3 10 (-69998586817057) true = box13302_12_gram5_right := by decide +kernel

private def box13302_12_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_12_gram5_left.bind (run row13302Orientation.signs 1 0xa083))).map Grid.toRows)
private def box13302_12_gram6_run0 : Option (Grid 12) := box13302_12_gram6_run0Rows.map Grid.ofRows
private theorem box13302_12_gram6_run0_eq : (box13302_12_gram5_left.bind (run row13302Orientation.signs 1 0xa083)) = box13302_12_gram6_run0 := by decide +kernel

private theorem box13302_12_gram6_run : box13302_12_gram5_left.bind (run row13302Orientation.signs 1 0xa083) = box13302_12_gram6_run0 :=
  box13302_12_gram6_run0_eq

private def box13302_12_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_12_gram6_run0 0 0 3 4 (66671194156144) false).map Grid.toRows)
private def box13302_12_gram6_left : Option (Grid 12) := box13302_12_gram6_leftRows.map Grid.ofRows
private theorem box13302_12_gram6_left_eq : splitChild? row13302Orientation.signs box13302_12_gram6_run0 0 0 3 4 (66671194156144) false = box13302_12_gram6_left := by decide +kernel

private def box13302_12_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_12_gram6_run0 0 0 3 4 (66671194156144) true).map Grid.toRows)
private def box13302_12_gram6_right : Option (Grid 12) := box13302_12_gram6_rightRows.map Grid.ofRows
private theorem box13302_12_gram6_right_eq : splitChild? row13302Orientation.signs box13302_12_gram6_run0 0 0 3 4 (66671194156144) true = box13302_12_gram6_right := by decide +kernel

private def box13302_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_12_gram6_left.bind (run row13302Orientation.signs 3 0x864063a44031))).map Grid.toRows)
private def box13302_12_gram7_run0 : Option (Grid 12) := box13302_12_gram7_run0Rows.map Grid.ofRows
private theorem box13302_12_gram7_run0_eq : (box13302_12_gram6_left.bind (run row13302Orientation.signs 3 0x864063a44031)) = box13302_12_gram7_run0 := by decide +kernel

private theorem box13302_12_gram7_run : box13302_12_gram6_left.bind (run row13302Orientation.signs 3 0x864063a44031) = box13302_12_gram7_run0 :=
  box13302_12_gram7_run0_eq

private def box13302_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_12_gram7_run0 0 0 3 10 (-91703799483356) false).map Grid.toRows)
private def box13302_12_gram7_left : Option (Grid 12) := box13302_12_gram7_leftRows.map Grid.ofRows
private theorem box13302_12_gram7_left_eq : splitChild? row13302Orientation.signs box13302_12_gram7_run0 0 0 3 10 (-91703799483356) false = box13302_12_gram7_left := by decide +kernel

private def box13302_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_12_gram7_run0 0 0 3 10 (-91703799483356) true).map Grid.toRows)
private def box13302_12_gram7_right : Option (Grid 12) := box13302_12_gram7_rightRows.map Grid.ofRows
private theorem box13302_12_gram7_right_eq : splitChild? row13302Orientation.signs box13302_12_gram7_run0 0 0 3 10 (-91703799483356) true = box13302_12_gram7_right := by decide +kernel

private def box13302_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_12_gram7_left.bind (run row13302Orientation.signs 19 0x31606340613060855062605263a086206043506263a060a3a0316380864084a963a4a083a831))).map Grid.toRows)
private def box13302_12_gram8_run0 : Option (Grid 12) := box13302_12_gram8_run0Rows.map Grid.ofRows
private theorem box13302_12_gram8_run0_eq : (box13302_12_gram7_left.bind (run row13302Orientation.signs 19 0x31606340613060855062605263a086206043506263a060a3a0316380864084a963a4a083a831)) = box13302_12_gram8_run0 := by decide +kernel

private theorem box13302_12_gram8_run : box13302_12_gram7_left.bind (run row13302Orientation.signs 19 0x31606340613060855062605263a086206043506263a060a3a0316380864084a963a4a083a831) = box13302_12_gram8_run0 :=
  box13302_12_gram8_run0_eq

def box13302_12_gram8 : Tree 12 := .close 19 0x31606340613060855062605263a086206043506263a060a3a0316380864084a963a4a083a831
private theorem box13302_12_gram8_checked : box13302_12_gram8.checkToFrom row13302Orientation.signs (fun _ => false) box13302_12_gram7_left = true :=
  Tree.checkToFrom_close_eq box13302_12_gram8_run (by decide +kernel)

private def box13302_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_12_gram7_right.bind (run row13302Orientation.signs 15 0x7610608576a370a3a0635062605261308620604350626340604363a0a031))).map Grid.toRows)
private def box13302_12_gram9_run0 : Option (Grid 12) := box13302_12_gram9_run0Rows.map Grid.ofRows
private theorem box13302_12_gram9_run0_eq : (box13302_12_gram7_right.bind (run row13302Orientation.signs 15 0x7610608576a370a3a0635062605261308620604350626340604363a0a031)) = box13302_12_gram9_run0 := by decide +kernel

private theorem box13302_12_gram9_run : box13302_12_gram7_right.bind (run row13302Orientation.signs 15 0x7610608576a370a3a0635062605261308620604350626340604363a0a031) = box13302_12_gram9_run0 :=
  box13302_12_gram9_run0_eq

def box13302_12_gram9 : Tree 12 := .close 15 0x7610608576a370a3a0635062605261308620604350626340604363a0a031
private theorem box13302_12_gram9_checked : box13302_12_gram9.checkToFrom row13302Orientation.signs (fun _ => false) box13302_12_gram7_right = true :=
  Tree.checkToFrom_close_eq box13302_12_gram9_run (by decide +kernel)

def box13302_12_gram7 : Tree 12 := .split 3 0x864063a44031 3 10 (-91703799483356) box13302_12_gram8 box13302_12_gram9
private theorem box13302_12_gram7_checked : box13302_12_gram7.checkToFrom row13302Orientation.signs (fun _ => false) box13302_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box13302_12_gram7_run box13302_12_gram7_left_eq box13302_12_gram7_right_eq box13302_12_gram8_checked box13302_12_gram9_checked

private def box13302_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_12_gram6_right.bind (run row13302Orientation.signs 9 0x604360326380864063403240421063a44031))).map Grid.toRows)
private def box13302_12_gram10_run0 : Option (Grid 12) := box13302_12_gram10_run0Rows.map Grid.ofRows
private theorem box13302_12_gram10_run0_eq : (box13302_12_gram6_right.bind (run row13302Orientation.signs 9 0x604360326380864063403240421063a44031)) = box13302_12_gram10_run0 := by decide +kernel

private theorem box13302_12_gram10_run : box13302_12_gram6_right.bind (run row13302Orientation.signs 9 0x604360326380864063403240421063a44031) = box13302_12_gram10_run0 :=
  box13302_12_gram10_run0_eq

def box13302_12_gram10 : Tree 12 := .close 9 0x604360326380864063403240421063a44031
private theorem box13302_12_gram10_checked : box13302_12_gram10.checkToFrom row13302Orientation.signs (fun _ => false) box13302_12_gram6_right = true :=
  Tree.checkToFrom_close_eq box13302_12_gram10_run (by decide +kernel)

def box13302_12_gram6 : Tree 12 := .split 1 0xa083 3 4 (66671194156144) box13302_12_gram7 box13302_12_gram10
private theorem box13302_12_gram6_checked : box13302_12_gram6.checkToFrom row13302Orientation.signs (fun _ => false) box13302_12_gram5_left = true :=
  Tree.checkToFrom_split_eq box13302_12_gram6_run box13302_12_gram6_left_eq box13302_12_gram6_right_eq box13302_12_gram7_checked box13302_12_gram10_checked

private theorem box13302_12_gram11_run : box13302_12_gram5_right.bind (run row13302Orientation.signs 0 0x0) = box13302_12_gram5_right :=
  run_from_zero row13302Orientation.signs 0 box13302_12_gram5_right

private def box13302_12_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_12_gram5_right 0 0 3 4 (66671194156144) false).map Grid.toRows)
private def box13302_12_gram11_left : Option (Grid 12) := box13302_12_gram11_leftRows.map Grid.ofRows
private theorem box13302_12_gram11_left_eq : splitChild? row13302Orientation.signs box13302_12_gram5_right 0 0 3 4 (66671194156144) false = box13302_12_gram11_left := by decide +kernel

private def box13302_12_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_12_gram5_right 0 0 3 4 (66671194156144) true).map Grid.toRows)
private def box13302_12_gram11_right : Option (Grid 12) := box13302_12_gram11_rightRows.map Grid.ofRows
private theorem box13302_12_gram11_right_eq : splitChild? row13302Orientation.signs box13302_12_gram5_right 0 0 3 4 (66671194156144) true = box13302_12_gram11_right := by decide +kernel

private def box13302_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_12_gram11_left.bind (run row13302Orientation.signs 5 0xa26563a4a54381434031))).map Grid.toRows)
private def box13302_12_gram12_run0 : Option (Grid 12) := box13302_12_gram12_run0Rows.map Grid.ofRows
private theorem box13302_12_gram12_run0_eq : (box13302_12_gram11_left.bind (run row13302Orientation.signs 5 0xa26563a4a54381434031)) = box13302_12_gram12_run0 := by decide +kernel

private theorem box13302_12_gram12_run : box13302_12_gram11_left.bind (run row13302Orientation.signs 5 0xa26563a4a54381434031) = box13302_12_gram12_run0 :=
  box13302_12_gram12_run0_eq

private def box13302_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_12_gram12_run0 0 0 3 10 (-48293374150758) false).map Grid.toRows)
private def box13302_12_gram12_left : Option (Grid 12) := box13302_12_gram12_leftRows.map Grid.ofRows
private theorem box13302_12_gram12_left_eq : splitChild? row13302Orientation.signs box13302_12_gram12_run0 0 0 3 10 (-48293374150758) false = box13302_12_gram12_left := by decide +kernel

private def box13302_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row13302Orientation.signs box13302_12_gram12_run0 0 0 3 10 (-48293374150758) true).map Grid.toRows)
private def box13302_12_gram12_right : Option (Grid 12) := box13302_12_gram12_rightRows.map Grid.ofRows
private theorem box13302_12_gram12_right_eq : splitChild? row13302Orientation.signs box13302_12_gram12_run0 0 0 3 10 (-48293374150758) true = box13302_12_gram12_right := by decide +kernel

private def box13302_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_12_gram12_left.bind (run row13302Orientation.signs 24 0x613063206310608550626052613086206085506260528640604350626052634050a66043605263a050a6a03163a4a083))).map Grid.toRows)
private def box13302_12_gram13_run0 : Option (Grid 12) := box13302_12_gram13_run0Rows.map Grid.ofRows
private theorem box13302_12_gram13_run0_eq : (box13302_12_gram12_left.bind (run row13302Orientation.signs 24 0x613063206310608550626052613086206085506260528640604350626052634050a66043605263a050a6a03163a4a083)) = box13302_12_gram13_run0 := by decide +kernel

private theorem box13302_12_gram13_run : box13302_12_gram12_left.bind (run row13302Orientation.signs 24 0x613063206310608550626052613086206085506260528640604350626052634050a66043605263a050a6a03163a4a083) = box13302_12_gram13_run0 :=
  box13302_12_gram13_run0_eq

def box13302_12_gram13 : Tree 12 := .close 24 0x613063206310608550626052613086206085506260528640604350626052634050a66043605263a050a6a03163a4a083
private theorem box13302_12_gram13_checked : box13302_12_gram13.checkToFrom row13302Orientation.signs (fun _ => false) box13302_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box13302_12_gram13_run (by decide +kernel)

private def box13302_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_12_gram12_right.bind (run row13302Orientation.signs 32 0x813232a1a26182312130812061203210a26521a36043a562605232a16340a2302130321050a6a26521a3a562605232a050a6a265a562605263a0a23050a6a043a031))).map Grid.toRows)
private def box13302_12_gram14_run0 : Option (Grid 12) := box13302_12_gram14_run0Rows.map Grid.ofRows
private theorem box13302_12_gram14_run0_eq : (box13302_12_gram12_right.bind (run row13302Orientation.signs 32 0x813232a1a26182312130812061203210a26521a36043a562605232a16340a2302130321050a6a26521a3a562605232a050a6a265a562605263a0a23050a6a043a031)) = box13302_12_gram14_run0 := by decide +kernel

private def box13302_12_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_12_gram14_run0.bind (run row13302Orientation.signs 1 0x8132))).map Grid.toRows)
private def box13302_12_gram14_run32 : Option (Grid 12) := box13302_12_gram14_run32Rows.map Grid.ofRows
private theorem box13302_12_gram14_run32_eq : (box13302_12_gram14_run0.bind (run row13302Orientation.signs 1 0x8132)) = box13302_12_gram14_run32 := by decide +kernel

private theorem box13302_12_gram14_run : box13302_12_gram12_right.bind (run row13302Orientation.signs 33 0x813232a1a26182312130812061203210a26521a36043a562605232a16340a2302130321050a6a26521a3a562605232a050a6a265a562605263a0a23050a6a043a031) = box13302_12_gram14_run32 :=
  run_from_eq row13302Orientation.signs 32 1 0x813232a1a26182312130812061203210a26521a36043a562605232a16340a2302130321050a6a26521a3a562605232a050a6a265a562605263a0a23050a6a043a031 box13302_12_gram14_run0_eq (box13302_12_gram14_run32_eq)

def box13302_12_gram14 : Tree 12 := .close 33 0x813232a1a26182312130812061203210a26521a36043a562605232a16340a2302130321050a6a26521a3a562605232a050a6a265a562605263a0a23050a6a043a031
private theorem box13302_12_gram14_checked : box13302_12_gram14.checkToFrom row13302Orientation.signs (fun _ => false) box13302_12_gram12_right = true :=
  Tree.checkToFrom_close_eq box13302_12_gram14_run (by decide +kernel)

def box13302_12_gram12 : Tree 12 := .split 5 0xa26563a4a54381434031 3 10 (-48293374150758) box13302_12_gram13 box13302_12_gram14
private theorem box13302_12_gram12_checked : box13302_12_gram12.checkToFrom row13302Orientation.signs (fun _ => false) box13302_12_gram11_left = true :=
  Tree.checkToFrom_split_eq box13302_12_gram12_run box13302_12_gram12_left_eq box13302_12_gram12_right_eq box13302_12_gram13_checked box13302_12_gram14_checked

private def box13302_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_12_gram11_right.bind (run row13302Orientation.signs 16 0x324142808420421084a94285a8942130842084a94285a8943240842042104031))).map Grid.toRows)
private def box13302_12_gram15_run0 : Option (Grid 12) := box13302_12_gram15_run0Rows.map Grid.ofRows
private theorem box13302_12_gram15_run0_eq : (box13302_12_gram11_right.bind (run row13302Orientation.signs 16 0x324142808420421084a94285a8942130842084a94285a8943240842042104031)) = box13302_12_gram15_run0 := by decide +kernel

private theorem box13302_12_gram15_run : box13302_12_gram11_right.bind (run row13302Orientation.signs 16 0x324142808420421084a94285a8942130842084a94285a8943240842042104031) = box13302_12_gram15_run0 :=
  box13302_12_gram15_run0_eq

def box13302_12_gram15 : Tree 12 := .close 16 0x324142808420421084a94285a8942130842084a94285a8943240842042104031
private theorem box13302_12_gram15_checked : box13302_12_gram15.checkToFrom row13302Orientation.signs (fun _ => false) box13302_12_gram11_right = true :=
  Tree.checkToFrom_close_eq box13302_12_gram15_run (by decide +kernel)

def box13302_12_gram11 : Tree 12 := .split 0 0x0 3 4 (66671194156144) box13302_12_gram12 box13302_12_gram15
private theorem box13302_12_gram11_checked : box13302_12_gram11.checkToFrom row13302Orientation.signs (fun _ => false) box13302_12_gram5_right = true :=
  Tree.checkToFrom_split_eq box13302_12_gram11_run box13302_12_gram11_left_eq box13302_12_gram11_right_eq box13302_12_gram12_checked box13302_12_gram15_checked

def box13302_12_gram5 : Tree 12 := .split 0 0x0 3 10 (-69998586817057) box13302_12_gram6 box13302_12_gram11
private theorem box13302_12_gram5_checked : box13302_12_gram5.checkToFrom row13302Orientation.signs (fun _ => false) box13302_12_gram4_left = true :=
  Tree.checkToFrom_split_eq box13302_12_gram5_run box13302_12_gram5_left_eq box13302_12_gram5_right_eq box13302_12_gram6_checked box13302_12_gram11_checked

private def box13302_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box13302_12_gram4_right.bind (run row13302Orientation.signs 1 0x3041))).map Grid.toRows)
private def box13302_12_gram16_run0 : Option (Grid 12) := box13302_12_gram16_run0Rows.map Grid.ofRows
private theorem box13302_12_gram16_run0_eq : (box13302_12_gram4_right.bind (run row13302Orientation.signs 1 0x3041)) = box13302_12_gram16_run0 := by decide +kernel

private theorem box13302_12_gram16_run : box13302_12_gram4_right.bind (run row13302Orientation.signs 1 0x3041) = box13302_12_gram16_run0 :=
  box13302_12_gram16_run0_eq

def box13302_12_gram16 : Tree 12 := .close 1 0x3041
private theorem box13302_12_gram16_checked : box13302_12_gram16.checkToFrom row13302Orientation.signs (fun _ => false) box13302_12_gram4_right = true :=
  Tree.checkToFrom_close_eq box13302_12_gram16_run (by decide +kernel)

def box13302_12_gram4 : Tree 12 := .split 0 0x0 3 4 (106754226827830) box13302_12_gram5 box13302_12_gram16
private theorem box13302_12_gram4_checked : box13302_12_gram4.checkToFrom row13302Orientation.signs (fun _ => false) box13302_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box13302_12_gram4_run box13302_12_gram4_left_eq box13302_12_gram4_right_eq box13302_12_gram5_checked box13302_12_gram16_checked

def box13302_12_gram0 : Tree 12 := .split 19 0x21303210605221303210506260522130321050622130321021303210213084a9428561a4a083 3 10 (-113409012149655) box13302_12_gram1 box13302_12_gram4
private theorem box13302_12_gram0_checked : box13302_12_gram0.checkToFrom row13302Orientation.signs (fun _ => false) box13302_12_start = true :=
  Tree.checkToFrom_split_eq box13302_12_gram0_run box13302_12_gram0_left_eq box13302_12_gram0_right_eq box13302_12_gram1_checked box13302_12_gram4_checked

def box13302_12 : CoherenceTree 12 := .box box13302_12_gram0

theorem box13302_12_checked : box13302_12.withAngles row13302Pattern row13302Orientation.signs row13302Cuts
    (fun _ _ => false) (208221114021707, 208590549928640) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row13302Pattern) (s := row13302Orientation.signs) (cuts := row13302Cuts)
    (finish := (fun _ _ => false)) (b := (208221114021707, 208590549928640)) (t := box13302_12_gram0)
    box13302_12_start_eq box13302_12_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
