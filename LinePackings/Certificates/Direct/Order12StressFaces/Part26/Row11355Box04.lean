module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part26.Row11355Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11355 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11355_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11355Pattern row11355Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box11355_4_start : Option (Grid 12) := box11355_4_startRows.map Grid.ofRows
private theorem box11355_4_start_eq : (some (angleStart row11355Pattern row11355Cuts (205265626766245, 205635062673177))) = box11355_4_start := by decide +kernel

private def box11355_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_4_start.bind (run row11355Orientation.signs 5 0xa3b797a663b476a1b361))).map Grid.toRows)
private def box11355_4_gram0_run0 : Option (Grid 12) := box11355_4_gram0_run0Rows.map Grid.ofRows
private theorem box11355_4_gram0_run0_eq : (box11355_4_start.bind (run row11355Orientation.signs 5 0xa3b797a663b476a1b361)) = box11355_4_gram0_run0 := by decide +kernel

private theorem box11355_4_gram0_run : box11355_4_start.bind (run row11355Orientation.signs 5 0xa3b797a663b476a1b361) = box11355_4_gram0_run0 :=
  box11355_4_gram0_run0_eq

private def box11355_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_4_gram0_run0 0 0 3 4 (100681131799397) false).map Grid.toRows)
private def box11355_4_gram0_left : Option (Grid 12) := box11355_4_gram0_leftRows.map Grid.ofRows
private theorem box11355_4_gram0_left_eq : splitChild? row11355Orientation.signs box11355_4_gram0_run0 0 0 3 4 (100681131799397) false = box11355_4_gram0_left := by decide +kernel

private def box11355_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_4_gram0_run0 0 0 3 4 (100681131799397) true).map Grid.toRows)
private def box11355_4_gram0_right : Option (Grid 12) := box11355_4_gram0_rightRows.map Grid.ofRows
private theorem box11355_4_gram0_right_eq : splitChild? row11355Orientation.signs box11355_4_gram0_run0 0 0 3 4 (100681131799397) true = box11355_4_gram0_right := by decide +kernel

private def box11355_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_4_gram0_left.bind (run row11355Orientation.signs 5 0x97a176a1a1b4b1766341))).map Grid.toRows)
private def box11355_4_gram1_run0 : Option (Grid 12) := box11355_4_gram1_run0Rows.map Grid.ofRows
private theorem box11355_4_gram1_run0_eq : (box11355_4_gram0_left.bind (run row11355Orientation.signs 5 0x97a176a1a1b4b1766341)) = box11355_4_gram1_run0 := by decide +kernel

private theorem box11355_4_gram1_run : box11355_4_gram0_left.bind (run row11355Orientation.signs 5 0x97a176a1a1b4b1766341) = box11355_4_gram1_run0 :=
  box11355_4_gram1_run0_eq

private def box11355_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_4_gram1_run0 0 0 3 10 (-95614160328788) false).map Grid.toRows)
private def box11355_4_gram1_left : Option (Grid 12) := box11355_4_gram1_leftRows.map Grid.ofRows
private theorem box11355_4_gram1_left_eq : splitChild? row11355Orientation.signs box11355_4_gram1_run0 0 0 3 10 (-95614160328788) false = box11355_4_gram1_left := by decide +kernel

private def box11355_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_4_gram1_run0 0 0 3 10 (-95614160328788) true).map Grid.toRows)
private def box11355_4_gram1_right : Option (Grid 12) := box11355_4_gram1_rightRows.map Grid.ofRows
private theorem box11355_4_gram1_right_eq : splitChild? row11355Orientation.signs box11355_4_gram1_run0 0 0 3 10 (-95614160328788) true = box11355_4_gram1_right := by decide +kernel

private def box11355_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_4_gram1_left.bind (run row11355Orientation.signs 2 0x87b3b3a7))).map Grid.toRows)
private def box11355_4_gram2_run0 : Option (Grid 12) := box11355_4_gram2_run0Rows.map Grid.ofRows
private theorem box11355_4_gram2_run0_eq : (box11355_4_gram1_left.bind (run row11355Orientation.signs 2 0x87b3b3a7)) = box11355_4_gram2_run0 := by decide +kernel

private theorem box11355_4_gram2_run : box11355_4_gram1_left.bind (run row11355Orientation.signs 2 0x87b3b3a7) = box11355_4_gram2_run0 :=
  box11355_4_gram2_run0_eq

private def box11355_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_4_gram2_run0 0 0 3 4 (59293035863653) false).map Grid.toRows)
private def box11355_4_gram2_left : Option (Grid 12) := box11355_4_gram2_leftRows.map Grid.ofRows
private theorem box11355_4_gram2_left_eq : splitChild? row11355Orientation.signs box11355_4_gram2_run0 0 0 3 4 (59293035863653) false = box11355_4_gram2_left := by decide +kernel

private def box11355_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_4_gram2_run0 0 0 3 4 (59293035863653) true).map Grid.toRows)
private def box11355_4_gram2_right : Option (Grid 12) := box11355_4_gram2_rightRows.map Grid.ofRows
private theorem box11355_4_gram2_right_eq : splitChild? row11355Orientation.signs box11355_4_gram2_run0 0 0 3 4 (59293035863653) true = box11355_4_gram2_right := by decide +kernel

private theorem box11355_4_gram3_run : box11355_4_gram2_left.bind (run row11355Orientation.signs 0 0x0) = box11355_4_gram2_left :=
  run_from_zero row11355Orientation.signs 0 box11355_4_gram2_left

private def box11355_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_4_gram2_left 0 0 3 10 (-134468770529227) false).map Grid.toRows)
private def box11355_4_gram3_left : Option (Grid 12) := box11355_4_gram3_leftRows.map Grid.ofRows
private theorem box11355_4_gram3_left_eq : splitChild? row11355Orientation.signs box11355_4_gram2_left 0 0 3 10 (-134468770529227) false = box11355_4_gram3_left := by decide +kernel

private def box11355_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_4_gram2_left 0 0 3 10 (-134468770529227) true).map Grid.toRows)
private def box11355_4_gram3_right : Option (Grid 12) := box11355_4_gram3_rightRows.map Grid.ofRows
private theorem box11355_4_gram3_right_eq : splitChild? row11355Orientation.signs box11355_4_gram2_left 0 0 3 10 (-134468770529227) true = box11355_4_gram3_right := by decide +kernel

private def box11355_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_4_gram3_left.bind (run row11355Orientation.signs 9 0xa197978393b663b4b6a487b3ba73b3a7ba73))).map Grid.toRows)
private def box11355_4_gram4_run0 : Option (Grid 12) := box11355_4_gram4_run0Rows.map Grid.ofRows
private theorem box11355_4_gram4_run0_eq : (box11355_4_gram3_left.bind (run row11355Orientation.signs 9 0xa197978393b663b4b6a487b3ba73b3a7ba73)) = box11355_4_gram4_run0 := by decide +kernel

private theorem box11355_4_gram4_run : box11355_4_gram3_left.bind (run row11355Orientation.signs 9 0xa197978393b663b4b6a487b3ba73b3a7ba73) = box11355_4_gram4_run0 :=
  box11355_4_gram4_run0_eq

def box11355_4_gram4 : Tree 12 := .close 9 0xa197978393b663b4b6a487b3ba73b3a7ba73
private theorem box11355_4_gram4_checked : box11355_4_gram4.checkToFrom row11355Orientation.signs (fun _ => false) box11355_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box11355_4_gram4_run (by decide +kernel)

private def box11355_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_4_gram3_right.bind (run row11355Orientation.signs 1 0xa873))).map Grid.toRows)
private def box11355_4_gram5_run0 : Option (Grid 12) := box11355_4_gram5_run0Rows.map Grid.ofRows
private theorem box11355_4_gram5_run0_eq : (box11355_4_gram3_right.bind (run row11355Orientation.signs 1 0xa873)) = box11355_4_gram5_run0 := by decide +kernel

private theorem box11355_4_gram5_run : box11355_4_gram3_right.bind (run row11355Orientation.signs 1 0xa873) = box11355_4_gram5_run0 :=
  box11355_4_gram5_run0_eq

private def box11355_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_4_gram5_run0 0 0 3 4 (38598987895781) false).map Grid.toRows)
private def box11355_4_gram5_left : Option (Grid 12) := box11355_4_gram5_leftRows.map Grid.ofRows
private theorem box11355_4_gram5_left_eq : splitChild? row11355Orientation.signs box11355_4_gram5_run0 0 0 3 4 (38598987895781) false = box11355_4_gram5_left := by decide +kernel

private def box11355_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11355Orientation.signs box11355_4_gram5_run0 0 0 3 4 (38598987895781) true).map Grid.toRows)
private def box11355_4_gram5_right : Option (Grid 12) := box11355_4_gram5_rightRows.map Grid.ofRows
private theorem box11355_4_gram5_right_eq : splitChild? row11355Orientation.signs box11355_4_gram5_run0 0 0 3 4 (38598987895781) true = box11355_4_gram5_right := by decide +kernel

private def box11355_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_4_gram5_left.bind (run row11355Orientation.signs 2 0xa6436341))).map Grid.toRows)
private def box11355_4_gram6_run0 : Option (Grid 12) := box11355_4_gram6_run0Rows.map Grid.ofRows
private theorem box11355_4_gram6_run0_eq : (box11355_4_gram5_left.bind (run row11355Orientation.signs 2 0xa6436341)) = box11355_4_gram6_run0 := by decide +kernel

private theorem box11355_4_gram6_run : box11355_4_gram5_left.bind (run row11355Orientation.signs 2 0xa6436341) = box11355_4_gram6_run0 :=
  box11355_4_gram6_run0_eq

def box11355_4_gram6 : Tree 12 := .close 2 0xa6436341
private theorem box11355_4_gram6_checked : box11355_4_gram6.checkToFrom row11355Orientation.signs (fun _ => false) box11355_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box11355_4_gram6_run (by decide +kernel)

private def box11355_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_4_gram5_right.bind (run row11355Orientation.signs 8 0x81a9a1b491b4b9a4a8b3ba43b1438143))).map Grid.toRows)
private def box11355_4_gram7_run0 : Option (Grid 12) := box11355_4_gram7_run0Rows.map Grid.ofRows
private theorem box11355_4_gram7_run0_eq : (box11355_4_gram5_right.bind (run row11355Orientation.signs 8 0x81a9a1b491b4b9a4a8b3ba43b1438143)) = box11355_4_gram7_run0 := by decide +kernel

private theorem box11355_4_gram7_run : box11355_4_gram5_right.bind (run row11355Orientation.signs 8 0x81a9a1b491b4b9a4a8b3ba43b1438143) = box11355_4_gram7_run0 :=
  box11355_4_gram7_run0_eq

def box11355_4_gram7 : Tree 12 := .close 8 0x81a9a1b491b4b9a4a8b3ba43b1438143
private theorem box11355_4_gram7_checked : box11355_4_gram7.checkToFrom row11355Orientation.signs (fun _ => false) box11355_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box11355_4_gram7_run (by decide +kernel)

def box11355_4_gram5 : Tree 12 := .split 1 0xa873 3 4 (38598987895781) box11355_4_gram6 box11355_4_gram7
private theorem box11355_4_gram5_checked : box11355_4_gram5.checkToFrom row11355Orientation.signs (fun _ => false) box11355_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box11355_4_gram5_run box11355_4_gram5_left_eq box11355_4_gram5_right_eq box11355_4_gram6_checked box11355_4_gram7_checked

def box11355_4_gram3 : Tree 12 := .split 0 0x0 3 10 (-134468770529227) box11355_4_gram4 box11355_4_gram5
private theorem box11355_4_gram3_checked : box11355_4_gram3.checkToFrom row11355Orientation.signs (fun _ => false) box11355_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box11355_4_gram3_run box11355_4_gram3_left_eq box11355_4_gram3_right_eq box11355_4_gram4_checked box11355_4_gram5_checked

private def box11355_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_4_gram2_right.bind (run row11355Orientation.signs 32 0x72988297927682b572b5b28592a475b39783b263b843824397a176a1a2617261934163218490213063b976a971a9b3a791a7ba9790b68496a27661949783867372632143603297a16031324091a793b663b463949783b0439341b04190414031))).map Grid.toRows)
private def box11355_4_gram8_run0 : Option (Grid 12) := box11355_4_gram8_run0Rows.map Grid.ofRows
private theorem box11355_4_gram8_run0_eq : (box11355_4_gram2_right.bind (run row11355Orientation.signs 32 0x72988297927682b572b5b28592a475b39783b263b843824397a176a1a2617261934163218490213063b976a971a9b3a791a7ba9790b68496a27661949783867372632143603297a16031324091a793b663b463949783b0439341b04190414031)) = box11355_4_gram8_run0 := by decide +kernel

private def box11355_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_4_gram8_run0.bind (run row11355Orientation.signs 16 0x72988297927682b572b5b28592a475b39783b263b843824397a176a1a2617261))).map Grid.toRows)
private def box11355_4_gram8_run32 : Option (Grid 12) := box11355_4_gram8_run32Rows.map Grid.ofRows
private theorem box11355_4_gram8_run32_eq : (box11355_4_gram8_run0.bind (run row11355Orientation.signs 16 0x72988297927682b572b5b28592a475b39783b263b843824397a176a1a2617261)) = box11355_4_gram8_run32 := by decide +kernel

private theorem box11355_4_gram8_run : box11355_4_gram2_right.bind (run row11355Orientation.signs 48 0x72988297927682b572b5b28592a475b39783b263b843824397a176a1a2617261934163218490213063b976a971a9b3a791a7ba9790b68496a27661949783867372632143603297a16031324091a793b663b463949783b0439341b04190414031) = box11355_4_gram8_run32 :=
  run_from_eq row11355Orientation.signs 32 16 0x72988297927682b572b5b28592a475b39783b263b843824397a176a1a2617261934163218490213063b976a971a9b3a791a7ba9790b68496a27661949783867372632143603297a16031324091a793b663b463949783b0439341b04190414031 box11355_4_gram8_run0_eq (box11355_4_gram8_run32_eq)

def box11355_4_gram8 : Tree 12 := .close 48 0x72988297927682b572b5b28592a475b39783b263b843824397a176a1a2617261934163218490213063b976a971a9b3a791a7ba9790b68496a27661949783867372632143603297a16031324091a793b663b463949783b0439341b04190414031
private theorem box11355_4_gram8_checked : box11355_4_gram8.checkToFrom row11355Orientation.signs (fun _ => false) box11355_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box11355_4_gram8_run (by decide +kernel)

def box11355_4_gram2 : Tree 12 := .split 2 0x87b3b3a7 3 4 (59293035863653) box11355_4_gram3 box11355_4_gram8
private theorem box11355_4_gram2_checked : box11355_4_gram2.checkToFrom row11355Orientation.signs (fun _ => false) box11355_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box11355_4_gram2_run box11355_4_gram2_left_eq box11355_4_gram2_right_eq box11355_4_gram3_checked box11355_4_gram8_checked

private def box11355_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_4_gram1_right.bind (run row11355Orientation.signs 15 0xb3a9a3b7b376b6a4ba94b9a3ba7363a1a3b9b3a963a9b37693a193ba63a7))).map Grid.toRows)
private def box11355_4_gram9_run0 : Option (Grid 12) := box11355_4_gram9_run0Rows.map Grid.ofRows
private theorem box11355_4_gram9_run0_eq : (box11355_4_gram1_right.bind (run row11355Orientation.signs 15 0xb3a9a3b7b376b6a4ba94b9a3ba7363a1a3b9b3a963a9b37693a193ba63a7)) = box11355_4_gram9_run0 := by decide +kernel

private theorem box11355_4_gram9_run : box11355_4_gram1_right.bind (run row11355Orientation.signs 15 0xb3a9a3b7b376b6a4ba94b9a3ba7363a1a3b9b3a963a9b37693a193ba63a7) = box11355_4_gram9_run0 :=
  box11355_4_gram9_run0_eq

def box11355_4_gram9 : Tree 12 := .close 15 0xb3a9a3b7b376b6a4ba94b9a3ba7363a1a3b9b3a963a9b37693a193ba63a7
private theorem box11355_4_gram9_checked : box11355_4_gram9.checkToFrom row11355Orientation.signs (fun _ => false) box11355_4_gram1_right = true :=
  Tree.checkToFrom_close_eq box11355_4_gram9_run (by decide +kernel)

def box11355_4_gram1 : Tree 12 := .split 5 0x97a176a1a1b4b1766341 3 10 (-95614160328788) box11355_4_gram2 box11355_4_gram9
private theorem box11355_4_gram1_checked : box11355_4_gram1.checkToFrom row11355Orientation.signs (fun _ => false) box11355_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11355_4_gram1_run box11355_4_gram1_left_eq box11355_4_gram1_right_eq box11355_4_gram2_checked box11355_4_gram9_checked

private def box11355_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11355_4_gram0_right.bind (run row11355Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11355_4_gram10_run0 : Option (Grid 12) := box11355_4_gram10_run0Rows.map Grid.ofRows
private theorem box11355_4_gram10_run0_eq : (box11355_4_gram0_right.bind (run row11355Orientation.signs 1 0x3041)) = box11355_4_gram10_run0 := by decide +kernel

private theorem box11355_4_gram10_run : box11355_4_gram0_right.bind (run row11355Orientation.signs 1 0x3041) = box11355_4_gram10_run0 :=
  box11355_4_gram10_run0_eq

def box11355_4_gram10 : Tree 12 := .close 1 0x3041
private theorem box11355_4_gram10_checked : box11355_4_gram10.checkToFrom row11355Orientation.signs (fun _ => false) box11355_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box11355_4_gram10_run (by decide +kernel)

def box11355_4_gram0 : Tree 12 := .split 5 0xa3b797a663b476a1b361 3 4 (100681131799397) box11355_4_gram1 box11355_4_gram10
private theorem box11355_4_gram0_checked : box11355_4_gram0.checkToFrom row11355Orientation.signs (fun _ => false) box11355_4_start = true :=
  Tree.checkToFrom_split_eq box11355_4_gram0_run box11355_4_gram0_left_eq box11355_4_gram0_right_eq box11355_4_gram1_checked box11355_4_gram10_checked

def box11355_4 : CoherenceTree 12 := .box box11355_4_gram0

theorem box11355_4_checked : box11355_4.withAngles row11355Pattern row11355Orientation.signs row11355Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11355Pattern) (s := row11355Orientation.signs) (cuts := row11355Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11355_4_gram0)
    box11355_4_start_eq box11355_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
