module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11138 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11138_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11138Pattern row11138Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box11138_5_start : Option (Grid 12) := box11138_5_startRows.map Grid.ofRows
private theorem box11138_5_start_eq : (some (angleStart row11138Pattern row11138Cuts (205635062673177, 206004498580110))) = box11138_5_start := by decide +kernel

private def box11138_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_start.bind (run row11138Orientation.signs 1 0xa042))).map Grid.toRows)
private def box11138_5_gram0_run0 : Option (Grid 12) := box11138_5_gram0_run0Rows.map Grid.ofRows
private theorem box11138_5_gram0_run0_eq : (box11138_5_start.bind (run row11138Orientation.signs 1 0xa042)) = box11138_5_gram0_run0 := by decide +kernel

private theorem box11138_5_gram0_run : box11138_5_start.bind (run row11138Orientation.signs 1 0xa042) = box11138_5_gram0_run0 :=
  box11138_5_gram0_run0_eq

private def box11138_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram0_run0 0 0 3 4 (101186307127954) false).map Grid.toRows)
private def box11138_5_gram0_left : Option (Grid 12) := box11138_5_gram0_leftRows.map Grid.ofRows
private theorem box11138_5_gram0_left_eq : splitChild? row11138Orientation.signs box11138_5_gram0_run0 0 0 3 4 (101186307127954) false = box11138_5_gram0_left := by decide +kernel

private def box11138_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram0_run0 0 0 3 4 (101186307127954) true).map Grid.toRows)
private def box11138_5_gram0_right : Option (Grid 12) := box11138_5_gram0_rightRows.map Grid.ofRows
private theorem box11138_5_gram0_right_eq : splitChild? row11138Orientation.signs box11138_5_gram0_run0 0 0 3 4 (101186307127954) true = box11138_5_gram0_right := by decide +kernel

private def box11138_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram0_left.bind (run row11138Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11138_5_gram1_run0 : Option (Grid 12) := box11138_5_gram1_run0Rows.map Grid.ofRows
private theorem box11138_5_gram1_run0_eq : (box11138_5_gram0_left.bind (run row11138Orientation.signs 1 0x3210)) = box11138_5_gram1_run0 := by decide +kernel

private theorem box11138_5_gram1_run : box11138_5_gram0_left.bind (run row11138Orientation.signs 1 0x3210) = box11138_5_gram1_run0 :=
  box11138_5_gram1_run0_eq

private def box11138_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram1_run0 0 0 4 7 (-125253412774623) false).map Grid.toRows)
private def box11138_5_gram1_left : Option (Grid 12) := box11138_5_gram1_leftRows.map Grid.ofRows
private theorem box11138_5_gram1_left_eq : splitChild? row11138Orientation.signs box11138_5_gram1_run0 0 0 4 7 (-125253412774623) false = box11138_5_gram1_left := by decide +kernel

private def box11138_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram1_run0 0 0 4 7 (-125253412774623) true).map Grid.toRows)
private def box11138_5_gram1_right : Option (Grid 12) := box11138_5_gram1_rightRows.map Grid.ofRows
private theorem box11138_5_gram1_right_eq : splitChild? row11138Orientation.signs box11138_5_gram1_run0 0 0 4 7 (-125253412774623) true = box11138_5_gram1_right := by decide +kernel

private theorem box11138_5_gram2_run : box11138_5_gram1_left.bind (run row11138Orientation.signs 0 0x0) = box11138_5_gram1_left :=
  run_from_zero row11138Orientation.signs 0 box11138_5_gram1_left

private def box11138_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram1_left 0 0 3 4 (60084930682820) false).map Grid.toRows)
private def box11138_5_gram2_left : Option (Grid 12) := box11138_5_gram2_leftRows.map Grid.ofRows
private theorem box11138_5_gram2_left_eq : splitChild? row11138Orientation.signs box11138_5_gram1_left 0 0 3 4 (60084930682820) false = box11138_5_gram2_left := by decide +kernel

private def box11138_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram1_left 0 0 3 4 (60084930682820) true).map Grid.toRows)
private def box11138_5_gram2_right : Option (Grid 12) := box11138_5_gram2_rightRows.map Grid.ofRows
private theorem box11138_5_gram2_right_eq : splitChild? row11138Orientation.signs box11138_5_gram1_left 0 0 3 4 (60084930682820) true = box11138_5_gram2_right := by decide +kernel

private theorem box11138_5_gram3_run : box11138_5_gram2_left.bind (run row11138Orientation.signs 0 0x0) = box11138_5_gram2_left :=
  run_from_zero row11138Orientation.signs 0 box11138_5_gram2_left

private def box11138_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram2_left 0 0 4 7 (-165628955677367) false).map Grid.toRows)
private def box11138_5_gram3_left : Option (Grid 12) := box11138_5_gram3_leftRows.map Grid.ofRows
private theorem box11138_5_gram3_left_eq : splitChild? row11138Orientation.signs box11138_5_gram2_left 0 0 4 7 (-165628955677367) false = box11138_5_gram3_left := by decide +kernel

private def box11138_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram2_left 0 0 4 7 (-165628955677367) true).map Grid.toRows)
private def box11138_5_gram3_right : Option (Grid 12) := box11138_5_gram3_rightRows.map Grid.ofRows
private theorem box11138_5_gram3_right_eq : splitChild? row11138Orientation.signs box11138_5_gram2_left 0 0 4 7 (-165628955677367) true = box11138_5_gram3_right := by decide +kernel

private def box11138_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram3_left.bind (run row11138Orientation.signs 2 0xa6749374))).map Grid.toRows)
private def box11138_5_gram4_run0 : Option (Grid 12) := box11138_5_gram4_run0Rows.map Grid.ofRows
private theorem box11138_5_gram4_run0_eq : (box11138_5_gram3_left.bind (run row11138Orientation.signs 2 0xa6749374)) = box11138_5_gram4_run0 := by decide +kernel

private theorem box11138_5_gram4_run : box11138_5_gram3_left.bind (run row11138Orientation.signs 2 0xa6749374) = box11138_5_gram4_run0 :=
  box11138_5_gram4_run0_eq

private def box11138_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram4_run0 0 0 3 4 (39534242460253) false).map Grid.toRows)
private def box11138_5_gram4_left : Option (Grid 12) := box11138_5_gram4_leftRows.map Grid.ofRows
private theorem box11138_5_gram4_left_eq : splitChild? row11138Orientation.signs box11138_5_gram4_run0 0 0 3 4 (39534242460253) false = box11138_5_gram4_left := by decide +kernel

private def box11138_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram4_run0 0 0 3 4 (39534242460253) true).map Grid.toRows)
private def box11138_5_gram4_right : Option (Grid 12) := box11138_5_gram4_rightRows.map Grid.ofRows
private theorem box11138_5_gram4_right_eq : splitChild? row11138Orientation.signs box11138_5_gram4_run0 0 0 3 4 (39534242460253) true = box11138_5_gram4_right := by decide +kernel

private def box11138_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram4_left.bind (run row11138Orientation.signs 5 0xa8638143639484734031))).map Grid.toRows)
private def box11138_5_gram5_run0 : Option (Grid 12) := box11138_5_gram5_run0Rows.map Grid.ofRows
private theorem box11138_5_gram5_run0_eq : (box11138_5_gram4_left.bind (run row11138Orientation.signs 5 0xa8638143639484734031)) = box11138_5_gram5_run0 := by decide +kernel

private theorem box11138_5_gram5_run : box11138_5_gram4_left.bind (run row11138Orientation.signs 5 0xa8638143639484734031) = box11138_5_gram5_run0 :=
  box11138_5_gram5_run0_eq

private def box11138_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram5_run0 0 0 4 7 (-185816727128739) false).map Grid.toRows)
private def box11138_5_gram5_left : Option (Grid 12) := box11138_5_gram5_leftRows.map Grid.ofRows
private theorem box11138_5_gram5_left_eq : splitChild? row11138Orientation.signs box11138_5_gram5_run0 0 0 4 7 (-185816727128739) false = box11138_5_gram5_left := by decide +kernel

private def box11138_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram5_run0 0 0 4 7 (-185816727128739) true).map Grid.toRows)
private def box11138_5_gram5_right : Option (Grid 12) := box11138_5_gram5_rightRows.map Grid.ofRows
private theorem box11138_5_gram5_right_eq : splitChild? row11138Orientation.signs box11138_5_gram5_run0 0 0 4 7 (-185816727128739) true = box11138_5_gram5_right := by decide +kernel

private def box11138_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram5_left.bind (run row11138Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11138_5_gram6_run0 : Option (Grid 12) := box11138_5_gram6_run0Rows.map Grid.ofRows
private theorem box11138_5_gram6_run0_eq : (box11138_5_gram5_left.bind (run row11138Orientation.signs 1 0x7041)) = box11138_5_gram6_run0 := by decide +kernel

private theorem box11138_5_gram6_run : box11138_5_gram5_left.bind (run row11138Orientation.signs 1 0x7041) = box11138_5_gram6_run0 :=
  box11138_5_gram6_run0_eq

def box11138_5_gram6 : Tree 12 := .close 1 0x7041
private theorem box11138_5_gram6_checked : box11138_5_gram6.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box11138_5_gram6_run (by decide +kernel)

private def box11138_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram5_right.bind (run row11138Orientation.signs 15 0x84b9b39898a7a9649364a843a86184a763a7a697a6749374a17491749764))).map Grid.toRows)
private def box11138_5_gram7_run0 : Option (Grid 12) := box11138_5_gram7_run0Rows.map Grid.ofRows
private theorem box11138_5_gram7_run0_eq : (box11138_5_gram5_right.bind (run row11138Orientation.signs 15 0x84b9b39898a7a9649364a843a86184a763a7a697a6749374a17491749764)) = box11138_5_gram7_run0 := by decide +kernel

private theorem box11138_5_gram7_run : box11138_5_gram5_right.bind (run row11138Orientation.signs 15 0x84b9b39898a7a9649364a843a86184a763a7a697a6749374a17491749764) = box11138_5_gram7_run0 :=
  box11138_5_gram7_run0_eq

private def box11138_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram7_run0 0 0 3 4 (29258898348969) false).map Grid.toRows)
private def box11138_5_gram7_left : Option (Grid 12) := box11138_5_gram7_leftRows.map Grid.ofRows
private theorem box11138_5_gram7_left_eq : splitChild? row11138Orientation.signs box11138_5_gram7_run0 0 0 3 4 (29258898348969) false = box11138_5_gram7_left := by decide +kernel

private def box11138_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram7_run0 0 0 3 4 (29258898348969) true).map Grid.toRows)
private def box11138_5_gram7_right : Option (Grid 12) := box11138_5_gram7_rightRows.map Grid.ofRows
private theorem box11138_5_gram7_right_eq : splitChild? row11138Orientation.signs box11138_5_gram7_run0 0 0 3 4 (29258898348969) true = box11138_5_gram7_right := by decide +kernel

private def box11138_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram7_left.bind (run row11138Orientation.signs 17 0xb394b384b493b483b342b2a5b3849364ba93b493b243a2433240b39863849364b493))).map Grid.toRows)
private def box11138_5_gram8_run0 : Option (Grid 12) := box11138_5_gram8_run0Rows.map Grid.ofRows
private theorem box11138_5_gram8_run0_eq : (box11138_5_gram7_left.bind (run row11138Orientation.signs 17 0xb394b384b493b483b342b2a5b3849364ba93b493b243a2433240b39863849364b493)) = box11138_5_gram8_run0 := by decide +kernel

private theorem box11138_5_gram8_run : box11138_5_gram7_left.bind (run row11138Orientation.signs 17 0xb394b384b493b483b342b2a5b3849364ba93b493b243a2433240b39863849364b493) = box11138_5_gram8_run0 :=
  box11138_5_gram8_run0_eq

def box11138_5_gram8 : Tree 12 := .close 17 0xb394b384b493b483b342b2a5b3849364ba93b493b243a2433240b39863849364b493
private theorem box11138_5_gram8_checked : box11138_5_gram8.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram7_left = true :=
  Tree.checkToFrom_close_eq box11138_5_gram8_run (by decide +kernel)

private def box11138_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram7_right.bind (run row11138Orientation.signs 11 0x43b2b4323240b2a5b384ba93b493a243934140313240))).map Grid.toRows)
private def box11138_5_gram9_run0 : Option (Grid 12) := box11138_5_gram9_run0Rows.map Grid.ofRows
private theorem box11138_5_gram9_run0_eq : (box11138_5_gram7_right.bind (run row11138Orientation.signs 11 0x43b2b4323240b2a5b384ba93b493a243934140313240)) = box11138_5_gram9_run0 := by decide +kernel

private theorem box11138_5_gram9_run : box11138_5_gram7_right.bind (run row11138Orientation.signs 11 0x43b2b4323240b2a5b384ba93b493a243934140313240) = box11138_5_gram9_run0 :=
  box11138_5_gram9_run0_eq

def box11138_5_gram9 : Tree 12 := .close 11 0x43b2b4323240b2a5b384ba93b493a243934140313240
private theorem box11138_5_gram9_checked : box11138_5_gram9.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box11138_5_gram9_run (by decide +kernel)

def box11138_5_gram7 : Tree 12 := .split 15 0x84b9b39898a7a9649364a843a86184a763a7a697a6749374a17491749764 3 4 (29258898348969) box11138_5_gram8 box11138_5_gram9
private theorem box11138_5_gram7_checked : box11138_5_gram7.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram5_right = true :=
  Tree.checkToFrom_split_eq box11138_5_gram7_run box11138_5_gram7_left_eq box11138_5_gram7_right_eq box11138_5_gram8_checked box11138_5_gram9_checked

def box11138_5_gram5 : Tree 12 := .split 5 0xa8638143639484734031 4 7 (-185816727128739) box11138_5_gram6 box11138_5_gram7
private theorem box11138_5_gram5_checked : box11138_5_gram5.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram4_left = true :=
  Tree.checkToFrom_split_eq box11138_5_gram5_run box11138_5_gram5_left_eq box11138_5_gram5_right_eq box11138_5_gram6_checked box11138_5_gram7_checked

private def box11138_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram4_right.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_5_gram10_run0 : Option (Grid 12) := box11138_5_gram10_run0Rows.map Grid.ofRows
private theorem box11138_5_gram10_run0_eq : (box11138_5_gram4_right.bind (run row11138Orientation.signs 1 0x7043)) = box11138_5_gram10_run0 := by decide +kernel

private theorem box11138_5_gram10_run : box11138_5_gram4_right.bind (run row11138Orientation.signs 1 0x7043) = box11138_5_gram10_run0 :=
  box11138_5_gram10_run0_eq

def box11138_5_gram10 : Tree 12 := .close 1 0x7043
private theorem box11138_5_gram10_checked : box11138_5_gram10.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box11138_5_gram10_run (by decide +kernel)

def box11138_5_gram4 : Tree 12 := .split 2 0xa6749374 3 4 (39534242460253) box11138_5_gram5 box11138_5_gram10
private theorem box11138_5_gram4_checked : box11138_5_gram4.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram3_left = true :=
  Tree.checkToFrom_split_eq box11138_5_gram4_run box11138_5_gram4_left_eq box11138_5_gram4_right_eq box11138_5_gram5_checked box11138_5_gram10_checked

private theorem box11138_5_gram11_run : box11138_5_gram3_right.bind (run row11138Orientation.signs 0 0x0) = box11138_5_gram3_right :=
  run_from_zero row11138Orientation.signs 0 box11138_5_gram3_right

private def box11138_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram3_right 0 0 3 4 (39534242460253) false).map Grid.toRows)
private def box11138_5_gram11_left : Option (Grid 12) := box11138_5_gram11_leftRows.map Grid.ofRows
private theorem box11138_5_gram11_left_eq : splitChild? row11138Orientation.signs box11138_5_gram3_right 0 0 3 4 (39534242460253) false = box11138_5_gram11_left := by decide +kernel

private def box11138_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram3_right 0 0 3 4 (39534242460253) true).map Grid.toRows)
private def box11138_5_gram11_right : Option (Grid 12) := box11138_5_gram11_rightRows.map Grid.ofRows
private theorem box11138_5_gram11_right_eq : splitChild? row11138Orientation.signs box11138_5_gram3_right 0 0 3 4 (39534242460253) true = box11138_5_gram11_right := by decide +kernel

private def box11138_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram11_left.bind (run row11138Orientation.signs 3 0x827332404031))).map Grid.toRows)
private def box11138_5_gram12_run0 : Option (Grid 12) := box11138_5_gram12_run0Rows.map Grid.ofRows
private theorem box11138_5_gram12_run0_eq : (box11138_5_gram11_left.bind (run row11138Orientation.signs 3 0x827332404031)) = box11138_5_gram12_run0 := by decide +kernel

private theorem box11138_5_gram12_run : box11138_5_gram11_left.bind (run row11138Orientation.signs 3 0x827332404031) = box11138_5_gram12_run0 :=
  box11138_5_gram12_run0_eq

private def box11138_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram12_run0 0 0 4 7 (-145441184225995) false).map Grid.toRows)
private def box11138_5_gram12_left : Option (Grid 12) := box11138_5_gram12_leftRows.map Grid.ofRows
private theorem box11138_5_gram12_left_eq : splitChild? row11138Orientation.signs box11138_5_gram12_run0 0 0 4 7 (-145441184225995) false = box11138_5_gram12_left := by decide +kernel

private def box11138_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram12_run0 0 0 4 7 (-145441184225995) true).map Grid.toRows)
private def box11138_5_gram12_right : Option (Grid 12) := box11138_5_gram12_rightRows.map Grid.ofRows
private theorem box11138_5_gram12_right_eq : splitChild? row11138Orientation.signs box11138_5_gram12_run0 0 0 4 7 (-145441184225995) true = box11138_5_gram12_right := by decide +kernel

private def box11138_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram12_left.bind (run row11138Orientation.signs 7 0xa964a86363a7a29663a4a6749764))).map Grid.toRows)
private def box11138_5_gram13_run0 : Option (Grid 12) := box11138_5_gram13_run0Rows.map Grid.ofRows
private theorem box11138_5_gram13_run0_eq : (box11138_5_gram12_left.bind (run row11138Orientation.signs 7 0xa964a86363a7a29663a4a6749764)) = box11138_5_gram13_run0 := by decide +kernel

private theorem box11138_5_gram13_run : box11138_5_gram12_left.bind (run row11138Orientation.signs 7 0xa964a86363a7a29663a4a6749764) = box11138_5_gram13_run0 :=
  box11138_5_gram13_run0_eq

private def box11138_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram13_run0 0 0 3 4 (29258898348969) false).map Grid.toRows)
private def box11138_5_gram13_left : Option (Grid 12) := box11138_5_gram13_leftRows.map Grid.ofRows
private theorem box11138_5_gram13_left_eq : splitChild? row11138Orientation.signs box11138_5_gram13_run0 0 0 3 4 (29258898348969) false = box11138_5_gram13_left := by decide +kernel

private def box11138_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram13_run0 0 0 3 4 (29258898348969) true).map Grid.toRows)
private def box11138_5_gram13_right : Option (Grid 12) := box11138_5_gram13_rightRows.map Grid.ofRows
private theorem box11138_5_gram13_right_eq : splitChild? row11138Orientation.signs box11138_5_gram13_run0 0 0 3 4 (29258898348969) true = box11138_5_gram13_right := by decide +kernel

private def box11138_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram13_left.bind (run row11138Orientation.signs 10 0xa84384b998a7a843324084a763a48473a2434031))).map Grid.toRows)
private def box11138_5_gram14_run0 : Option (Grid 12) := box11138_5_gram14_run0Rows.map Grid.ofRows
private theorem box11138_5_gram14_run0_eq : (box11138_5_gram13_left.bind (run row11138Orientation.signs 10 0xa84384b998a7a843324084a763a48473a2434031)) = box11138_5_gram14_run0 := by decide +kernel

private theorem box11138_5_gram14_run : box11138_5_gram13_left.bind (run row11138Orientation.signs 10 0xa84384b998a7a843324084a763a48473a2434031) = box11138_5_gram14_run0 :=
  box11138_5_gram14_run0_eq

private def box11138_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram14_run0 0 0 4 7 (-155535069951681) false).map Grid.toRows)
private def box11138_5_gram14_left : Option (Grid 12) := box11138_5_gram14_leftRows.map Grid.ofRows
private theorem box11138_5_gram14_left_eq : splitChild? row11138Orientation.signs box11138_5_gram14_run0 0 0 4 7 (-155535069951681) false = box11138_5_gram14_left := by decide +kernel

private def box11138_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram14_run0 0 0 4 7 (-155535069951681) true).map Grid.toRows)
private def box11138_5_gram14_right : Option (Grid 12) := box11138_5_gram14_rightRows.map Grid.ofRows
private theorem box11138_5_gram14_right_eq : splitChild? row11138Orientation.signs box11138_5_gram14_run0 0 0 4 7 (-155535069951681) true = box11138_5_gram14_right := by decide +kernel

private def box11138_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram14_left.bind (run row11138Orientation.signs 16 0xb2a5b2848264ba93b493b243824384b9b39898a79376a9749374637497648473))).map Grid.toRows)
private def box11138_5_gram15_run0 : Option (Grid 12) := box11138_5_gram15_run0Rows.map Grid.ofRows
private theorem box11138_5_gram15_run0_eq : (box11138_5_gram14_left.bind (run row11138Orientation.signs 16 0xb2a5b2848264ba93b493b243824384b9b39898a79376a9749374637497648473)) = box11138_5_gram15_run0 := by decide +kernel

private theorem box11138_5_gram15_run : box11138_5_gram14_left.bind (run row11138Orientation.signs 16 0xb2a5b2848264ba93b493b243824384b9b39898a79376a9749374637497648473) = box11138_5_gram15_run0 :=
  box11138_5_gram15_run0_eq

def box11138_5_gram15 : Tree 12 := .close 16 0xb2a5b2848264ba93b493b243824384b9b39898a79376a9749374637497648473
private theorem box11138_5_gram15_checked : box11138_5_gram15.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram14_left = true :=
  Tree.checkToFrom_close_eq box11138_5_gram15_run (by decide +kernel)

private def box11138_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram14_right.bind (run row11138Orientation.signs 18 0xb394b3849374b493b483b342b498b39898a7937663a4a974a674a3749374a86497648473))).map Grid.toRows)
private def box11138_5_gram16_run0 : Option (Grid 12) := box11138_5_gram16_run0Rows.map Grid.ofRows
private theorem box11138_5_gram16_run0_eq : (box11138_5_gram14_right.bind (run row11138Orientation.signs 18 0xb394b3849374b493b483b342b498b39898a7937663a4a974a674a3749374a86497648473)) = box11138_5_gram16_run0 := by decide +kernel

private theorem box11138_5_gram16_run : box11138_5_gram14_right.bind (run row11138Orientation.signs 18 0xb394b3849374b493b483b342b498b39898a7937663a4a974a674a3749374a86497648473) = box11138_5_gram16_run0 :=
  box11138_5_gram16_run0_eq

def box11138_5_gram16 : Tree 12 := .close 18 0xb394b3849374b493b483b342b498b39898a7937663a4a974a674a3749374a86497648473
private theorem box11138_5_gram16_checked : box11138_5_gram16.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box11138_5_gram16_run (by decide +kernel)

def box11138_5_gram14 : Tree 12 := .split 10 0xa84384b998a7a843324084a763a48473a2434031 4 7 (-155535069951681) box11138_5_gram15 box11138_5_gram16
private theorem box11138_5_gram14_checked : box11138_5_gram14.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram13_left = true :=
  Tree.checkToFrom_split_eq box11138_5_gram14_run box11138_5_gram14_left_eq box11138_5_gram14_right_eq box11138_5_gram15_checked box11138_5_gram16_checked

private def box11138_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram13_right.bind (run row11138Orientation.signs 32 0x825442b354a3b493b342b432843242808540534084b982b9b39898a79286b2a5508454a3ba93b493a843b2438243804354a2937284b953b8b39898a7936472a3a863a243924353626342726132409374936484734031))).map Grid.toRows)
private def box11138_5_gram17_run0 : Option (Grid 12) := box11138_5_gram17_run0Rows.map Grid.ofRows
private theorem box11138_5_gram17_run0_eq : (box11138_5_gram13_right.bind (run row11138Orientation.signs 32 0x825442b354a3b493b342b432843242808540534084b982b9b39898a79286b2a5508454a3ba93b493a843b2438243804354a2937284b953b8b39898a7936472a3a863a243924353626342726132409374936484734031)) = box11138_5_gram17_run0 := by decide +kernel

private def box11138_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram17_run0.bind (run row11138Orientation.signs 11 0x825442b354a3b493b342b432843242808540534084b9))).map Grid.toRows)
private def box11138_5_gram17_run32 : Option (Grid 12) := box11138_5_gram17_run32Rows.map Grid.ofRows
private theorem box11138_5_gram17_run32_eq : (box11138_5_gram17_run0.bind (run row11138Orientation.signs 11 0x825442b354a3b493b342b432843242808540534084b9)) = box11138_5_gram17_run32 := by decide +kernel

private theorem box11138_5_gram17_run : box11138_5_gram13_right.bind (run row11138Orientation.signs 43 0x825442b354a3b493b342b432843242808540534084b982b9b39898a79286b2a5508454a3ba93b493a843b2438243804354a2937284b953b8b39898a7936472a3a863a243924353626342726132409374936484734031) = box11138_5_gram17_run32 :=
  run_from_eq row11138Orientation.signs 32 11 0x825442b354a3b493b342b432843242808540534084b982b9b39898a79286b2a5508454a3ba93b493a843b2438243804354a2937284b953b8b39898a7936472a3a863a243924353626342726132409374936484734031 box11138_5_gram17_run0_eq (box11138_5_gram17_run32_eq)

def box11138_5_gram17 : Tree 12 := .close 43 0x825442b354a3b493b342b432843242808540534084b982b9b39898a79286b2a5508454a3ba93b493a843b2438243804354a2937284b953b8b39898a7936472a3a863a243924353626342726132409374936484734031
private theorem box11138_5_gram17_checked : box11138_5_gram17.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box11138_5_gram17_run (by decide +kernel)

def box11138_5_gram13 : Tree 12 := .split 7 0xa964a86363a7a29663a4a6749764 3 4 (29258898348969) box11138_5_gram14 box11138_5_gram17
private theorem box11138_5_gram13_checked : box11138_5_gram13.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box11138_5_gram13_run box11138_5_gram13_left_eq box11138_5_gram13_right_eq box11138_5_gram14_checked box11138_5_gram17_checked

private def box11138_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram12_right.bind (run row11138Orientation.signs 8 0xb4a9a2966374a96465a463a4a6749764))).map Grid.toRows)
private def box11138_5_gram18_run0 : Option (Grid 12) := box11138_5_gram18_run0Rows.map Grid.ofRows
private theorem box11138_5_gram18_run0_eq : (box11138_5_gram12_right.bind (run row11138Orientation.signs 8 0xb4a9a2966374a96465a463a4a6749764)) = box11138_5_gram18_run0 := by decide +kernel

private theorem box11138_5_gram18_run : box11138_5_gram12_right.bind (run row11138Orientation.signs 8 0xb4a9a2966374a96465a463a4a6749764) = box11138_5_gram18_run0 :=
  box11138_5_gram18_run0_eq

private def box11138_5_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram18_run0 0 0 3 4 (29258898348969) false).map Grid.toRows)
private def box11138_5_gram18_left : Option (Grid 12) := box11138_5_gram18_leftRows.map Grid.ofRows
private theorem box11138_5_gram18_left_eq : splitChild? row11138Orientation.signs box11138_5_gram18_run0 0 0 3 4 (29258898348969) false = box11138_5_gram18_left := by decide +kernel

private def box11138_5_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram18_run0 0 0 3 4 (29258898348969) true).map Grid.toRows)
private def box11138_5_gram18_right : Option (Grid 12) := box11138_5_gram18_rightRows.map Grid.ofRows
private theorem box11138_5_gram18_right_eq : splitChild? row11138Orientation.signs box11138_5_gram18_run0 0 0 3 4 (29258898348969) true = box11138_5_gram18_right := by decide +kernel

private def box11138_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram18_left.bind (run row11138Orientation.signs 26 0xa25454b354a3b49353a2937253424230b384327454a372a384738463a243924354a25362324053a7a397937463749364a2434031))).map Grid.toRows)
private def box11138_5_gram19_run0 : Option (Grid 12) := box11138_5_gram19_run0Rows.map Grid.ofRows
private theorem box11138_5_gram19_run0_eq : (box11138_5_gram18_left.bind (run row11138Orientation.signs 26 0xa25454b354a3b49353a2937253424230b384327454a372a384738463a243924354a25362324053a7a397937463749364a2434031)) = box11138_5_gram19_run0 := by decide +kernel

private theorem box11138_5_gram19_run : box11138_5_gram18_left.bind (run row11138Orientation.signs 26 0xa25454b354a3b49353a2937253424230b384327454a372a384738463a243924354a25362324053a7a397937463749364a2434031) = box11138_5_gram19_run0 :=
  box11138_5_gram19_run0_eq

def box11138_5_gram19 : Tree 12 := .close 26 0xa25454b354a3b49353a2937253424230b384327454a372a384738463a243924354a25362324053a7a397937463749364a2434031
private theorem box11138_5_gram19_checked : box11138_5_gram19.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram18_left = true :=
  Tree.checkToFrom_close_eq box11138_5_gram19_run (by decide +kernel)

private def box11138_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram18_right.bind (run row11138Orientation.signs 5 0x72637243634232404031))).map Grid.toRows)
private def box11138_5_gram20_run0 : Option (Grid 12) := box11138_5_gram20_run0Rows.map Grid.ofRows
private theorem box11138_5_gram20_run0_eq : (box11138_5_gram18_right.bind (run row11138Orientation.signs 5 0x72637243634232404031)) = box11138_5_gram20_run0 := by decide +kernel

private theorem box11138_5_gram20_run : box11138_5_gram18_right.bind (run row11138Orientation.signs 5 0x72637243634232404031) = box11138_5_gram20_run0 :=
  box11138_5_gram20_run0_eq

def box11138_5_gram20 : Tree 12 := .close 5 0x72637243634232404031
private theorem box11138_5_gram20_checked : box11138_5_gram20.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram18_right = true :=
  Tree.checkToFrom_close_eq box11138_5_gram20_run (by decide +kernel)

def box11138_5_gram18 : Tree 12 := .split 8 0xb4a9a2966374a96465a463a4a6749764 3 4 (29258898348969) box11138_5_gram19 box11138_5_gram20
private theorem box11138_5_gram18_checked : box11138_5_gram18.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box11138_5_gram18_run box11138_5_gram18_left_eq box11138_5_gram18_right_eq box11138_5_gram19_checked box11138_5_gram20_checked

def box11138_5_gram12 : Tree 12 := .split 3 0x827332404031 4 7 (-145441184225995) box11138_5_gram13 box11138_5_gram18
private theorem box11138_5_gram12_checked : box11138_5_gram12.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram11_left = true :=
  Tree.checkToFrom_split_eq box11138_5_gram12_run box11138_5_gram12_left_eq box11138_5_gram12_right_eq box11138_5_gram13_checked box11138_5_gram18_checked

private def box11138_5_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram11_right.bind (run row11138Orientation.signs 10 0xa8728273726172a3a243214363423240a0434031))).map Grid.toRows)
private def box11138_5_gram21_run0 : Option (Grid 12) := box11138_5_gram21_run0Rows.map Grid.ofRows
private theorem box11138_5_gram21_run0_eq : (box11138_5_gram11_right.bind (run row11138Orientation.signs 10 0xa8728273726172a3a243214363423240a0434031)) = box11138_5_gram21_run0 := by decide +kernel

private theorem box11138_5_gram21_run : box11138_5_gram11_right.bind (run row11138Orientation.signs 10 0xa8728273726172a3a243214363423240a0434031) = box11138_5_gram21_run0 :=
  box11138_5_gram21_run0_eq

private def box11138_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram21_run0 0 0 4 7 (-145441184225995) false).map Grid.toRows)
private def box11138_5_gram21_left : Option (Grid 12) := box11138_5_gram21_leftRows.map Grid.ofRows
private theorem box11138_5_gram21_left_eq : splitChild? row11138Orientation.signs box11138_5_gram21_run0 0 0 4 7 (-145441184225995) false = box11138_5_gram21_left := by decide +kernel

private def box11138_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram21_run0 0 0 4 7 (-145441184225995) true).map Grid.toRows)
private def box11138_5_gram21_right : Option (Grid 12) := box11138_5_gram21_rightRows.map Grid.ofRows
private theorem box11138_5_gram21_right_eq : splitChild? row11138Orientation.signs box11138_5_gram21_run0 0 0 4 7 (-145441184225995) true = box11138_5_gram21_right := by decide +kernel

private def box11138_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram21_left.bind (run row11138Orientation.signs 32 0x42a5a2435482854082403240842082b992b892864286b2a58264ba93b2438243804354a2506284b9b4a9b39898a7a2966084a9649364a8639372936284a763a79276a67497648473))).map Grid.toRows)
private def box11138_5_gram22_run0 : Option (Grid 12) := box11138_5_gram22_run0Rows.map Grid.ofRows
private theorem box11138_5_gram22_run0_eq : (box11138_5_gram21_left.bind (run row11138Orientation.signs 32 0x42a5a2435482854082403240842082b992b892864286b2a58264ba93b2438243804354a2506284b9b4a9b39898a7a2966084a9649364a8639372936284a763a79276a67497648473)) = box11138_5_gram22_run0 := by decide +kernel

private def box11138_5_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram22_run0.bind (run row11138Orientation.signs 4 0x42a5a24354828540))).map Grid.toRows)
private def box11138_5_gram22_run32 : Option (Grid 12) := box11138_5_gram22_run32Rows.map Grid.ofRows
private theorem box11138_5_gram22_run32_eq : (box11138_5_gram22_run0.bind (run row11138Orientation.signs 4 0x42a5a24354828540)) = box11138_5_gram22_run32 := by decide +kernel

private theorem box11138_5_gram22_run : box11138_5_gram21_left.bind (run row11138Orientation.signs 36 0x42a5a2435482854082403240842082b992b892864286b2a58264ba93b2438243804354a2506284b9b4a9b39898a7a2966084a9649364a8639372936284a763a79276a67497648473) = box11138_5_gram22_run32 :=
  run_from_eq row11138Orientation.signs 32 4 0x42a5a2435482854082403240842082b992b892864286b2a58264ba93b2438243804354a2506284b9b4a9b39898a7a2966084a9649364a8639372936284a763a79276a67497648473 box11138_5_gram22_run0_eq (box11138_5_gram22_run32_eq)

def box11138_5_gram22 : Tree 12 := .close 36 0x42a5a2435482854082403240842082b992b892864286b2a58264ba93b2438243804354a2506284b9b4a9b39898a7a2966084a9649364a8639372936284a763a79276a67497648473
private theorem box11138_5_gram22_checked : box11138_5_gram22.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram21_left = true :=
  Tree.checkToFrom_close_eq box11138_5_gram22_run (by decide +kernel)

private def box11138_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram21_right.bind (run row11138Orientation.signs 29 0x82b5b2a5ba93b24382439372854084b9b4a9b39898a793a7a96492647264a863804354a250a2937284629362634284a7a2964276a67492749764))).map Grid.toRows)
private def box11138_5_gram23_run0 : Option (Grid 12) := box11138_5_gram23_run0Rows.map Grid.ofRows
private theorem box11138_5_gram23_run0_eq : (box11138_5_gram21_right.bind (run row11138Orientation.signs 29 0x82b5b2a5ba93b24382439372854084b9b4a9b39898a793a7a96492647264a863804354a250a2937284629362634284a7a2964276a67492749764)) = box11138_5_gram23_run0 := by decide +kernel

private theorem box11138_5_gram23_run : box11138_5_gram21_right.bind (run row11138Orientation.signs 29 0x82b5b2a5ba93b24382439372854084b9b4a9b39898a793a7a96492647264a863804354a250a2937284629362634284a7a2964276a67492749764) = box11138_5_gram23_run0 :=
  box11138_5_gram23_run0_eq

def box11138_5_gram23 : Tree 12 := .close 29 0x82b5b2a5ba93b24382439372854084b9b4a9b39898a793a7a96492647264a863804354a250a2937284629362634284a7a2964276a67492749764
private theorem box11138_5_gram23_checked : box11138_5_gram23.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box11138_5_gram23_run (by decide +kernel)

def box11138_5_gram21 : Tree 12 := .split 10 0xa8728273726172a3a243214363423240a0434031 4 7 (-145441184225995) box11138_5_gram22 box11138_5_gram23
private theorem box11138_5_gram21_checked : box11138_5_gram21.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram11_right = true :=
  Tree.checkToFrom_split_eq box11138_5_gram21_run box11138_5_gram21_left_eq box11138_5_gram21_right_eq box11138_5_gram22_checked box11138_5_gram23_checked

def box11138_5_gram11 : Tree 12 := .split 0 0x0 3 4 (39534242460253) box11138_5_gram12 box11138_5_gram21
private theorem box11138_5_gram11_checked : box11138_5_gram11.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram3_right = true :=
  Tree.checkToFrom_split_eq box11138_5_gram11_run box11138_5_gram11_left_eq box11138_5_gram11_right_eq box11138_5_gram12_checked box11138_5_gram21_checked

def box11138_5_gram3 : Tree 12 := .split 0 0x0 4 7 (-165628955677367) box11138_5_gram4 box11138_5_gram11
private theorem box11138_5_gram3_checked : box11138_5_gram3.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram2_left = true :=
  Tree.checkToFrom_split_eq box11138_5_gram3_run box11138_5_gram3_left_eq box11138_5_gram3_right_eq box11138_5_gram4_checked box11138_5_gram11_checked

private def box11138_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram2_right.bind (run row11138Orientation.signs 5 0x82737263634232404031))).map Grid.toRows)
private def box11138_5_gram24_run0 : Option (Grid 12) := box11138_5_gram24_run0Rows.map Grid.ofRows
private theorem box11138_5_gram24_run0_eq : (box11138_5_gram2_right.bind (run row11138Orientation.signs 5 0x82737263634232404031)) = box11138_5_gram24_run0 := by decide +kernel

private theorem box11138_5_gram24_run : box11138_5_gram2_right.bind (run row11138Orientation.signs 5 0x82737263634232404031) = box11138_5_gram24_run0 :=
  box11138_5_gram24_run0_eq

private def box11138_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram24_run0 0 0 4 7 (-148372809245432) false).map Grid.toRows)
private def box11138_5_gram24_left : Option (Grid 12) := box11138_5_gram24_leftRows.map Grid.ofRows
private theorem box11138_5_gram24_left_eq : splitChild? row11138Orientation.signs box11138_5_gram24_run0 0 0 4 7 (-148372809245432) false = box11138_5_gram24_left := by decide +kernel

private def box11138_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram24_run0 0 0 4 7 (-148372809245432) true).map Grid.toRows)
private def box11138_5_gram24_right : Option (Grid 12) := box11138_5_gram24_rightRows.map Grid.ofRows
private theorem box11138_5_gram24_right_eq : splitChild? row11138Orientation.signs box11138_5_gram24_run0 0 0 4 7 (-148372809245432) true = box11138_5_gram24_right := by decide +kernel

private def box11138_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram24_left.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_5_gram25_run0 : Option (Grid 12) := box11138_5_gram25_run0Rows.map Grid.ofRows
private theorem box11138_5_gram25_run0_eq : (box11138_5_gram24_left.bind (run row11138Orientation.signs 1 0x7043)) = box11138_5_gram25_run0 := by decide +kernel

private theorem box11138_5_gram25_run : box11138_5_gram24_left.bind (run row11138Orientation.signs 1 0x7043) = box11138_5_gram25_run0 :=
  box11138_5_gram25_run0_eq

def box11138_5_gram25 : Tree 12 := .close 1 0x7043
private theorem box11138_5_gram25_checked : box11138_5_gram25.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box11138_5_gram25_run (by decide +kernel)

private def box11138_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram24_right.bind (run row11138Orientation.signs 25 0xb39892864286826484629062824092866084846282408462824084b9b4a998a786a793a7a964a86384a763a7a67493749764))).map Grid.toRows)
private def box11138_5_gram26_run0 : Option (Grid 12) := box11138_5_gram26_run0Rows.map Grid.ofRows
private theorem box11138_5_gram26_run0_eq : (box11138_5_gram24_right.bind (run row11138Orientation.signs 25 0xb39892864286826484629062824092866084846282408462824084b9b4a998a786a793a7a964a86384a763a7a67493749764)) = box11138_5_gram26_run0 := by decide +kernel

private theorem box11138_5_gram26_run : box11138_5_gram24_right.bind (run row11138Orientation.signs 25 0xb39892864286826484629062824092866084846282408462824084b9b4a998a786a793a7a964a86384a763a7a67493749764) = box11138_5_gram26_run0 :=
  box11138_5_gram26_run0_eq

private def box11138_5_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram26_run0 0 0 3 4 (80635618905387) false).map Grid.toRows)
private def box11138_5_gram26_left : Option (Grid 12) := box11138_5_gram26_leftRows.map Grid.ofRows
private theorem box11138_5_gram26_left_eq : splitChild? row11138Orientation.signs box11138_5_gram26_run0 0 0 3 4 (80635618905387) false = box11138_5_gram26_left := by decide +kernel

private def box11138_5_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram26_run0 0 0 3 4 (80635618905387) true).map Grid.toRows)
private def box11138_5_gram26_right : Option (Grid 12) := box11138_5_gram26_rightRows.map Grid.ofRows
private theorem box11138_5_gram26_right_eq : splitChild? row11138Orientation.signs box11138_5_gram26_run0 0 0 3 4 (80635618905387) true = box11138_5_gram26_right := by decide +kernel

private def box11138_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram26_left.bind (run row11138Orientation.signs 27 0x63b8b386b694b394b493b4826342934082403240b39898a786a74286a863b24382439043804384629062634260424031934082403240))).map Grid.toRows)
private def box11138_5_gram27_run0 : Option (Grid 12) := box11138_5_gram27_run0Rows.map Grid.ofRows
private theorem box11138_5_gram27_run0_eq : (box11138_5_gram26_left.bind (run row11138Orientation.signs 27 0x63b8b386b694b394b493b4826342934082403240b39898a786a74286a863b24382439043804384629062634260424031934082403240)) = box11138_5_gram27_run0 := by decide +kernel

private theorem box11138_5_gram27_run : box11138_5_gram26_left.bind (run row11138Orientation.signs 27 0x63b8b386b694b394b493b4826342934082403240b39898a786a74286a863b24382439043804384629062634260424031934082403240) = box11138_5_gram27_run0 :=
  box11138_5_gram27_run0_eq

def box11138_5_gram27 : Tree 12 := .close 27 0x63b8b386b694b394b493b4826342934082403240b39898a786a74286a863b24382439043804384629062634260424031934082403240
private theorem box11138_5_gram27_checked : box11138_5_gram27.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram26_left = true :=
  Tree.checkToFrom_close_eq box11138_5_gram27_run (by decide +kernel)

private def box11138_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram26_right.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_5_gram28_run0 : Option (Grid 12) := box11138_5_gram28_run0Rows.map Grid.ofRows
private theorem box11138_5_gram28_run0_eq : (box11138_5_gram26_right.bind (run row11138Orientation.signs 1 0x7043)) = box11138_5_gram28_run0 := by decide +kernel

private theorem box11138_5_gram28_run : box11138_5_gram26_right.bind (run row11138Orientation.signs 1 0x7043) = box11138_5_gram28_run0 :=
  box11138_5_gram28_run0_eq

def box11138_5_gram28 : Tree 12 := .close 1 0x7043
private theorem box11138_5_gram28_checked : box11138_5_gram28.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram26_right = true :=
  Tree.checkToFrom_close_eq box11138_5_gram28_run (by decide +kernel)

def box11138_5_gram26 : Tree 12 := .split 25 0xb39892864286826484629062824092866084846282408462824084b9b4a998a786a793a7a964a86384a763a7a67493749764 3 4 (80635618905387) box11138_5_gram27 box11138_5_gram28
private theorem box11138_5_gram26_checked : box11138_5_gram26.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram24_right = true :=
  Tree.checkToFrom_split_eq box11138_5_gram26_run box11138_5_gram26_left_eq box11138_5_gram26_right_eq box11138_5_gram27_checked box11138_5_gram28_checked

def box11138_5_gram24 : Tree 12 := .split 5 0x82737263634232404031 4 7 (-148372809245432) box11138_5_gram25 box11138_5_gram26
private theorem box11138_5_gram24_checked : box11138_5_gram24.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box11138_5_gram24_run box11138_5_gram24_left_eq box11138_5_gram24_right_eq box11138_5_gram25_checked box11138_5_gram26_checked

def box11138_5_gram2 : Tree 12 := .split 0 0x0 3 4 (60084930682820) box11138_5_gram3 box11138_5_gram24
private theorem box11138_5_gram2_checked : box11138_5_gram2.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box11138_5_gram2_run box11138_5_gram2_left_eq box11138_5_gram2_right_eq box11138_5_gram3_checked box11138_5_gram24_checked

private def box11138_5_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram1_right.bind (run row11138Orientation.signs 2 0x72a47264))).map Grid.toRows)
private def box11138_5_gram29_run0 : Option (Grid 12) := box11138_5_gram29_run0Rows.map Grid.ofRows
private theorem box11138_5_gram29_run0_eq : (box11138_5_gram1_right.bind (run row11138Orientation.signs 2 0x72a47264)) = box11138_5_gram29_run0 := by decide +kernel

private theorem box11138_5_gram29_run : box11138_5_gram1_right.bind (run row11138Orientation.signs 2 0x72a47264) = box11138_5_gram29_run0 :=
  box11138_5_gram29_run0_eq

private def box11138_5_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram29_run0 0 0 3 4 (60084930682820) false).map Grid.toRows)
private def box11138_5_gram29_left : Option (Grid 12) := box11138_5_gram29_leftRows.map Grid.ofRows
private theorem box11138_5_gram29_left_eq : splitChild? row11138Orientation.signs box11138_5_gram29_run0 0 0 3 4 (60084930682820) false = box11138_5_gram29_left := by decide +kernel

private def box11138_5_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram29_run0 0 0 3 4 (60084930682820) true).map Grid.toRows)
private def box11138_5_gram29_right : Option (Grid 12) := box11138_5_gram29_rightRows.map Grid.ofRows
private theorem box11138_5_gram29_right_eq : splitChild? row11138Orientation.signs box11138_5_gram29_run0 0 0 3 4 (60084930682820) true = box11138_5_gram29_right := by decide +kernel

private def box11138_5_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram29_left.bind (run row11138Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11138_5_gram30_run0 : Option (Grid 12) := box11138_5_gram30_run0Rows.map Grid.ofRows
private theorem box11138_5_gram30_run0_eq : (box11138_5_gram29_left.bind (run row11138Orientation.signs 2 0x32404031)) = box11138_5_gram30_run0 := by decide +kernel

private theorem box11138_5_gram30_run : box11138_5_gram29_left.bind (run row11138Orientation.signs 2 0x32404031) = box11138_5_gram30_run0 :=
  box11138_5_gram30_run0_eq

private def box11138_5_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram30_run0 0 0 4 7 (-84877869871879) false).map Grid.toRows)
private def box11138_5_gram30_left : Option (Grid 12) := box11138_5_gram30_leftRows.map Grid.ofRows
private theorem box11138_5_gram30_left_eq : splitChild? row11138Orientation.signs box11138_5_gram30_run0 0 0 4 7 (-84877869871879) false = box11138_5_gram30_left := by decide +kernel

private def box11138_5_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram30_run0 0 0 4 7 (-84877869871879) true).map Grid.toRows)
private def box11138_5_gram30_right : Option (Grid 12) := box11138_5_gram30_rightRows.map Grid.ofRows
private theorem box11138_5_gram30_right_eq : splitChild? row11138Orientation.signs box11138_5_gram30_run0 0 0 4 7 (-84877869871879) true = box11138_5_gram30_right := by decide +kernel

private def box11138_5_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram30_left.bind (run row11138Orientation.signs 1 0xa674))).map Grid.toRows)
private def box11138_5_gram31_run0 : Option (Grid 12) := box11138_5_gram31_run0Rows.map Grid.ofRows
private theorem box11138_5_gram31_run0_eq : (box11138_5_gram30_left.bind (run row11138Orientation.signs 1 0xa674)) = box11138_5_gram31_run0 := by decide +kernel

private theorem box11138_5_gram31_run : box11138_5_gram30_left.bind (run row11138Orientation.signs 1 0xa674) = box11138_5_gram31_run0 :=
  box11138_5_gram31_run0_eq

private def box11138_5_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram31_run0 0 0 3 4 (39534242460253) false).map Grid.toRows)
private def box11138_5_gram31_left : Option (Grid 12) := box11138_5_gram31_leftRows.map Grid.ofRows
private theorem box11138_5_gram31_left_eq : splitChild? row11138Orientation.signs box11138_5_gram31_run0 0 0 3 4 (39534242460253) false = box11138_5_gram31_left := by decide +kernel

private def box11138_5_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram31_run0 0 0 3 4 (39534242460253) true).map Grid.toRows)
private def box11138_5_gram31_right : Option (Grid 12) := box11138_5_gram31_rightRows.map Grid.ofRows
private theorem box11138_5_gram31_right_eq : splitChild? row11138Orientation.signs box11138_5_gram31_run0 0 0 3 4 (39534242460253) true = box11138_5_gram31_right := by decide +kernel

private def box11138_5_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram31_left.bind (run row11138Orientation.signs 5 0x32767243324063a44031))).map Grid.toRows)
private def box11138_5_gram32_run0 : Option (Grid 12) := box11138_5_gram32_run0Rows.map Grid.ofRows
private theorem box11138_5_gram32_run0_eq : (box11138_5_gram31_left.bind (run row11138Orientation.signs 5 0x32767243324063a44031)) = box11138_5_gram32_run0 := by decide +kernel

private theorem box11138_5_gram32_run : box11138_5_gram31_left.bind (run row11138Orientation.signs 5 0x32767243324063a44031) = box11138_5_gram32_run0 :=
  box11138_5_gram32_run0_eq

def box11138_5_gram32 : Tree 12 := .close 5 0x32767243324063a44031
private theorem box11138_5_gram32_checked : box11138_5_gram32.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram31_left = true :=
  Tree.checkToFrom_close_eq box11138_5_gram32_run (by decide +kernel)

private def box11138_5_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram31_right.bind (run row11138Orientation.signs 7 0x207372437043324070a4a0434031))).map Grid.toRows)
private def box11138_5_gram33_run0 : Option (Grid 12) := box11138_5_gram33_run0Rows.map Grid.ofRows
private theorem box11138_5_gram33_run0_eq : (box11138_5_gram31_right.bind (run row11138Orientation.signs 7 0x207372437043324070a4a0434031)) = box11138_5_gram33_run0 := by decide +kernel

private theorem box11138_5_gram33_run : box11138_5_gram31_right.bind (run row11138Orientation.signs 7 0x207372437043324070a4a0434031) = box11138_5_gram33_run0 :=
  box11138_5_gram33_run0_eq

def box11138_5_gram33 : Tree 12 := .close 7 0x207372437043324070a4a0434031
private theorem box11138_5_gram33_checked : box11138_5_gram33.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram31_right = true :=
  Tree.checkToFrom_close_eq box11138_5_gram33_run (by decide +kernel)

def box11138_5_gram31 : Tree 12 := .split 1 0xa674 3 4 (39534242460253) box11138_5_gram32 box11138_5_gram33
private theorem box11138_5_gram31_checked : box11138_5_gram31.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram30_left = true :=
  Tree.checkToFrom_split_eq box11138_5_gram31_run box11138_5_gram31_left_eq box11138_5_gram31_right_eq box11138_5_gram32_checked box11138_5_gram33_checked

private def box11138_5_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram30_right.bind (run row11138Orientation.signs 4 0x32a4a27432747243))).map Grid.toRows)
private def box11138_5_gram34_run0 : Option (Grid 12) := box11138_5_gram34_run0Rows.map Grid.ofRows
private theorem box11138_5_gram34_run0_eq : (box11138_5_gram30_right.bind (run row11138Orientation.signs 4 0x32a4a27432747243)) = box11138_5_gram34_run0 := by decide +kernel

private theorem box11138_5_gram34_run : box11138_5_gram30_right.bind (run row11138Orientation.signs 4 0x32a4a27432747243) = box11138_5_gram34_run0 :=
  box11138_5_gram34_run0_eq

def box11138_5_gram34 : Tree 12 := .close 4 0x32a4a27432747243
private theorem box11138_5_gram34_checked : box11138_5_gram34.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram30_right = true :=
  Tree.checkToFrom_close_eq box11138_5_gram34_run (by decide +kernel)

def box11138_5_gram30 : Tree 12 := .split 2 0x32404031 4 7 (-84877869871879) box11138_5_gram31 box11138_5_gram34
private theorem box11138_5_gram30_checked : box11138_5_gram30.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram29_left = true :=
  Tree.checkToFrom_split_eq box11138_5_gram30_run box11138_5_gram30_left_eq box11138_5_gram30_right_eq box11138_5_gram31_checked box11138_5_gram34_checked

private def box11138_5_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram29_right.bind (run row11138Orientation.signs 8 0x2130427672a363427042703232404031))).map Grid.toRows)
private def box11138_5_gram35_run0 : Option (Grid 12) := box11138_5_gram35_run0Rows.map Grid.ofRows
private theorem box11138_5_gram35_run0_eq : (box11138_5_gram29_right.bind (run row11138Orientation.signs 8 0x2130427672a363427042703232404031)) = box11138_5_gram35_run0 := by decide +kernel

private theorem box11138_5_gram35_run : box11138_5_gram29_right.bind (run row11138Orientation.signs 8 0x2130427672a363427042703232404031) = box11138_5_gram35_run0 :=
  box11138_5_gram35_run0_eq

private def box11138_5_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram35_run0 0 0 4 7 (-84877869871879) false).map Grid.toRows)
private def box11138_5_gram35_left : Option (Grid 12) := box11138_5_gram35_leftRows.map Grid.ofRows
private theorem box11138_5_gram35_left_eq : splitChild? row11138Orientation.signs box11138_5_gram35_run0 0 0 4 7 (-84877869871879) false = box11138_5_gram35_left := by decide +kernel

private def box11138_5_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram35_run0 0 0 4 7 (-84877869871879) true).map Grid.toRows)
private def box11138_5_gram35_right : Option (Grid 12) := box11138_5_gram35_rightRows.map Grid.ofRows
private theorem box11138_5_gram35_right_eq : splitChild? row11138Orientation.signs box11138_5_gram35_run0 0 0 4 7 (-84877869871879) true = box11138_5_gram35_right := by decide +kernel

private def box11138_5_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram35_left.bind (run row11138Orientation.signs 10 0x84628240846284a78273a863a674927497647264))).map Grid.toRows)
private def box11138_5_gram36_run0 : Option (Grid 12) := box11138_5_gram36_run0Rows.map Grid.ofRows
private theorem box11138_5_gram36_run0_eq : (box11138_5_gram35_left.bind (run row11138Orientation.signs 10 0x84628240846284a78273a863a674927497647264)) = box11138_5_gram36_run0 := by decide +kernel

private theorem box11138_5_gram36_run : box11138_5_gram35_left.bind (run row11138Orientation.signs 10 0x84628240846284a78273a863a674927497647264) = box11138_5_gram36_run0 :=
  box11138_5_gram36_run0_eq

private def box11138_5_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram36_run0 0 0 3 4 (80635618905387) false).map Grid.toRows)
private def box11138_5_gram36_left : Option (Grid 12) := box11138_5_gram36_leftRows.map Grid.ofRows
private theorem box11138_5_gram36_left_eq : splitChild? row11138Orientation.signs box11138_5_gram36_run0 0 0 3 4 (80635618905387) false = box11138_5_gram36_left := by decide +kernel

private def box11138_5_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram36_run0 0 0 3 4 (80635618905387) true).map Grid.toRows)
private def box11138_5_gram36_right : Option (Grid 12) := box11138_5_gram36_rightRows.map Grid.ofRows
private theorem box11138_5_gram36_right_eq : splitChild? row11138Orientation.signs box11138_5_gram36_run0 0 0 3 4 (80635618905387) true = box11138_5_gram36_right := by decide +kernel

private def box11138_5_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram36_left.bind (run row11138Orientation.signs 32 0x82a5a8648432824086a782b5b2438043854084b9b4a9b39898a793a7a9649764846354a250a2a8725042a6328432743293408240324084b998a786a7a097427663a4a964a264726472a38273a863a2439362906263427042a632843260323240427663a460a4927472a38273a263a243a0438462403182403240))).map Grid.toRows)
private def box11138_5_gram37_run0 : Option (Grid 12) := box11138_5_gram37_run0Rows.map Grid.ofRows
private theorem box11138_5_gram37_run0_eq : (box11138_5_gram36_left.bind (run row11138Orientation.signs 32 0x82a5a8648432824086a782b5b2438043854084b9b4a9b39898a793a7a9649764846354a250a2a8725042a6328432743293408240324084b998a786a7a097427663a4a964a264726472a38273a863a2439362906263427042a632843260323240427663a460a4927472a38273a263a243a0438462403182403240)) = box11138_5_gram37_run0 := by decide +kernel

private def box11138_5_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram37_run0.bind (run row11138Orientation.signs 29 0x82a5a8648432824086a782b5b2438043854084b9b4a9b39898a793a7a9649764846354a250a2a8725042a6328432743293408240324084b998a7))).map Grid.toRows)
private def box11138_5_gram37_run32 : Option (Grid 12) := box11138_5_gram37_run32Rows.map Grid.ofRows
private theorem box11138_5_gram37_run32_eq : (box11138_5_gram37_run0.bind (run row11138Orientation.signs 29 0x82a5a8648432824086a782b5b2438043854084b9b4a9b39898a793a7a9649764846354a250a2a8725042a6328432743293408240324084b998a7)) = box11138_5_gram37_run32 := by decide +kernel

private theorem box11138_5_gram37_run : box11138_5_gram36_left.bind (run row11138Orientation.signs 61 0x82a5a8648432824086a782b5b2438043854084b9b4a9b39898a793a7a9649764846354a250a2a8725042a6328432743293408240324084b998a786a7a097427663a4a964a264726472a38273a863a2439362906263427042a632843260323240427663a460a4927472a38273a263a243a0438462403182403240) = box11138_5_gram37_run32 :=
  run_from_eq row11138Orientation.signs 32 29 0x82a5a8648432824086a782b5b2438043854084b9b4a9b39898a793a7a9649764846354a250a2a8725042a6328432743293408240324084b998a786a7a097427663a4a964a264726472a38273a863a2439362906263427042a632843260323240427663a460a4927472a38273a263a243a0438462403182403240 box11138_5_gram37_run0_eq (box11138_5_gram37_run32_eq)

def box11138_5_gram37 : Tree 12 := .close 61 0x82a5a8648432824086a782b5b2438043854084b9b4a9b39898a793a7a9649764846354a250a2a8725042a6328432743293408240324084b998a786a7a097427663a4a964a264726472a38273a863a2439362906263427042a632843260323240427663a460a4927472a38273a263a243a0438462403182403240
private theorem box11138_5_gram37_checked : box11138_5_gram37.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram36_left = true :=
  Tree.checkToFrom_close_eq box11138_5_gram37_run (by decide +kernel)

private def box11138_5_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram36_right.bind (run row11138Orientation.signs 32 0x93a7a96492647264b25482738073a2638163a243214384629062634270426042a632423182403240213084b998a786a761a4a9649264726482738073846263427042a6324231a8408240324021307264a2438462634242318240324060a42130a143a132423172403240213032108273a2632143a04384629362634284314231403182403240))).map Grid.toRows)
private def box11138_5_gram38_run0 : Option (Grid 12) := box11138_5_gram38_run0Rows.map Grid.ofRows
private theorem box11138_5_gram38_run0_eq : (box11138_5_gram36_right.bind (run row11138Orientation.signs 32 0x93a7a96492647264b25482738073a2638163a243214384629062634270426042a632423182403240213084b998a786a761a4a9649264726482738073846263427042a6324231a8408240324021307264a2438462634242318240324060a42130a143a132423172403240213032108273a2632143a04384629362634284314231403182403240)) = box11138_5_gram38_run0 := by decide +kernel

private def box11138_5_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram38_run0.bind (run row11138Orientation.signs 32 0x93a7a96492647264b25482738073a2638163a243214384629062634270426042a632423182403240213084b998a786a761a4a9649264726482738073846263427042a6324231))).map Grid.toRows)
private def box11138_5_gram38_run32 : Option (Grid 12) := box11138_5_gram38_run32Rows.map Grid.ofRows
private theorem box11138_5_gram38_run32_eq : (box11138_5_gram38_run0.bind (run row11138Orientation.signs 32 0x93a7a96492647264b25482738073a2638163a243214384629062634270426042a632423182403240213084b998a786a761a4a9649264726482738073846263427042a6324231)) = box11138_5_gram38_run32 := by decide +kernel

private def box11138_5_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram38_run32.bind (run row11138Orientation.signs 3 0x93a7a9649264))).map Grid.toRows)
private def box11138_5_gram38_run64 : Option (Grid 12) := box11138_5_gram38_run64Rows.map Grid.ofRows
private theorem box11138_5_gram38_run64_eq : (box11138_5_gram38_run32.bind (run row11138Orientation.signs 3 0x93a7a9649264)) = box11138_5_gram38_run64 := by decide +kernel

private theorem box11138_5_gram38_run : box11138_5_gram36_right.bind (run row11138Orientation.signs 67 0x93a7a96492647264b25482738073a2638163a243214384629062634270426042a632423182403240213084b998a786a761a4a9649264726482738073846263427042a6324231a8408240324021307264a2438462634242318240324060a42130a143a132423172403240213032108273a2632143a04384629362634284314231403182403240) = box11138_5_gram38_run64 :=
  run_from_eq row11138Orientation.signs 32 35 0x93a7a96492647264b25482738073a2638163a243214384629062634270426042a632423182403240213084b998a786a761a4a9649264726482738073846263427042a6324231a8408240324021307264a2438462634242318240324060a42130a143a132423172403240213032108273a2632143a04384629362634284314231403182403240 box11138_5_gram38_run0_eq (run_from_eq row11138Orientation.signs 32 3 0x93a7a96492647264b25482738073a2638163a243214384629062634270426042a632423182403240213084b998a786a761a4a9649264726482738073846263427042a6324231 box11138_5_gram38_run32_eq (box11138_5_gram38_run64_eq))

private def box11138_5_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram38_run64 0 0 4 7 (-105065641323251) false).map Grid.toRows)
private def box11138_5_gram38_left : Option (Grid 12) := box11138_5_gram38_leftRows.map Grid.ofRows
private theorem box11138_5_gram38_left_eq : splitChild? row11138Orientation.signs box11138_5_gram38_run64 0 0 4 7 (-105065641323251) false = box11138_5_gram38_left := by decide +kernel

private def box11138_5_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_5_gram38_run64 0 0 4 7 (-105065641323251) true).map Grid.toRows)
private def box11138_5_gram38_right : Option (Grid 12) := box11138_5_gram38_rightRows.map Grid.ofRows
private theorem box11138_5_gram38_right_eq : splitChild? row11138Orientation.signs box11138_5_gram38_run64 0 0 4 7 (-105065641323251) true = box11138_5_gram38_right := by decide +kernel

private def box11138_5_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram38_left.bind (run row11138Orientation.signs 15 0x43b993b8b39898a793a7b394a964a863b4829340824084b998a7a6749764))).map Grid.toRows)
private def box11138_5_gram39_run0 : Option (Grid 12) := box11138_5_gram39_run0Rows.map Grid.ofRows
private theorem box11138_5_gram39_run0_eq : (box11138_5_gram38_left.bind (run row11138Orientation.signs 15 0x43b993b8b39898a793a7b394a964a863b4829340824084b998a7a6749764)) = box11138_5_gram39_run0 := by decide +kernel

private theorem box11138_5_gram39_run : box11138_5_gram38_left.bind (run row11138Orientation.signs 15 0x43b993b8b39898a793a7b394a964a863b4829340824084b998a7a6749764) = box11138_5_gram39_run0 :=
  box11138_5_gram39_run0_eq

def box11138_5_gram39 : Tree 12 := .close 15 0x43b993b8b39898a793a7b394a964a863b4829340824084b998a7a6749764
private theorem box11138_5_gram39_checked : box11138_5_gram39.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram38_left = true :=
  Tree.checkToFrom_close_eq box11138_5_gram39_run (by decide +kernel)

private def box11138_5_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram38_right.bind (run row11138Orientation.signs 32 0xb394b384b493b4828462936263429261934182403240213084b9b39898a793a721964276b39461949174a9649764b25482738073b482917284627042a63284714231a84093408240724032402130))).map Grid.toRows)
private def box11138_5_gram40_run0 : Option (Grid 12) := box11138_5_gram40_run0Rows.map Grid.ofRows
private theorem box11138_5_gram40_run0_eq : (box11138_5_gram38_right.bind (run row11138Orientation.signs 32 0xb394b384b493b4828462936263429261934182403240213084b9b39898a793a721964276b39461949174a9649764b25482738073b482917284627042a63284714231a84093408240724032402130)) = box11138_5_gram40_run0 := by decide +kernel

private def box11138_5_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram40_run0.bind (run row11138Orientation.signs 7 0xb394b384b493b482846293626342))).map Grid.toRows)
private def box11138_5_gram40_run32 : Option (Grid 12) := box11138_5_gram40_run32Rows.map Grid.ofRows
private theorem box11138_5_gram40_run32_eq : (box11138_5_gram40_run0.bind (run row11138Orientation.signs 7 0xb394b384b493b482846293626342)) = box11138_5_gram40_run32 := by decide +kernel

private theorem box11138_5_gram40_run : box11138_5_gram38_right.bind (run row11138Orientation.signs 39 0xb394b384b493b4828462936263429261934182403240213084b9b39898a793a721964276b39461949174a9649764b25482738073b482917284627042a63284714231a84093408240724032402130) = box11138_5_gram40_run32 :=
  run_from_eq row11138Orientation.signs 32 7 0xb394b384b493b4828462936263429261934182403240213084b9b39898a793a721964276b39461949174a9649764b25482738073b482917284627042a63284714231a84093408240724032402130 box11138_5_gram40_run0_eq (box11138_5_gram40_run32_eq)

def box11138_5_gram40 : Tree 12 := .close 39 0xb394b384b493b4828462936263429261934182403240213084b9b39898a793a721964276b39461949174a9649764b25482738073b482917284627042a63284714231a84093408240724032402130
private theorem box11138_5_gram40_checked : box11138_5_gram40.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram38_right = true :=
  Tree.checkToFrom_close_eq box11138_5_gram40_run (by decide +kernel)

def box11138_5_gram38 : Tree 12 := .split 67 0x93a7a96492647264b25482738073a2638163a243214384629062634270426042a632423182403240213084b998a786a761a4a9649264726482738073846263427042a6324231a8408240324021307264a2438462634242318240324060a42130a143a132423172403240213032108273a2632143a04384629362634284314231403182403240 4 7 (-105065641323251) box11138_5_gram39 box11138_5_gram40
private theorem box11138_5_gram38_checked : box11138_5_gram38.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram36_right = true :=
  Tree.checkToFrom_split_eq box11138_5_gram38_run box11138_5_gram38_left_eq box11138_5_gram38_right_eq box11138_5_gram39_checked box11138_5_gram40_checked

def box11138_5_gram36 : Tree 12 := .split 10 0x84628240846284a78273a863a674927497647264 3 4 (80635618905387) box11138_5_gram37 box11138_5_gram38
private theorem box11138_5_gram36_checked : box11138_5_gram36.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram35_left = true :=
  Tree.checkToFrom_split_eq box11138_5_gram36_run box11138_5_gram36_left_eq box11138_5_gram36_right_eq box11138_5_gram37_checked box11138_5_gram38_checked

private def box11138_5_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram35_right.bind (run row11138Orientation.signs 3 0x746272417240))).map Grid.toRows)
private def box11138_5_gram41_run0 : Option (Grid 12) := box11138_5_gram41_run0Rows.map Grid.ofRows
private theorem box11138_5_gram41_run0_eq : (box11138_5_gram35_right.bind (run row11138Orientation.signs 3 0x746272417240)) = box11138_5_gram41_run0 := by decide +kernel

private theorem box11138_5_gram41_run : box11138_5_gram35_right.bind (run row11138Orientation.signs 3 0x746272417240) = box11138_5_gram41_run0 :=
  box11138_5_gram41_run0_eq

def box11138_5_gram41 : Tree 12 := .close 3 0x746272417240
private theorem box11138_5_gram41_checked : box11138_5_gram41.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram35_right = true :=
  Tree.checkToFrom_close_eq box11138_5_gram41_run (by decide +kernel)

def box11138_5_gram35 : Tree 12 := .split 8 0x2130427672a363427042703232404031 4 7 (-84877869871879) box11138_5_gram36 box11138_5_gram41
private theorem box11138_5_gram35_checked : box11138_5_gram35.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram29_right = true :=
  Tree.checkToFrom_split_eq box11138_5_gram35_run box11138_5_gram35_left_eq box11138_5_gram35_right_eq box11138_5_gram36_checked box11138_5_gram41_checked

def box11138_5_gram29 : Tree 12 := .split 2 0x72a47264 3 4 (60084930682820) box11138_5_gram30 box11138_5_gram35
private theorem box11138_5_gram29_checked : box11138_5_gram29.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box11138_5_gram29_run box11138_5_gram29_left_eq box11138_5_gram29_right_eq box11138_5_gram30_checked box11138_5_gram35_checked

def box11138_5_gram1 : Tree 12 := .split 1 0x3210 4 7 (-125253412774623) box11138_5_gram2 box11138_5_gram29
private theorem box11138_5_gram1_checked : box11138_5_gram1.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11138_5_gram1_run box11138_5_gram1_left_eq box11138_5_gram1_right_eq box11138_5_gram2_checked box11138_5_gram29_checked

private def box11138_5_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_5_gram0_right.bind (run row11138Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11138_5_gram42_run0 : Option (Grid 12) := box11138_5_gram42_run0Rows.map Grid.ofRows
private theorem box11138_5_gram42_run0_eq : (box11138_5_gram0_right.bind (run row11138Orientation.signs 1 0x3041)) = box11138_5_gram42_run0 := by decide +kernel

private theorem box11138_5_gram42_run : box11138_5_gram0_right.bind (run row11138Orientation.signs 1 0x3041) = box11138_5_gram42_run0 :=
  box11138_5_gram42_run0_eq

def box11138_5_gram42 : Tree 12 := .close 1 0x3041
private theorem box11138_5_gram42_checked : box11138_5_gram42.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_gram0_right = true :=
  Tree.checkToFrom_close_eq box11138_5_gram42_run (by decide +kernel)

def box11138_5_gram0 : Tree 12 := .split 1 0xa042 3 4 (101186307127954) box11138_5_gram1 box11138_5_gram42
private theorem box11138_5_gram0_checked : box11138_5_gram0.checkToFrom row11138Orientation.signs (fun _ => false) box11138_5_start = true :=
  Tree.checkToFrom_split_eq box11138_5_gram0_run box11138_5_gram0_left_eq box11138_5_gram0_right_eq box11138_5_gram1_checked box11138_5_gram42_checked

def box11138_5 : CoherenceTree 12 := .box box11138_5_gram0

theorem box11138_5_checked : box11138_5.withAngles row11138Pattern row11138Orientation.signs row11138Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11138Pattern) (s := row11138Orientation.signs) (cuts := row11138Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box11138_5_gram0)
    box11138_5_start_eq box11138_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
