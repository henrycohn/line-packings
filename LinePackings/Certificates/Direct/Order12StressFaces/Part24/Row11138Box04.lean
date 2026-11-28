module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part24.Row11138Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11138 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11138_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11138Pattern row11138Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box11138_4_start : Option (Grid 12) := box11138_4_startRows.map Grid.ofRows
private theorem box11138_4_start_eq : (some (angleStart row11138Pattern row11138Cuts (205265626766245, 205635062673177))) = box11138_4_start := by decide +kernel

private theorem box11138_4_gram0_run : box11138_4_start.bind (run row11138Orientation.signs 0 0x0) = box11138_4_start :=
  run_from_zero row11138Orientation.signs 0 box11138_4_start

private def box11138_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_start 0 0 3 4 (100681131799397) false).map Grid.toRows)
private def box11138_4_gram0_left : Option (Grid 12) := box11138_4_gram0_leftRows.map Grid.ofRows
private theorem box11138_4_gram0_left_eq : splitChild? row11138Orientation.signs box11138_4_start 0 0 3 4 (100681131799397) false = box11138_4_gram0_left := by decide +kernel

private def box11138_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_start 0 0 3 4 (100681131799397) true).map Grid.toRows)
private def box11138_4_gram0_right : Option (Grid 12) := box11138_4_gram0_rightRows.map Grid.ofRows
private theorem box11138_4_gram0_right_eq : splitChild? row11138Orientation.signs box11138_4_start 0 0 3 4 (100681131799397) true = box11138_4_gram0_right := by decide +kernel

private def box11138_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram0_left.bind (run row11138Orientation.signs 1 0x3210))).map Grid.toRows)
private def box11138_4_gram1_run0 : Option (Grid 12) := box11138_4_gram1_run0Rows.map Grid.ofRows
private theorem box11138_4_gram1_run0_eq : (box11138_4_gram0_left.bind (run row11138Orientation.signs 1 0x3210)) = box11138_4_gram1_run0 := by decide +kernel

private theorem box11138_4_gram1_run : box11138_4_gram0_left.bind (run row11138Orientation.signs 1 0x3210) = box11138_4_gram1_run0 :=
  box11138_4_gram1_run0_eq

private def box11138_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram1_run0 0 0 4 7 (-124692501956673) false).map Grid.toRows)
private def box11138_4_gram1_left : Option (Grid 12) := box11138_4_gram1_leftRows.map Grid.ofRows
private theorem box11138_4_gram1_left_eq : splitChild? row11138Orientation.signs box11138_4_gram1_run0 0 0 4 7 (-124692501956673) false = box11138_4_gram1_left := by decide +kernel

private def box11138_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram1_run0 0 0 4 7 (-124692501956673) true).map Grid.toRows)
private def box11138_4_gram1_right : Option (Grid 12) := box11138_4_gram1_rightRows.map Grid.ofRows
private theorem box11138_4_gram1_right_eq : splitChild? row11138Orientation.signs box11138_4_gram1_run0 0 0 4 7 (-124692501956673) true = box11138_4_gram1_right := by decide +kernel

private theorem box11138_4_gram2_run : box11138_4_gram1_left.bind (run row11138Orientation.signs 0 0x0) = box11138_4_gram1_left :=
  run_from_zero row11138Orientation.signs 0 box11138_4_gram1_left

private def box11138_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram1_left 0 0 3 4 (59293035863653) false).map Grid.toRows)
private def box11138_4_gram2_left : Option (Grid 12) := box11138_4_gram2_leftRows.map Grid.ofRows
private theorem box11138_4_gram2_left_eq : splitChild? row11138Orientation.signs box11138_4_gram1_left 0 0 3 4 (59293035863653) false = box11138_4_gram2_left := by decide +kernel

private def box11138_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram1_left 0 0 3 4 (59293035863653) true).map Grid.toRows)
private def box11138_4_gram2_right : Option (Grid 12) := box11138_4_gram2_rightRows.map Grid.ofRows
private theorem box11138_4_gram2_right_eq : splitChild? row11138Orientation.signs box11138_4_gram1_left 0 0 3 4 (59293035863653) true = box11138_4_gram2_right := by decide +kernel

private def box11138_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram2_left.bind (run row11138Orientation.signs 1 0xa042))).map Grid.toRows)
private def box11138_4_gram3_run0 : Option (Grid 12) := box11138_4_gram3_run0Rows.map Grid.ofRows
private theorem box11138_4_gram3_run0_eq : (box11138_4_gram2_left.bind (run row11138Orientation.signs 1 0xa042)) = box11138_4_gram3_run0 := by decide +kernel

private theorem box11138_4_gram3_run : box11138_4_gram2_left.bind (run row11138Orientation.signs 1 0xa042) = box11138_4_gram3_run0 :=
  box11138_4_gram3_run0_eq

private def box11138_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram3_run0 0 0 4 7 (-165163782314925) false).map Grid.toRows)
private def box11138_4_gram3_left : Option (Grid 12) := box11138_4_gram3_leftRows.map Grid.ofRows
private theorem box11138_4_gram3_left_eq : splitChild? row11138Orientation.signs box11138_4_gram3_run0 0 0 4 7 (-165163782314925) false = box11138_4_gram3_left := by decide +kernel

private def box11138_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram3_run0 0 0 4 7 (-165163782314925) true).map Grid.toRows)
private def box11138_4_gram3_right : Option (Grid 12) := box11138_4_gram3_rightRows.map Grid.ofRows
private theorem box11138_4_gram3_right_eq : splitChild? row11138Orientation.signs box11138_4_gram3_run0 0 0 4 7 (-165163782314925) true = box11138_4_gram3_right := by decide +kernel

private theorem box11138_4_gram4_run : box11138_4_gram3_left.bind (run row11138Orientation.signs 0 0x0) = box11138_4_gram3_left :=
  run_from_zero row11138Orientation.signs 0 box11138_4_gram3_left

private def box11138_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram3_left 0 0 3 4 (38598987895781) false).map Grid.toRows)
private def box11138_4_gram4_left : Option (Grid 12) := box11138_4_gram4_leftRows.map Grid.ofRows
private theorem box11138_4_gram4_left_eq : splitChild? row11138Orientation.signs box11138_4_gram3_left 0 0 3 4 (38598987895781) false = box11138_4_gram4_left := by decide +kernel

private def box11138_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram3_left 0 0 3 4 (38598987895781) true).map Grid.toRows)
private def box11138_4_gram4_right : Option (Grid 12) := box11138_4_gram4_rightRows.map Grid.ofRows
private theorem box11138_4_gram4_right_eq : splitChild? row11138Orientation.signs box11138_4_gram3_left 0 0 3 4 (38598987895781) true = box11138_4_gram4_right := by decide +kernel

private def box11138_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram4_left.bind (run row11138Orientation.signs 4 0x8143324084734031))).map Grid.toRows)
private def box11138_4_gram5_run0 : Option (Grid 12) := box11138_4_gram5_run0Rows.map Grid.ofRows
private theorem box11138_4_gram5_run0_eq : (box11138_4_gram4_left.bind (run row11138Orientation.signs 4 0x8143324084734031)) = box11138_4_gram5_run0 := by decide +kernel

private theorem box11138_4_gram5_run : box11138_4_gram4_left.bind (run row11138Orientation.signs 4 0x8143324084734031) = box11138_4_gram5_run0 :=
  box11138_4_gram5_run0_eq

private def box11138_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram5_run0 0 0 4 7 (-185399422494051) false).map Grid.toRows)
private def box11138_4_gram5_left : Option (Grid 12) := box11138_4_gram5_leftRows.map Grid.ofRows
private theorem box11138_4_gram5_left_eq : splitChild? row11138Orientation.signs box11138_4_gram5_run0 0 0 4 7 (-185399422494051) false = box11138_4_gram5_left := by decide +kernel

private def box11138_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram5_run0 0 0 4 7 (-185399422494051) true).map Grid.toRows)
private def box11138_4_gram5_right : Option (Grid 12) := box11138_4_gram5_rightRows.map Grid.ofRows
private theorem box11138_4_gram5_right_eq : splitChild? row11138Orientation.signs box11138_4_gram5_run0 0 0 4 7 (-185399422494051) true = box11138_4_gram5_right := by decide +kernel

private def box11138_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram5_left.bind (run row11138Orientation.signs 1 0x7041))).map Grid.toRows)
private def box11138_4_gram6_run0 : Option (Grid 12) := box11138_4_gram6_run0Rows.map Grid.ofRows
private theorem box11138_4_gram6_run0_eq : (box11138_4_gram5_left.bind (run row11138Orientation.signs 1 0x7041)) = box11138_4_gram6_run0 := by decide +kernel

private theorem box11138_4_gram6_run : box11138_4_gram5_left.bind (run row11138Orientation.signs 1 0x7041) = box11138_4_gram6_run0 :=
  box11138_4_gram6_run0_eq

def box11138_4_gram6 : Tree 12 := .close 1 0x7041
private theorem box11138_4_gram6_checked : box11138_4_gram6.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box11138_4_gram6_run (by decide +kernel)

private def box11138_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram5_right.bind (run row11138Orientation.signs 19 0xb493b39898a7a84384b998a7a9649364a843a86184a763a7a697a876a6749374a17491749764))).map Grid.toRows)
private def box11138_4_gram7_run0 : Option (Grid 12) := box11138_4_gram7_run0Rows.map Grid.ofRows
private theorem box11138_4_gram7_run0_eq : (box11138_4_gram5_right.bind (run row11138Orientation.signs 19 0xb493b39898a7a84384b998a7a9649364a843a86184a763a7a697a876a6749374a17491749764)) = box11138_4_gram7_run0 := by decide +kernel

private theorem box11138_4_gram7_run : box11138_4_gram5_right.bind (run row11138Orientation.signs 19 0xb493b39898a7a84384b998a7a9649364a843a86184a763a7a697a876a6749374a17491749764) = box11138_4_gram7_run0 :=
  box11138_4_gram7_run0_eq

private def box11138_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram7_run0 0 0 3 4 (28251963911845) false).map Grid.toRows)
private def box11138_4_gram7_left : Option (Grid 12) := box11138_4_gram7_leftRows.map Grid.ofRows
private theorem box11138_4_gram7_left_eq : splitChild? row11138Orientation.signs box11138_4_gram7_run0 0 0 3 4 (28251963911845) false = box11138_4_gram7_left := by decide +kernel

private def box11138_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram7_run0 0 0 3 4 (28251963911845) true).map Grid.toRows)
private def box11138_4_gram7_right : Option (Grid 12) := box11138_4_gram7_rightRows.map Grid.ofRows
private theorem box11138_4_gram7_right_eq : splitChild? row11138Orientation.signs box11138_4_gram7_run0 0 0 3 4 (28251963911845) true = box11138_4_gram7_right := by decide +kernel

private def box11138_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram7_left.bind (run row11138Orientation.signs 20 0xb493b483b342b432b2a5b3849364ba93b493b243a243b3423240b39863849364b4938473b2434031))).map Grid.toRows)
private def box11138_4_gram8_run0 : Option (Grid 12) := box11138_4_gram8_run0Rows.map Grid.ofRows
private theorem box11138_4_gram8_run0_eq : (box11138_4_gram7_left.bind (run row11138Orientation.signs 20 0xb493b483b342b432b2a5b3849364ba93b493b243a243b3423240b39863849364b4938473b2434031)) = box11138_4_gram8_run0 := by decide +kernel

private theorem box11138_4_gram8_run : box11138_4_gram7_left.bind (run row11138Orientation.signs 20 0xb493b483b342b432b2a5b3849364ba93b493b243a243b3423240b39863849364b4938473b2434031) = box11138_4_gram8_run0 :=
  box11138_4_gram8_run0_eq

def box11138_4_gram8 : Tree 12 := .close 20 0xb493b483b342b432b2a5b3849364ba93b493b243a243b3423240b39863849364b4938473b2434031
private theorem box11138_4_gram8_checked : box11138_4_gram8.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box11138_4_gram8_run (by decide +kernel)

private def box11138_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram7_right.bind (run row11138Orientation.signs 10 0x43b23240b2a5b384ba93b493a243934140313240))).map Grid.toRows)
private def box11138_4_gram9_run0 : Option (Grid 12) := box11138_4_gram9_run0Rows.map Grid.ofRows
private theorem box11138_4_gram9_run0_eq : (box11138_4_gram7_right.bind (run row11138Orientation.signs 10 0x43b23240b2a5b384ba93b493a243934140313240)) = box11138_4_gram9_run0 := by decide +kernel

private theorem box11138_4_gram9_run : box11138_4_gram7_right.bind (run row11138Orientation.signs 10 0x43b23240b2a5b384ba93b493a243934140313240) = box11138_4_gram9_run0 :=
  box11138_4_gram9_run0_eq

def box11138_4_gram9 : Tree 12 := .close 10 0x43b23240b2a5b384ba93b493a243934140313240
private theorem box11138_4_gram9_checked : box11138_4_gram9.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box11138_4_gram9_run (by decide +kernel)

def box11138_4_gram7 : Tree 12 := .split 19 0xb493b39898a7a84384b998a7a9649364a843a86184a763a7a697a876a6749374a17491749764 3 4 (28251963911845) box11138_4_gram8 box11138_4_gram9
private theorem box11138_4_gram7_checked : box11138_4_gram7.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram5_right = true :=
  Tree.checkToFrom_split_eq box11138_4_gram7_run box11138_4_gram7_left_eq box11138_4_gram7_right_eq box11138_4_gram8_checked box11138_4_gram9_checked

def box11138_4_gram5 : Tree 12 := .split 4 0x8143324084734031 4 7 (-185399422494051) box11138_4_gram6 box11138_4_gram7
private theorem box11138_4_gram5_checked : box11138_4_gram5.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram4_left = true :=
  Tree.checkToFrom_split_eq box11138_4_gram5_run box11138_4_gram5_left_eq box11138_4_gram5_right_eq box11138_4_gram6_checked box11138_4_gram7_checked

private def box11138_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram4_right.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_4_gram10_run0 : Option (Grid 12) := box11138_4_gram10_run0Rows.map Grid.ofRows
private theorem box11138_4_gram10_run0_eq : (box11138_4_gram4_right.bind (run row11138Orientation.signs 1 0x7043)) = box11138_4_gram10_run0 := by decide +kernel

private theorem box11138_4_gram10_run : box11138_4_gram4_right.bind (run row11138Orientation.signs 1 0x7043) = box11138_4_gram10_run0 :=
  box11138_4_gram10_run0_eq

def box11138_4_gram10 : Tree 12 := .close 1 0x7043
private theorem box11138_4_gram10_checked : box11138_4_gram10.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box11138_4_gram10_run (by decide +kernel)

def box11138_4_gram4 : Tree 12 := .split 0 0x0 3 4 (38598987895781) box11138_4_gram5 box11138_4_gram10
private theorem box11138_4_gram4_checked : box11138_4_gram4.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box11138_4_gram4_run box11138_4_gram4_left_eq box11138_4_gram4_right_eq box11138_4_gram5_checked box11138_4_gram10_checked

private theorem box11138_4_gram11_run : box11138_4_gram3_right.bind (run row11138Orientation.signs 0 0x0) = box11138_4_gram3_right :=
  run_from_zero row11138Orientation.signs 0 box11138_4_gram3_right

private def box11138_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram3_right 0 0 3 4 (38598987895781) false).map Grid.toRows)
private def box11138_4_gram11_left : Option (Grid 12) := box11138_4_gram11_leftRows.map Grid.ofRows
private theorem box11138_4_gram11_left_eq : splitChild? row11138Orientation.signs box11138_4_gram3_right 0 0 3 4 (38598987895781) false = box11138_4_gram11_left := by decide +kernel

private def box11138_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram3_right 0 0 3 4 (38598987895781) true).map Grid.toRows)
private def box11138_4_gram11_right : Option (Grid 12) := box11138_4_gram11_rightRows.map Grid.ofRows
private theorem box11138_4_gram11_right_eq : splitChild? row11138Orientation.signs box11138_4_gram3_right 0 0 3 4 (38598987895781) true = box11138_4_gram11_right := by decide +kernel

private def box11138_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram11_left.bind (run row11138Orientation.signs 3 0x827332404031))).map Grid.toRows)
private def box11138_4_gram12_run0 : Option (Grid 12) := box11138_4_gram12_run0Rows.map Grid.ofRows
private theorem box11138_4_gram12_run0_eq : (box11138_4_gram11_left.bind (run row11138Orientation.signs 3 0x827332404031)) = box11138_4_gram12_run0 := by decide +kernel

private theorem box11138_4_gram12_run : box11138_4_gram11_left.bind (run row11138Orientation.signs 3 0x827332404031) = box11138_4_gram12_run0 :=
  box11138_4_gram12_run0_eq

private def box11138_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram12_run0 0 0 4 7 (-144928142135799) false).map Grid.toRows)
private def box11138_4_gram12_left : Option (Grid 12) := box11138_4_gram12_leftRows.map Grid.ofRows
private theorem box11138_4_gram12_left_eq : splitChild? row11138Orientation.signs box11138_4_gram12_run0 0 0 4 7 (-144928142135799) false = box11138_4_gram12_left := by decide +kernel

private def box11138_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram12_run0 0 0 4 7 (-144928142135799) true).map Grid.toRows)
private def box11138_4_gram12_right : Option (Grid 12) := box11138_4_gram12_rightRows.map Grid.ofRows
private theorem box11138_4_gram12_right_eq : splitChild? row11138Orientation.signs box11138_4_gram12_run0 0 0 4 7 (-144928142135799) true = box11138_4_gram12_right := by decide +kernel

private def box11138_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram12_left.bind (run row11138Orientation.signs 7 0x84a7a964a86363a4a67497648473))).map Grid.toRows)
private def box11138_4_gram13_run0 : Option (Grid 12) := box11138_4_gram13_run0Rows.map Grid.ofRows
private theorem box11138_4_gram13_run0_eq : (box11138_4_gram12_left.bind (run row11138Orientation.signs 7 0x84a7a964a86363a4a67497648473)) = box11138_4_gram13_run0 := by decide +kernel

private theorem box11138_4_gram13_run : box11138_4_gram12_left.bind (run row11138Orientation.signs 7 0x84a7a964a86363a4a67497648473) = box11138_4_gram13_run0 :=
  box11138_4_gram13_run0_eq

private def box11138_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram13_run0 0 0 3 4 (28251963911845) false).map Grid.toRows)
private def box11138_4_gram13_left : Option (Grid 12) := box11138_4_gram13_leftRows.map Grid.ofRows
private theorem box11138_4_gram13_left_eq : splitChild? row11138Orientation.signs box11138_4_gram13_run0 0 0 3 4 (28251963911845) false = box11138_4_gram13_left := by decide +kernel

private def box11138_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram13_run0 0 0 3 4 (28251963911845) true).map Grid.toRows)
private def box11138_4_gram13_right : Option (Grid 12) := box11138_4_gram13_rightRows.map Grid.ofRows
private theorem box11138_4_gram13_right_eq : splitChild? row11138Orientation.signs box11138_4_gram13_run0 0 0 3 4 (28251963911845) true = box11138_4_gram13_right := by decide +kernel

private def box11138_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram13_left.bind (run row11138Orientation.signs 9 0x93646374a84363848473324084a7a8434031))).map Grid.toRows)
private def box11138_4_gram14_run0 : Option (Grid 12) := box11138_4_gram14_run0Rows.map Grid.ofRows
private theorem box11138_4_gram14_run0_eq : (box11138_4_gram13_left.bind (run row11138Orientation.signs 9 0x93646374a84363848473324084a7a8434031)) = box11138_4_gram14_run0 := by decide +kernel

private theorem box11138_4_gram14_run : box11138_4_gram13_left.bind (run row11138Orientation.signs 9 0x93646374a84363848473324084a7a8434031) = box11138_4_gram14_run0 :=
  box11138_4_gram14_run0_eq

private def box11138_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram14_run0 0 0 4 7 (-155045962225362) false).map Grid.toRows)
private def box11138_4_gram14_left : Option (Grid 12) := box11138_4_gram14_leftRows.map Grid.ofRows
private theorem box11138_4_gram14_left_eq : splitChild? row11138Orientation.signs box11138_4_gram14_run0 0 0 4 7 (-155045962225362) false = box11138_4_gram14_left := by decide +kernel

private def box11138_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram14_run0 0 0 4 7 (-155045962225362) true).map Grid.toRows)
private def box11138_4_gram14_right : Option (Grid 12) := box11138_4_gram14_rightRows.map Grid.ofRows
private theorem box11138_4_gram14_right_eq : splitChild? row11138Orientation.signs box11138_4_gram14_run0 0 0 4 7 (-155045962225362) true = box11138_4_gram14_right := by decide +kernel

private def box11138_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram14_left.bind (run row11138Orientation.signs 11 0x82b4b2848264b493824384b9b39898a7937497648473))).map Grid.toRows)
private def box11138_4_gram15_run0 : Option (Grid 12) := box11138_4_gram15_run0Rows.map Grid.ofRows
private theorem box11138_4_gram15_run0_eq : (box11138_4_gram14_left.bind (run row11138Orientation.signs 11 0x82b4b2848264b493824384b9b39898a7937497648473)) = box11138_4_gram15_run0 := by decide +kernel

private theorem box11138_4_gram15_run : box11138_4_gram14_left.bind (run row11138Orientation.signs 11 0x82b4b2848264b493824384b9b39898a7937497648473) = box11138_4_gram15_run0 :=
  box11138_4_gram15_run0_eq

def box11138_4_gram15 : Tree 12 := .close 11 0x82b4b2848264b493824384b9b39898a7937497648473
private theorem box11138_4_gram15_checked : box11138_4_gram15.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box11138_4_gram15_run (by decide +kernel)

private def box11138_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram14_right.bind (run row11138Orientation.signs 11 0xb493b483b342b498b39898a7a9749374a86497648473))).map Grid.toRows)
private def box11138_4_gram16_run0 : Option (Grid 12) := box11138_4_gram16_run0Rows.map Grid.ofRows
private theorem box11138_4_gram16_run0_eq : (box11138_4_gram14_right.bind (run row11138Orientation.signs 11 0xb493b483b342b498b39898a7a9749374a86497648473)) = box11138_4_gram16_run0 := by decide +kernel

private theorem box11138_4_gram16_run : box11138_4_gram14_right.bind (run row11138Orientation.signs 11 0xb493b483b342b498b39898a7a9749374a86497648473) = box11138_4_gram16_run0 :=
  box11138_4_gram16_run0_eq

def box11138_4_gram16 : Tree 12 := .close 11 0xb493b483b342b498b39898a7a9749374a86497648473
private theorem box11138_4_gram16_checked : box11138_4_gram16.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box11138_4_gram16_run (by decide +kernel)

def box11138_4_gram14 : Tree 12 := .split 9 0x93646374a84363848473324084a7a8434031 4 7 (-155045962225362) box11138_4_gram15 box11138_4_gram16
private theorem box11138_4_gram14_checked : box11138_4_gram14.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram13_left = true :=
  Tree.checkToFrom_split_eq box11138_4_gram14_run box11138_4_gram14_left_eq box11138_4_gram14_right_eq box11138_4_gram15_checked box11138_4_gram16_checked

private def box11138_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram13_right.bind (run row11138Orientation.signs 16 0x82b99286b2a5ba93b243824384b9b39898a79364a863a2436342324093744031))).map Grid.toRows)
private def box11138_4_gram17_run0 : Option (Grid 12) := box11138_4_gram17_run0Rows.map Grid.ofRows
private theorem box11138_4_gram17_run0_eq : (box11138_4_gram13_right.bind (run row11138Orientation.signs 16 0x82b99286b2a5ba93b243824384b9b39898a79364a863a2436342324093744031)) = box11138_4_gram17_run0 := by decide +kernel

private theorem box11138_4_gram17_run : box11138_4_gram13_right.bind (run row11138Orientation.signs 16 0x82b99286b2a5ba93b243824384b9b39898a79364a863a2436342324093744031) = box11138_4_gram17_run0 :=
  box11138_4_gram17_run0_eq

def box11138_4_gram17 : Tree 12 := .close 16 0x82b99286b2a5ba93b243824384b9b39898a79364a863a2436342324093744031
private theorem box11138_4_gram17_checked : box11138_4_gram17.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box11138_4_gram17_run (by decide +kernel)

def box11138_4_gram13 : Tree 12 := .split 7 0x84a7a964a86363a4a67497648473 3 4 (28251963911845) box11138_4_gram14 box11138_4_gram17
private theorem box11138_4_gram13_checked : box11138_4_gram13.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box11138_4_gram13_run box11138_4_gram13_left_eq box11138_4_gram13_right_eq box11138_4_gram14_checked box11138_4_gram17_checked

private def box11138_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram12_right.bind (run row11138Orientation.signs 7 0xb4a9a2966374a96463a4a6749764))).map Grid.toRows)
private def box11138_4_gram18_run0 : Option (Grid 12) := box11138_4_gram18_run0Rows.map Grid.ofRows
private theorem box11138_4_gram18_run0_eq : (box11138_4_gram12_right.bind (run row11138Orientation.signs 7 0xb4a9a2966374a96463a4a6749764)) = box11138_4_gram18_run0 := by decide +kernel

private theorem box11138_4_gram18_run : box11138_4_gram12_right.bind (run row11138Orientation.signs 7 0xb4a9a2966374a96463a4a6749764) = box11138_4_gram18_run0 :=
  box11138_4_gram18_run0_eq

private def box11138_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram18_run0 0 0 3 4 (28251963911845) false).map Grid.toRows)
private def box11138_4_gram18_left : Option (Grid 12) := box11138_4_gram18_leftRows.map Grid.ofRows
private theorem box11138_4_gram18_left_eq : splitChild? row11138Orientation.signs box11138_4_gram18_run0 0 0 3 4 (28251963911845) false = box11138_4_gram18_left := by decide +kernel

private def box11138_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram18_run0 0 0 3 4 (28251963911845) true).map Grid.toRows)
private def box11138_4_gram18_right : Option (Grid 12) := box11138_4_gram18_rightRows.map Grid.ofRows
private theorem box11138_4_gram18_right_eq : splitChild? row11138Orientation.signs box11138_4_gram18_run0 0 0 3 4 (28251963911845) true = box11138_4_gram18_right := by decide +kernel

private def box11138_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram18_left.bind (run row11138Orientation.signs 26 0x54b354a3b49353a29372534242305320b384327454a372a384738463a24354a25362324053a7a397937463749364a24350424031))).map Grid.toRows)
private def box11138_4_gram19_run0 : Option (Grid 12) := box11138_4_gram19_run0Rows.map Grid.ofRows
private theorem box11138_4_gram19_run0_eq : (box11138_4_gram18_left.bind (run row11138Orientation.signs 26 0x54b354a3b49353a29372534242305320b384327454a372a384738463a24354a25362324053a7a397937463749364a24350424031)) = box11138_4_gram19_run0 := by decide +kernel

private theorem box11138_4_gram19_run : box11138_4_gram18_left.bind (run row11138Orientation.signs 26 0x54b354a3b49353a29372534242305320b384327454a372a384738463a24354a25362324053a7a397937463749364a24350424031) = box11138_4_gram19_run0 :=
  box11138_4_gram19_run0_eq

def box11138_4_gram19 : Tree 12 := .close 26 0x54b354a3b49353a29372534242305320b384327454a372a384738463a24354a25362324053a7a397937463749364a24350424031
private theorem box11138_4_gram19_checked : box11138_4_gram19.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box11138_4_gram19_run (by decide +kernel)

private def box11138_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram18_right.bind (run row11138Orientation.signs 5 0x72637243634232404031))).map Grid.toRows)
private def box11138_4_gram20_run0 : Option (Grid 12) := box11138_4_gram20_run0Rows.map Grid.ofRows
private theorem box11138_4_gram20_run0_eq : (box11138_4_gram18_right.bind (run row11138Orientation.signs 5 0x72637243634232404031)) = box11138_4_gram20_run0 := by decide +kernel

private theorem box11138_4_gram20_run : box11138_4_gram18_right.bind (run row11138Orientation.signs 5 0x72637243634232404031) = box11138_4_gram20_run0 :=
  box11138_4_gram20_run0_eq

def box11138_4_gram20 : Tree 12 := .close 5 0x72637243634232404031
private theorem box11138_4_gram20_checked : box11138_4_gram20.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box11138_4_gram20_run (by decide +kernel)

def box11138_4_gram18 : Tree 12 := .split 7 0xb4a9a2966374a96463a4a6749764 3 4 (28251963911845) box11138_4_gram19 box11138_4_gram20
private theorem box11138_4_gram18_checked : box11138_4_gram18.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box11138_4_gram18_run box11138_4_gram18_left_eq box11138_4_gram18_right_eq box11138_4_gram19_checked box11138_4_gram20_checked

def box11138_4_gram12 : Tree 12 := .split 3 0x827332404031 4 7 (-144928142135799) box11138_4_gram13 box11138_4_gram18
private theorem box11138_4_gram12_checked : box11138_4_gram12.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram11_left = true :=
  Tree.checkToFrom_split_eq box11138_4_gram12_run box11138_4_gram12_left_eq box11138_4_gram12_right_eq box11138_4_gram13_checked box11138_4_gram18_checked

private def box11138_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram11_right.bind (run row11138Orientation.signs 17 0xa872824384a754a250a2a8728462a27382737261213072a3a24363423240a0434031))).map Grid.toRows)
private def box11138_4_gram21_run0 : Option (Grid 12) := box11138_4_gram21_run0Rows.map Grid.ofRows
private theorem box11138_4_gram21_run0_eq : (box11138_4_gram11_right.bind (run row11138Orientation.signs 17 0xa872824384a754a250a2a8728462a27382737261213072a3a24363423240a0434031)) = box11138_4_gram21_run0 := by decide +kernel

private theorem box11138_4_gram21_run : box11138_4_gram11_right.bind (run row11138Orientation.signs 17 0xa872824384a754a250a2a8728462a27382737261213072a3a24363423240a0434031) = box11138_4_gram21_run0 :=
  box11138_4_gram21_run0_eq

private def box11138_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram21_run0 0 0 4 7 (-144928142135799) false).map Grid.toRows)
private def box11138_4_gram21_left : Option (Grid 12) := box11138_4_gram21_leftRows.map Grid.ofRows
private theorem box11138_4_gram21_left_eq : splitChild? row11138Orientation.signs box11138_4_gram21_run0 0 0 4 7 (-144928142135799) false = box11138_4_gram21_left := by decide +kernel

private def box11138_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram21_run0 0 0 4 7 (-144928142135799) true).map Grid.toRows)
private def box11138_4_gram21_right : Option (Grid 12) := box11138_4_gram21_rightRows.map Grid.ofRows
private theorem box11138_4_gram21_right_eq : splitChild? row11138Orientation.signs box11138_4_gram21_run0 0 0 4 7 (-144928142135799) true = box11138_4_gram21_right := by decide +kernel

private def box11138_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram21_left.bind (run row11138Orientation.signs 30 0x82b5b2a5b284ba93b493b243824384628540824084b9b4a9b39898a782a5a9649364a863804393729362854084b998a763a79276a974a67497648473))).map Grid.toRows)
private def box11138_4_gram22_run0 : Option (Grid 12) := box11138_4_gram22_run0Rows.map Grid.ofRows
private theorem box11138_4_gram22_run0_eq : (box11138_4_gram21_left.bind (run row11138Orientation.signs 30 0x82b5b2a5b284ba93b493b243824384628540824084b9b4a9b39898a782a5a9649364a863804393729362854084b998a763a79276a974a67497648473)) = box11138_4_gram22_run0 := by decide +kernel

private theorem box11138_4_gram22_run : box11138_4_gram21_left.bind (run row11138Orientation.signs 30 0x82b5b2a5b284ba93b493b243824384628540824084b9b4a9b39898a782a5a9649364a863804393729362854084b998a763a79276a974a67497648473) = box11138_4_gram22_run0 :=
  box11138_4_gram22_run0_eq

def box11138_4_gram22 : Tree 12 := .close 30 0x82b5b2a5b284ba93b493b243824384628540824084b9b4a9b39898a782a5a9649364a863804393729362854084b998a763a79276a974a67497648473
private theorem box11138_4_gram22_checked : box11138_4_gram22.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram21_left = true :=
  Tree.checkToFrom_close_eq box11138_4_gram22_run (by decide +kernel)

private def box11138_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram21_right.bind (run row11138Orientation.signs 32 0x20b5b2a5b0a5b284b0845084826454a3ba93b493b083b243a243804350a254829372846253628540824084b953b8b39898a793a7a097a2969074a9649264726472a37083a863804365a254a29372846293626342904270428240324084b998a7a2969276427663a4a974a67497648043))).map Grid.toRows)
private def box11138_4_gram23_run0 : Option (Grid 12) := box11138_4_gram23_run0Rows.map Grid.ofRows
private theorem box11138_4_gram23_run0_eq : (box11138_4_gram21_right.bind (run row11138Orientation.signs 32 0x20b5b2a5b0a5b284b0845084826454a3ba93b493b083b243a243804350a254829372846253628540824084b953b8b39898a793a7a097a2969074a9649264726472a37083a863804365a254a29372846293626342904270428240324084b998a7a2969276427663a4a974a67497648043)) = box11138_4_gram23_run0 := by decide +kernel

private def box11138_4_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram23_run0.bind (run row11138Orientation.signs 24 0x20b5b2a5b0a5b284b0845084826454a3ba93b493b083b243a243804350a254829372846253628540824084b953b8b398))).map Grid.toRows)
private def box11138_4_gram23_run32 : Option (Grid 12) := box11138_4_gram23_run32Rows.map Grid.ofRows
private theorem box11138_4_gram23_run32_eq : (box11138_4_gram23_run0.bind (run row11138Orientation.signs 24 0x20b5b2a5b0a5b284b0845084826454a3ba93b493b083b243a243804350a254829372846253628540824084b953b8b398)) = box11138_4_gram23_run32 := by decide +kernel

private theorem box11138_4_gram23_run : box11138_4_gram21_right.bind (run row11138Orientation.signs 56 0x20b5b2a5b0a5b284b0845084826454a3ba93b493b083b243a243804350a254829372846253628540824084b953b8b39898a793a7a097a2969074a9649264726472a37083a863804365a254a29372846293626342904270428240324084b998a7a2969276427663a4a974a67497648043) = box11138_4_gram23_run32 :=
  run_from_eq row11138Orientation.signs 32 24 0x20b5b2a5b0a5b284b0845084826454a3ba93b493b083b243a243804350a254829372846253628540824084b953b8b39898a793a7a097a2969074a9649264726472a37083a863804365a254a29372846293626342904270428240324084b998a7a2969276427663a4a974a67497648043 box11138_4_gram23_run0_eq (box11138_4_gram23_run32_eq)

def box11138_4_gram23 : Tree 12 := .close 56 0x20b5b2a5b0a5b284b0845084826454a3ba93b493b083b243a243804350a254829372846253628540824084b953b8b39898a793a7a097a2969074a9649264726472a37083a863804365a254a29372846293626342904270428240324084b998a7a2969276427663a4a974a67497648043
private theorem box11138_4_gram23_checked : box11138_4_gram23.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram21_right = true :=
  Tree.checkToFrom_close_eq box11138_4_gram23_run (by decide +kernel)

def box11138_4_gram21 : Tree 12 := .split 17 0xa872824384a754a250a2a8728462a27382737261213072a3a24363423240a0434031 4 7 (-144928142135799) box11138_4_gram22 box11138_4_gram23
private theorem box11138_4_gram21_checked : box11138_4_gram21.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram11_right = true :=
  Tree.checkToFrom_split_eq box11138_4_gram21_run box11138_4_gram21_left_eq box11138_4_gram21_right_eq box11138_4_gram22_checked box11138_4_gram23_checked

def box11138_4_gram11 : Tree 12 := .split 0 0x0 3 4 (38598987895781) box11138_4_gram12 box11138_4_gram21
private theorem box11138_4_gram11_checked : box11138_4_gram11.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box11138_4_gram11_run box11138_4_gram11_left_eq box11138_4_gram11_right_eq box11138_4_gram12_checked box11138_4_gram21_checked

def box11138_4_gram3 : Tree 12 := .split 1 0xa042 4 7 (-165163782314925) box11138_4_gram4 box11138_4_gram11
private theorem box11138_4_gram3_checked : box11138_4_gram3.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box11138_4_gram3_run box11138_4_gram3_left_eq box11138_4_gram3_right_eq box11138_4_gram4_checked box11138_4_gram11_checked

private def box11138_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram2_right.bind (run row11138Orientation.signs 11 0x8273a8637261a6742143634232407430847370434031))).map Grid.toRows)
private def box11138_4_gram24_run0 : Option (Grid 12) := box11138_4_gram24_run0Rows.map Grid.ofRows
private theorem box11138_4_gram24_run0_eq : (box11138_4_gram2_right.bind (run row11138Orientation.signs 11 0x8273a8637261a6742143634232407430847370434031)) = box11138_4_gram24_run0 := by decide +kernel

private theorem box11138_4_gram24_run : box11138_4_gram2_right.bind (run row11138Orientation.signs 11 0x8273a8637261a6742143634232407430847370434031) = box11138_4_gram24_run0 :=
  box11138_4_gram24_run0_eq

private def box11138_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram24_run0 0 0 4 7 (-148612773888400) false).map Grid.toRows)
private def box11138_4_gram24_left : Option (Grid 12) := box11138_4_gram24_leftRows.map Grid.ofRows
private theorem box11138_4_gram24_left_eq : splitChild? row11138Orientation.signs box11138_4_gram24_run0 0 0 4 7 (-148612773888400) false = box11138_4_gram24_left := by decide +kernel

private def box11138_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram24_run0 0 0 4 7 (-148612773888400) true).map Grid.toRows)
private def box11138_4_gram24_right : Option (Grid 12) := box11138_4_gram24_rightRows.map Grid.ofRows
private theorem box11138_4_gram24_right_eq : splitChild? row11138Orientation.signs box11138_4_gram24_run0 0 0 4 7 (-148612773888400) true = box11138_4_gram24_right := by decide +kernel

private def box11138_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram24_left.bind (run row11138Orientation.signs 1 0x7043))).map Grid.toRows)
private def box11138_4_gram25_run0 : Option (Grid 12) := box11138_4_gram25_run0Rows.map Grid.ofRows
private theorem box11138_4_gram25_run0_eq : (box11138_4_gram24_left.bind (run row11138Orientation.signs 1 0x7043)) = box11138_4_gram25_run0 := by decide +kernel

private theorem box11138_4_gram25_run : box11138_4_gram24_left.bind (run row11138Orientation.signs 1 0x7043) = box11138_4_gram25_run0 :=
  box11138_4_gram25_run0_eq

def box11138_4_gram25 : Tree 12 := .close 1 0x7043
private theorem box11138_4_gram25_checked : box11138_4_gram25.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram24_left = true :=
  Tree.checkToFrom_close_eq box11138_4_gram25_run (by decide +kernel)

private def box11138_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram24_right.bind (run row11138Orientation.signs 28 0x8462824084b9b4828462824042868264b2438462824084b9b4a9b39898a786a793a7a964a8638462824084b998a763a7a974a67493749764))).map Grid.toRows)
private def box11138_4_gram26_run0 : Option (Grid 12) := box11138_4_gram26_run0Rows.map Grid.ofRows
private theorem box11138_4_gram26_run0_eq : (box11138_4_gram24_right.bind (run row11138Orientation.signs 28 0x8462824084b9b4828462824042868264b2438462824084b9b4a9b39898a786a793a7a964a8638462824084b998a763a7a974a67493749764)) = box11138_4_gram26_run0 := by decide +kernel

private theorem box11138_4_gram26_run : box11138_4_gram24_right.bind (run row11138Orientation.signs 28 0x8462824084b9b4828462824042868264b2438462824084b9b4a9b39898a786a793a7a964a8638462824084b998a763a7a974a67493749764) = box11138_4_gram26_run0 :=
  box11138_4_gram26_run0_eq

def box11138_4_gram26 : Tree 12 := .close 28 0x8462824084b9b4828462824042868264b2438462824084b9b4a9b39898a786a793a7a964a8638462824084b998a763a7a974a67493749764
private theorem box11138_4_gram26_checked : box11138_4_gram26.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box11138_4_gram26_run (by decide +kernel)

def box11138_4_gram24 : Tree 12 := .split 11 0x8273a8637261a6742143634232407430847370434031 4 7 (-148612773888400) box11138_4_gram25 box11138_4_gram26
private theorem box11138_4_gram24_checked : box11138_4_gram24.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram2_right = true :=
  Tree.checkToFrom_split_eq box11138_4_gram24_run box11138_4_gram24_left_eq box11138_4_gram24_right_eq box11138_4_gram25_checked box11138_4_gram26_checked

def box11138_4_gram2 : Tree 12 := .split 0 0x0 3 4 (59293035863653) box11138_4_gram3 box11138_4_gram24
private theorem box11138_4_gram2_checked : box11138_4_gram2.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box11138_4_gram2_run box11138_4_gram2_left_eq box11138_4_gram2_right_eq box11138_4_gram3_checked box11138_4_gram24_checked

private def box11138_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram1_right.bind (run row11138Orientation.signs 1 0x7264))).map Grid.toRows)
private def box11138_4_gram27_run0 : Option (Grid 12) := box11138_4_gram27_run0Rows.map Grid.ofRows
private theorem box11138_4_gram27_run0_eq : (box11138_4_gram1_right.bind (run row11138Orientation.signs 1 0x7264)) = box11138_4_gram27_run0 := by decide +kernel

private theorem box11138_4_gram27_run : box11138_4_gram1_right.bind (run row11138Orientation.signs 1 0x7264) = box11138_4_gram27_run0 :=
  box11138_4_gram27_run0_eq

private def box11138_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram27_run0 0 0 3 4 (59293035863653) false).map Grid.toRows)
private def box11138_4_gram27_left : Option (Grid 12) := box11138_4_gram27_leftRows.map Grid.ofRows
private theorem box11138_4_gram27_left_eq : splitChild? row11138Orientation.signs box11138_4_gram27_run0 0 0 3 4 (59293035863653) false = box11138_4_gram27_left := by decide +kernel

private def box11138_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram27_run0 0 0 3 4 (59293035863653) true).map Grid.toRows)
private def box11138_4_gram27_right : Option (Grid 12) := box11138_4_gram27_rightRows.map Grid.ofRows
private theorem box11138_4_gram27_right_eq : splitChild? row11138Orientation.signs box11138_4_gram27_run0 0 0 3 4 (59293035863653) true = box11138_4_gram27_right := by decide +kernel

private def box11138_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram27_left.bind (run row11138Orientation.signs 2 0x32404031))).map Grid.toRows)
private def box11138_4_gram28_run0 : Option (Grid 12) := box11138_4_gram28_run0Rows.map Grid.ofRows
private theorem box11138_4_gram28_run0_eq : (box11138_4_gram27_left.bind (run row11138Orientation.signs 2 0x32404031)) = box11138_4_gram28_run0 := by decide +kernel

private theorem box11138_4_gram28_run : box11138_4_gram27_left.bind (run row11138Orientation.signs 2 0x32404031) = box11138_4_gram28_run0 :=
  box11138_4_gram28_run0_eq

private def box11138_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram28_run0 0 0 4 7 (-84221221598421) false).map Grid.toRows)
private def box11138_4_gram28_left : Option (Grid 12) := box11138_4_gram28_leftRows.map Grid.ofRows
private theorem box11138_4_gram28_left_eq : splitChild? row11138Orientation.signs box11138_4_gram28_run0 0 0 4 7 (-84221221598421) false = box11138_4_gram28_left := by decide +kernel

private def box11138_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram28_run0 0 0 4 7 (-84221221598421) true).map Grid.toRows)
private def box11138_4_gram28_right : Option (Grid 12) := box11138_4_gram28_rightRows.map Grid.ofRows
private theorem box11138_4_gram28_right_eq : splitChild? row11138Orientation.signs box11138_4_gram28_run0 0 0 4 7 (-84221221598421) true = box11138_4_gram28_right := by decide +kernel

private def box11138_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram28_left.bind (run row11138Orientation.signs 2 0xa6747264))).map Grid.toRows)
private def box11138_4_gram29_run0 : Option (Grid 12) := box11138_4_gram29_run0Rows.map Grid.ofRows
private theorem box11138_4_gram29_run0_eq : (box11138_4_gram28_left.bind (run row11138Orientation.signs 2 0xa6747264)) = box11138_4_gram29_run0 := by decide +kernel

private theorem box11138_4_gram29_run : box11138_4_gram28_left.bind (run row11138Orientation.signs 2 0xa6747264) = box11138_4_gram29_run0 :=
  box11138_4_gram29_run0_eq

private def box11138_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram29_run0 0 0 3 4 (38598987895781) false).map Grid.toRows)
private def box11138_4_gram29_left : Option (Grid 12) := box11138_4_gram29_leftRows.map Grid.ofRows
private theorem box11138_4_gram29_left_eq : splitChild? row11138Orientation.signs box11138_4_gram29_run0 0 0 3 4 (38598987895781) false = box11138_4_gram29_left := by decide +kernel

private def box11138_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram29_run0 0 0 3 4 (38598987895781) true).map Grid.toRows)
private def box11138_4_gram29_right : Option (Grid 12) := box11138_4_gram29_rightRows.map Grid.ofRows
private theorem box11138_4_gram29_right_eq : splitChild? row11138Orientation.signs box11138_4_gram29_run0 0 0 3 4 (38598987895781) true = box11138_4_gram29_right := by decide +kernel

private def box11138_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram29_left.bind (run row11138Orientation.signs 10 0x42a3a27342737243726132402130327663a44031))).map Grid.toRows)
private def box11138_4_gram30_run0 : Option (Grid 12) := box11138_4_gram30_run0Rows.map Grid.ofRows
private theorem box11138_4_gram30_run0_eq : (box11138_4_gram29_left.bind (run row11138Orientation.signs 10 0x42a3a27342737243726132402130327663a44031)) = box11138_4_gram30_run0 := by decide +kernel

private theorem box11138_4_gram30_run : box11138_4_gram29_left.bind (run row11138Orientation.signs 10 0x42a3a27342737243726132402130327663a44031) = box11138_4_gram30_run0 :=
  box11138_4_gram30_run0_eq

def box11138_4_gram30 : Tree 12 := .close 10 0x42a3a27342737243726132402130327663a44031
private theorem box11138_4_gram30_checked : box11138_4_gram30.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box11138_4_gram30_run (by decide +kernel)

private def box11138_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram29_right.bind (run row11138Orientation.signs 8 0x207372437043324070a4a043a0424031))).map Grid.toRows)
private def box11138_4_gram31_run0 : Option (Grid 12) := box11138_4_gram31_run0Rows.map Grid.ofRows
private theorem box11138_4_gram31_run0_eq : (box11138_4_gram29_right.bind (run row11138Orientation.signs 8 0x207372437043324070a4a043a0424031)) = box11138_4_gram31_run0 := by decide +kernel

private theorem box11138_4_gram31_run : box11138_4_gram29_right.bind (run row11138Orientation.signs 8 0x207372437043324070a4a043a0424031) = box11138_4_gram31_run0 :=
  box11138_4_gram31_run0_eq

def box11138_4_gram31 : Tree 12 := .close 8 0x207372437043324070a4a043a0424031
private theorem box11138_4_gram31_checked : box11138_4_gram31.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box11138_4_gram31_run (by decide +kernel)

def box11138_4_gram29 : Tree 12 := .split 2 0xa6747264 3 4 (38598987895781) box11138_4_gram30 box11138_4_gram31
private theorem box11138_4_gram29_checked : box11138_4_gram29.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram28_left = true :=
  Tree.checkToFrom_split_eq box11138_4_gram29_run box11138_4_gram29_left_eq box11138_4_gram29_right_eq box11138_4_gram30_checked box11138_4_gram31_checked

private def box11138_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram28_right.bind (run row11138Orientation.signs 4 0x32a4a27432747243))).map Grid.toRows)
private def box11138_4_gram32_run0 : Option (Grid 12) := box11138_4_gram32_run0Rows.map Grid.ofRows
private theorem box11138_4_gram32_run0_eq : (box11138_4_gram28_right.bind (run row11138Orientation.signs 4 0x32a4a27432747243)) = box11138_4_gram32_run0 := by decide +kernel

private theorem box11138_4_gram32_run : box11138_4_gram28_right.bind (run row11138Orientation.signs 4 0x32a4a27432747243) = box11138_4_gram32_run0 :=
  box11138_4_gram32_run0_eq

def box11138_4_gram32 : Tree 12 := .close 4 0x32a4a27432747243
private theorem box11138_4_gram32_checked : box11138_4_gram32.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box11138_4_gram32_run (by decide +kernel)

def box11138_4_gram28 : Tree 12 := .split 2 0x32404031 4 7 (-84221221598421) box11138_4_gram29 box11138_4_gram32
private theorem box11138_4_gram28_checked : box11138_4_gram28.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram27_left = true :=
  Tree.checkToFrom_split_eq box11138_4_gram28_run box11138_4_gram28_left_eq box11138_4_gram28_right_eq box11138_4_gram29_checked box11138_4_gram32_checked

private def box11138_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram27_right.bind (run row11138Orientation.signs 13 0x8273a04270422130427672a3a2433240427672a3a24332404031))).map Grid.toRows)
private def box11138_4_gram33_run0 : Option (Grid 12) := box11138_4_gram33_run0Rows.map Grid.ofRows
private theorem box11138_4_gram33_run0_eq : (box11138_4_gram27_right.bind (run row11138Orientation.signs 13 0x8273a04270422130427672a3a2433240427672a3a24332404031)) = box11138_4_gram33_run0 := by decide +kernel

private theorem box11138_4_gram33_run : box11138_4_gram27_right.bind (run row11138Orientation.signs 13 0x8273a04270422130427672a3a2433240427672a3a24332404031) = box11138_4_gram33_run0 :=
  box11138_4_gram33_run0_eq

private def box11138_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram33_run0 0 0 4 7 (-84797468115189) false).map Grid.toRows)
private def box11138_4_gram33_left : Option (Grid 12) := box11138_4_gram33_leftRows.map Grid.ofRows
private theorem box11138_4_gram33_left_eq : splitChild? row11138Orientation.signs box11138_4_gram33_run0 0 0 4 7 (-84797468115189) false = box11138_4_gram33_left := by decide +kernel

private def box11138_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram33_run0 0 0 4 7 (-84797468115189) true).map Grid.toRows)
private def box11138_4_gram33_right : Option (Grid 12) := box11138_4_gram33_rightRows.map Grid.ofRows
private theorem box11138_4_gram33_right_eq : splitChild? row11138Orientation.signs box11138_4_gram33_run0 0 0 4 7 (-84797468115189) true = box11138_4_gram33_right := by decide +kernel

private def box11138_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram33_left.bind (run row11138Orientation.signs 11 0x846282408462824084a7a8728462a674927497647264))).map Grid.toRows)
private def box11138_4_gram34_run0 : Option (Grid 12) := box11138_4_gram34_run0Rows.map Grid.ofRows
private theorem box11138_4_gram34_run0_eq : (box11138_4_gram33_left.bind (run row11138Orientation.signs 11 0x846282408462824084a7a8728462a674927497647264)) = box11138_4_gram34_run0 := by decide +kernel

private theorem box11138_4_gram34_run : box11138_4_gram33_left.bind (run row11138Orientation.signs 11 0x846282408462824084a7a8728462a674927497647264) = box11138_4_gram34_run0 :=
  box11138_4_gram34_run0_eq

private def box11138_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram34_run0 0 0 3 4 (79987083831525) false).map Grid.toRows)
private def box11138_4_gram34_left : Option (Grid 12) := box11138_4_gram34_leftRows.map Grid.ofRows
private theorem box11138_4_gram34_left_eq : splitChild? row11138Orientation.signs box11138_4_gram34_run0 0 0 3 4 (79987083831525) false = box11138_4_gram34_left := by decide +kernel

private def box11138_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11138Orientation.signs box11138_4_gram34_run0 0 0 3 4 (79987083831525) true).map Grid.toRows)
private def box11138_4_gram34_right : Option (Grid 12) := box11138_4_gram34_rightRows.map Grid.ofRows
private theorem box11138_4_gram34_right_eq : splitChild? row11138Orientation.signs box11138_4_gram34_run0 0 0 3 4 (79987083831525) true = box11138_4_gram34_right := by decide +kernel

private def box11138_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram34_left.bind (run row11138Orientation.signs 32 0x40838042843284b998a782b5a9649764b243b482a872a632743285408240324084b9b4a9b39898a793a74276a964976493647264b25472a382738073a8638463a24354a29362506263426042a632843274326032324086a7427663a470a472a3a2738273a863a643a243a043634240313240))).map Grid.toRows)
private def box11138_4_gram35_run0 : Option (Grid 12) := box11138_4_gram35_run0Rows.map Grid.ofRows
private theorem box11138_4_gram35_run0_eq : (box11138_4_gram34_left.bind (run row11138Orientation.signs 32 0x40838042843284b998a782b5a9649764b243b482a872a632743285408240324084b9b4a9b39898a793a74276a964976493647264b25472a382738073a8638463a24354a29362506263426042a632843274326032324086a7427663a470a472a3a2738273a863a643a243a043634240313240)) = box11138_4_gram35_run0 := by decide +kernel

private def box11138_4_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram35_run0.bind (run row11138Orientation.signs 25 0x40838042843284b998a782b5a9649764b243b482a872a632743285408240324084b9b4a9b39898a793a74276a96497649364))).map Grid.toRows)
private def box11138_4_gram35_run32 : Option (Grid 12) := box11138_4_gram35_run32Rows.map Grid.ofRows
private theorem box11138_4_gram35_run32_eq : (box11138_4_gram35_run0.bind (run row11138Orientation.signs 25 0x40838042843284b998a782b5a9649764b243b482a872a632743285408240324084b9b4a9b39898a793a74276a96497649364)) = box11138_4_gram35_run32 := by decide +kernel

private theorem box11138_4_gram35_run : box11138_4_gram34_left.bind (run row11138Orientation.signs 57 0x40838042843284b998a782b5a9649764b243b482a872a632743285408240324084b9b4a9b39898a793a74276a964976493647264b25472a382738073a8638463a24354a29362506263426042a632843274326032324086a7427663a470a472a3a2738273a863a643a243a043634240313240) = box11138_4_gram35_run32 :=
  run_from_eq row11138Orientation.signs 32 25 0x40838042843284b998a782b5a9649764b243b482a872a632743285408240324084b9b4a9b39898a793a74276a964976493647264b25472a382738073a8638463a24354a29362506263426042a632843274326032324086a7427663a470a472a3a2738273a863a643a243a043634240313240 box11138_4_gram35_run0_eq (box11138_4_gram35_run32_eq)

def box11138_4_gram35 : Tree 12 := .close 57 0x40838042843284b998a782b5a9649764b243b482a872a632743285408240324084b9b4a9b39898a793a74276a964976493647264b25472a382738073a8638463a24354a29362506263426042a632843274326032324086a7427663a470a472a3a2738273a863a643a243a043634240313240
private theorem box11138_4_gram35_checked : box11138_4_gram35.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram34_left = true :=
  Tree.checkToFrom_close_eq box11138_4_gram35_run (by decide +kernel)

private def box11138_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram34_right.bind (run row11138Orientation.signs 32 0x73b8b394b4829340824084b9b48284629062824084b9b4a998a793a760a4a9649264b2548273b48284626042a6324231a84082403240213084b998a7a9647264b25482738073a263a243846263427042a6324231a84082403240213084b998a7a964726482738073a263a24384626342a6324231a840824032402130a0979074a964a263a243846293629062634290427042423182407240324021309264726460328431423140313240))).map Grid.toRows)
private def box11138_4_gram36_run0 : Option (Grid 12) := box11138_4_gram36_run0Rows.map Grid.ofRows
private theorem box11138_4_gram36_run0_eq : (box11138_4_gram34_right.bind (run row11138Orientation.signs 32 0x73b8b394b4829340824084b9b48284629062824084b9b4a998a793a760a4a9649264b2548273b48284626042a6324231a84082403240213084b998a7a9647264b25482738073a263a243846263427042a6324231a84082403240213084b998a7a964726482738073a263a24384626342a6324231a840824032402130a0979074a964a263a243846293629062634290427042423182407240324021309264726460328431423140313240)) = box11138_4_gram36_run0 := by decide +kernel

private def box11138_4_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram36_run0.bind (run row11138Orientation.signs 32 0x73b8b394b4829340824084b9b48284629062824084b9b4a998a793a760a4a9649264b2548273b48284626042a6324231a84082403240213084b998a7a9647264b25482738073a263a243846263427042a6324231a84082403240213084b998a7a964726482738073a263))).map Grid.toRows)
private def box11138_4_gram36_run32 : Option (Grid 12) := box11138_4_gram36_run32Rows.map Grid.ofRows
private theorem box11138_4_gram36_run32_eq : (box11138_4_gram36_run0.bind (run row11138Orientation.signs 32 0x73b8b394b4829340824084b9b48284629062824084b9b4a998a793a760a4a9649264b2548273b48284626042a6324231a84082403240213084b998a7a9647264b25482738073a263a243846263427042a6324231a84082403240213084b998a7a964726482738073a263)) = box11138_4_gram36_run32 := by decide +kernel

private def box11138_4_gram36_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram36_run32.bind (run row11138Orientation.signs 21 0x73b8b394b4829340824084b9b48284629062824084b9b4a998a793a760a4a9649264b2548273b4828462))).map Grid.toRows)
private def box11138_4_gram36_run64 : Option (Grid 12) := box11138_4_gram36_run64Rows.map Grid.ofRows
private theorem box11138_4_gram36_run64_eq : (box11138_4_gram36_run32.bind (run row11138Orientation.signs 21 0x73b8b394b4829340824084b9b48284629062824084b9b4a998a793a760a4a9649264b2548273b4828462)) = box11138_4_gram36_run64 := by decide +kernel

private theorem box11138_4_gram36_run : box11138_4_gram34_right.bind (run row11138Orientation.signs 85 0x73b8b394b4829340824084b9b48284629062824084b9b4a998a793a760a4a9649264b2548273b48284626042a6324231a84082403240213084b998a7a9647264b25482738073a263a243846263427042a6324231a84082403240213084b998a7a964726482738073a263a24384626342a6324231a840824032402130a0979074a964a263a243846293629062634290427042423182407240324021309264726460328431423140313240) = box11138_4_gram36_run64 :=
  run_from_eq row11138Orientation.signs 32 53 0x73b8b394b4829340824084b9b48284629062824084b9b4a998a793a760a4a9649264b2548273b48284626042a6324231a84082403240213084b998a7a9647264b25482738073a263a243846263427042a6324231a84082403240213084b998a7a964726482738073a263a24384626342a6324231a840824032402130a0979074a964a263a243846293629062634290427042423182407240324021309264726460328431423140313240 box11138_4_gram36_run0_eq (run_from_eq row11138Orientation.signs 32 21 0x73b8b394b4829340824084b9b48284629062824084b9b4a998a793a760a4a9649264b2548273b48284626042a6324231a84082403240213084b998a7a9647264b25482738073a263a243846263427042a6324231a84082403240213084b998a7a964726482738073a263 box11138_4_gram36_run32_eq (box11138_4_gram36_run64_eq))

def box11138_4_gram36 : Tree 12 := .close 85 0x73b8b394b4829340824084b9b48284629062824084b9b4a998a793a760a4a9649264b2548273b48284626042a6324231a84082403240213084b998a7a9647264b25482738073a263a243846263427042a6324231a84082403240213084b998a7a964726482738073a263a24384626342a6324231a840824032402130a0979074a964a263a243846293629062634290427042423182407240324021309264726460328431423140313240
private theorem box11138_4_gram36_checked : box11138_4_gram36.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram34_right = true :=
  Tree.checkToFrom_close_eq box11138_4_gram36_run (by decide +kernel)

def box11138_4_gram34 : Tree 12 := .split 11 0x846282408462824084a7a8728462a674927497647264 3 4 (79987083831525) box11138_4_gram35 box11138_4_gram36
private theorem box11138_4_gram34_checked : box11138_4_gram34.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram33_left = true :=
  Tree.checkToFrom_split_eq box11138_4_gram34_run box11138_4_gram34_left_eq box11138_4_gram34_right_eq box11138_4_gram35_checked box11138_4_gram36_checked

private def box11138_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram33_right.bind (run row11138Orientation.signs 3 0x746272417240))).map Grid.toRows)
private def box11138_4_gram37_run0 : Option (Grid 12) := box11138_4_gram37_run0Rows.map Grid.ofRows
private theorem box11138_4_gram37_run0_eq : (box11138_4_gram33_right.bind (run row11138Orientation.signs 3 0x746272417240)) = box11138_4_gram37_run0 := by decide +kernel

private theorem box11138_4_gram37_run : box11138_4_gram33_right.bind (run row11138Orientation.signs 3 0x746272417240) = box11138_4_gram37_run0 :=
  box11138_4_gram37_run0_eq

def box11138_4_gram37 : Tree 12 := .close 3 0x746272417240
private theorem box11138_4_gram37_checked : box11138_4_gram37.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram33_right = true :=
  Tree.checkToFrom_close_eq box11138_4_gram37_run (by decide +kernel)

def box11138_4_gram33 : Tree 12 := .split 13 0x8273a04270422130427672a3a2433240427672a3a24332404031 4 7 (-84797468115189) box11138_4_gram34 box11138_4_gram37
private theorem box11138_4_gram33_checked : box11138_4_gram33.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram27_right = true :=
  Tree.checkToFrom_split_eq box11138_4_gram33_run box11138_4_gram33_left_eq box11138_4_gram33_right_eq box11138_4_gram34_checked box11138_4_gram37_checked

def box11138_4_gram27 : Tree 12 := .split 1 0x7264 3 4 (59293035863653) box11138_4_gram28 box11138_4_gram33
private theorem box11138_4_gram27_checked : box11138_4_gram27.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box11138_4_gram27_run box11138_4_gram27_left_eq box11138_4_gram27_right_eq box11138_4_gram28_checked box11138_4_gram33_checked

def box11138_4_gram1 : Tree 12 := .split 1 0x3210 4 7 (-124692501956673) box11138_4_gram2 box11138_4_gram27
private theorem box11138_4_gram1_checked : box11138_4_gram1.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box11138_4_gram1_run box11138_4_gram1_left_eq box11138_4_gram1_right_eq box11138_4_gram2_checked box11138_4_gram27_checked

private def box11138_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11138_4_gram0_right.bind (run row11138Orientation.signs 1 0x3041))).map Grid.toRows)
private def box11138_4_gram38_run0 : Option (Grid 12) := box11138_4_gram38_run0Rows.map Grid.ofRows
private theorem box11138_4_gram38_run0_eq : (box11138_4_gram0_right.bind (run row11138Orientation.signs 1 0x3041)) = box11138_4_gram38_run0 := by decide +kernel

private theorem box11138_4_gram38_run : box11138_4_gram0_right.bind (run row11138Orientation.signs 1 0x3041) = box11138_4_gram38_run0 :=
  box11138_4_gram38_run0_eq

def box11138_4_gram38 : Tree 12 := .close 1 0x3041
private theorem box11138_4_gram38_checked : box11138_4_gram38.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box11138_4_gram38_run (by decide +kernel)

def box11138_4_gram0 : Tree 12 := .split 0 0x0 3 4 (100681131799397) box11138_4_gram1 box11138_4_gram38
private theorem box11138_4_gram0_checked : box11138_4_gram0.checkToFrom row11138Orientation.signs (fun _ => false) box11138_4_start = true :=
  Tree.checkToFrom_split_eq box11138_4_gram0_run box11138_4_gram0_left_eq box11138_4_gram0_right_eq box11138_4_gram1_checked box11138_4_gram38_checked

def box11138_4 : CoherenceTree 12 := .box box11138_4_gram0

theorem box11138_4_checked : box11138_4.withAngles row11138Pattern row11138Orientation.signs row11138Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11138Pattern) (s := row11138Orientation.signs) (cuts := row11138Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box11138_4_gram0)
    box11138_4_start_eq box11138_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
