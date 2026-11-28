module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box29.Bounds

/-! # Gram checks for row 19941 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_29_gram8_run : box19941_29_gram7_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram7_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram7_left

private def box19941_29_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram7_left 0 0 1 11 (51827411798673) false).map Grid.toRows)
private def box19941_29_gram8_left : Option (Grid 12) := box19941_29_gram8_leftRows.map Grid.ofRows
private theorem box19941_29_gram8_left_eq : splitChild? row19941Orientation.signs box19941_29_gram7_left 0 0 1 11 (51827411798673) false = box19941_29_gram8_left := by decide +kernel

private def box19941_29_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram7_left 0 0 1 11 (51827411798673) true).map Grid.toRows)
private def box19941_29_gram8_right : Option (Grid 12) := box19941_29_gram8_rightRows.map Grid.ofRows
private theorem box19941_29_gram8_right_eq : splitChild? row19941Orientation.signs box19941_29_gram7_left 0 0 1 11 (51827411798673) true = box19941_29_gram8_right := by decide +kernel

private theorem box19941_29_gram9_run : box19941_29_gram8_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram8_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram8_left

private def box19941_29_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram8_left 0 0 4 11 (51827411798673) false).map Grid.toRows)
private def box19941_29_gram9_left : Option (Grid 12) := box19941_29_gram9_leftRows.map Grid.ofRows
private theorem box19941_29_gram9_left_eq : splitChild? row19941Orientation.signs box19941_29_gram8_left 0 0 4 11 (51827411798673) false = box19941_29_gram9_left := by decide +kernel

private def box19941_29_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram8_left 0 0 4 11 (51827411798673) true).map Grid.toRows)
private def box19941_29_gram9_right : Option (Grid 12) := box19941_29_gram9_rightRows.map Grid.ofRows
private theorem box19941_29_gram9_right_eq : splitChild? row19941Orientation.signs box19941_29_gram8_left 0 0 4 11 (51827411798673) true = box19941_29_gram9_right := by decide +kernel

private theorem box19941_29_gram10_run : box19941_29_gram9_left.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram9_left :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram9_left

private def box19941_29_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram9_left 0 0 1 11 (40577268231256) false).map Grid.toRows)
private def box19941_29_gram10_left : Option (Grid 12) := box19941_29_gram10_leftRows.map Grid.ofRows
private theorem box19941_29_gram10_left_eq : splitChild? row19941Orientation.signs box19941_29_gram9_left 0 0 1 11 (40577268231256) false = box19941_29_gram10_left := by decide +kernel

private def box19941_29_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram9_left 0 0 1 11 (40577268231256) true).map Grid.toRows)
private def box19941_29_gram10_right : Option (Grid 12) := box19941_29_gram10_rightRows.map Grid.ofRows
private theorem box19941_29_gram10_right_eq : splitChild? row19941Orientation.signs box19941_29_gram9_left 0 0 1 11 (40577268231256) true = box19941_29_gram10_right := by decide +kernel

private def box19941_29_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram10_left.bind (run row19941Orientation.signs 17 0x536253212130321021535362321021535362653263203210215321303210215353b1))).map Grid.toRows)
private def box19941_29_gram11_run0 : Option (Grid 12) := box19941_29_gram11_run0Rows.map Grid.ofRows
private theorem box19941_29_gram11_run0_eq : (box19941_29_gram10_left.bind (run row19941Orientation.signs 17 0x536253212130321021535362321021535362653263203210215321303210215353b1)) = box19941_29_gram11_run0 := by decide +kernel

private theorem box19941_29_gram11_run : box19941_29_gram10_left.bind (run row19941Orientation.signs 17 0x536253212130321021535362321021535362653263203210215321303210215353b1) = box19941_29_gram11_run0 :=
  box19941_29_gram11_run0_eq

def box19941_29_gram11 : Tree 12 := .close 17 0x536253212130321021535362321021535362653263203210215321303210215353b1
private theorem box19941_29_gram11_checked : box19941_29_gram11.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram10_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram11_run (by decide +kernel)

private def box19941_29_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram10_right.bind (run row19941Orientation.signs 18 0x5362532121303210215353622130321021535362653232102153213063203210215353b1))).map Grid.toRows)
private def box19941_29_gram12_run0 : Option (Grid 12) := box19941_29_gram12_run0Rows.map Grid.ofRows
private theorem box19941_29_gram12_run0_eq : (box19941_29_gram10_right.bind (run row19941Orientation.signs 18 0x5362532121303210215353622130321021535362653232102153213063203210215353b1)) = box19941_29_gram12_run0 := by decide +kernel

private theorem box19941_29_gram12_run : box19941_29_gram10_right.bind (run row19941Orientation.signs 18 0x5362532121303210215353622130321021535362653232102153213063203210215353b1) = box19941_29_gram12_run0 :=
  box19941_29_gram12_run0_eq

def box19941_29_gram12 : Tree 12 := .close 18 0x5362532121303210215353622130321021535362653232102153213063203210215353b1
private theorem box19941_29_gram12_checked : box19941_29_gram12.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram10_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram12_run (by decide +kernel)

def box19941_29_gram10 : Tree 12 := .split 0 0x0 1 11 (40577268231256) box19941_29_gram11 box19941_29_gram12
private theorem box19941_29_gram10_checked : box19941_29_gram10.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram9_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram10_run box19941_29_gram10_left_eq box19941_29_gram10_right_eq box19941_29_gram11_checked box19941_29_gram12_checked

private theorem box19941_29_gram13_run : box19941_29_gram9_right.bind (run row19941Orientation.signs 0 0x0) = box19941_29_gram9_right :=
  run_from_zero row19941Orientation.signs 0 box19941_29_gram9_right

private def box19941_29_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram9_right 0 0 1 11 (40577268231256) false).map Grid.toRows)
private def box19941_29_gram13_left : Option (Grid 12) := box19941_29_gram13_leftRows.map Grid.ofRows
private theorem box19941_29_gram13_left_eq : splitChild? row19941Orientation.signs box19941_29_gram9_right 0 0 1 11 (40577268231256) false = box19941_29_gram13_left := by decide +kernel

private def box19941_29_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_29_gram9_right 0 0 1 11 (40577268231256) true).map Grid.toRows)
private def box19941_29_gram13_right : Option (Grid 12) := box19941_29_gram13_rightRows.map Grid.ofRows
private theorem box19941_29_gram13_right_eq : splitChild? row19941Orientation.signs box19941_29_gram9_right 0 0 1 11 (40577268231256) true = box19941_29_gram13_right := by decide +kernel

private def box19941_29_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram13_left.bind (run row19941Orientation.signs 17 0x536253212130321021535362321021535362653232102153213063203210215353b1))).map Grid.toRows)
private def box19941_29_gram14_run0 : Option (Grid 12) := box19941_29_gram14_run0Rows.map Grid.ofRows
private theorem box19941_29_gram14_run0_eq : (box19941_29_gram13_left.bind (run row19941Orientation.signs 17 0x536253212130321021535362321021535362653232102153213063203210215353b1)) = box19941_29_gram14_run0 := by decide +kernel

private theorem box19941_29_gram14_run : box19941_29_gram13_left.bind (run row19941Orientation.signs 17 0x536253212130321021535362321021535362653232102153213063203210215353b1) = box19941_29_gram14_run0 :=
  box19941_29_gram14_run0_eq

def box19941_29_gram14 : Tree 12 := .close 17 0x536253212130321021535362321021535362653232102153213063203210215353b1
private theorem box19941_29_gram14_checked : box19941_29_gram14.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram13_left = true :=
  Tree.checkToFrom_close_eq box19941_29_gram14_run (by decide +kernel)

private def box19941_29_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram13_right.bind (run row19941Orientation.signs 18 0x5362532121303210215353623210215353626532213063203210215321303210215353b1))).map Grid.toRows)
private def box19941_29_gram15_run0 : Option (Grid 12) := box19941_29_gram15_run0Rows.map Grid.ofRows
private theorem box19941_29_gram15_run0_eq : (box19941_29_gram13_right.bind (run row19941Orientation.signs 18 0x5362532121303210215353623210215353626532213063203210215321303210215353b1)) = box19941_29_gram15_run0 := by decide +kernel

private theorem box19941_29_gram15_run : box19941_29_gram13_right.bind (run row19941Orientation.signs 18 0x5362532121303210215353623210215353626532213063203210215321303210215353b1) = box19941_29_gram15_run0 :=
  box19941_29_gram15_run0_eq

def box19941_29_gram15 : Tree 12 := .close 18 0x5362532121303210215353623210215353626532213063203210215321303210215353b1
private theorem box19941_29_gram15_checked : box19941_29_gram15.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram13_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram15_run (by decide +kernel)

def box19941_29_gram13 : Tree 12 := .split 0 0x0 1 11 (40577268231256) box19941_29_gram14 box19941_29_gram15
private theorem box19941_29_gram13_checked : box19941_29_gram13.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram9_right = true :=
  Tree.checkToFrom_split_eq box19941_29_gram13_run box19941_29_gram13_left_eq box19941_29_gram13_right_eq box19941_29_gram14_checked box19941_29_gram15_checked

def box19941_29_gram9 : Tree 12 := .split 0 0x0 4 11 (51827411798673) box19941_29_gram10 box19941_29_gram13
private theorem box19941_29_gram9_checked : box19941_29_gram9.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram8_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram9_run box19941_29_gram9_left_eq box19941_29_gram9_right_eq box19941_29_gram10_checked box19941_29_gram13_checked

private def box19941_29_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_29_gram8_right.bind (run row19941Orientation.signs 19 0x10535362502121303210215353623210215353626532213063203210215321303210215353b1))).map Grid.toRows)
private def box19941_29_gram16_run0 : Option (Grid 12) := box19941_29_gram16_run0Rows.map Grid.ofRows
private theorem box19941_29_gram16_run0_eq : (box19941_29_gram8_right.bind (run row19941Orientation.signs 19 0x10535362502121303210215353623210215353626532213063203210215321303210215353b1)) = box19941_29_gram16_run0 := by decide +kernel

private theorem box19941_29_gram16_run : box19941_29_gram8_right.bind (run row19941Orientation.signs 19 0x10535362502121303210215353623210215353626532213063203210215321303210215353b1) = box19941_29_gram16_run0 :=
  box19941_29_gram16_run0_eq

def box19941_29_gram16 : Tree 12 := .close 19 0x10535362502121303210215353623210215353626532213063203210215321303210215353b1
private theorem box19941_29_gram16_checked : box19941_29_gram16.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram8_right = true :=
  Tree.checkToFrom_close_eq box19941_29_gram16_run (by decide +kernel)

def box19941_29_gram8 : Tree 12 := .split 0 0x0 1 11 (51827411798673) box19941_29_gram9 box19941_29_gram16
theorem box19941_29_gram8_checked : box19941_29_gram8.checkToFrom row19941Orientation.signs (fun _ => false) box19941_29_gram7_left = true :=
  Tree.checkToFrom_split_eq box19941_29_gram8_run box19941_29_gram8_left_eq box19941_29_gram8_right_eq box19941_29_gram9_checked box19941_29_gram16_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
