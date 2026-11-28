module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

/-! # Gram checks for row 19941 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_27_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram49_left.bind (run row19941Orientation.signs 2 0x215353b1))).map Grid.toRows)
private def box19941_27_gram50_run0 : Option (Grid 12) := box19941_27_gram50_run0Rows.map Grid.ofRows
private theorem box19941_27_gram50_run0_eq : (box19941_27_gram49_left.bind (run row19941Orientation.signs 2 0x215353b1)) = box19941_27_gram50_run0 := by decide +kernel

private theorem box19941_27_gram50_run : box19941_27_gram49_left.bind (run row19941Orientation.signs 2 0x215353b1) = box19941_27_gram50_run0 :=
  box19941_27_gram50_run0_eq

private def box19941_27_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram50_run0 0 0 4 11 (50821322375375) false).map Grid.toRows)
private def box19941_27_gram50_left : Option (Grid 12) := box19941_27_gram50_leftRows.map Grid.ofRows
private theorem box19941_27_gram50_left_eq : splitChild? row19941Orientation.signs box19941_27_gram50_run0 0 0 4 11 (50821322375375) false = box19941_27_gram50_left := by decide +kernel

private def box19941_27_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram50_run0 0 0 4 11 (50821322375375) true).map Grid.toRows)
private def box19941_27_gram50_right : Option (Grid 12) := box19941_27_gram50_rightRows.map Grid.ofRows
private theorem box19941_27_gram50_right_eq : splitChild? row19941Orientation.signs box19941_27_gram50_run0 0 0 4 11 (50821322375375) true = box19941_27_gram50_right := by decide +kernel

private def box19941_27_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram50_left.bind (run row19941Orientation.signs 5 0x21303210215321303210))).map Grid.toRows)
private def box19941_27_gram51_run0 : Option (Grid 12) := box19941_27_gram51_run0Rows.map Grid.ofRows
private theorem box19941_27_gram51_run0_eq : (box19941_27_gram50_left.bind (run row19941Orientation.signs 5 0x21303210215321303210)) = box19941_27_gram51_run0 := by decide +kernel

private theorem box19941_27_gram51_run : box19941_27_gram50_left.bind (run row19941Orientation.signs 5 0x21303210215321303210) = box19941_27_gram51_run0 :=
  box19941_27_gram51_run0_eq

private def box19941_27_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram51_run0 0 0 1 11 (62116941193960) false).map Grid.toRows)
private def box19941_27_gram51_left : Option (Grid 12) := box19941_27_gram51_leftRows.map Grid.ofRows
private theorem box19941_27_gram51_left_eq : splitChild? row19941Orientation.signs box19941_27_gram51_run0 0 0 1 11 (62116941193960) false = box19941_27_gram51_left := by decide +kernel

private def box19941_27_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram51_run0 0 0 1 11 (62116941193960) true).map Grid.toRows)
private def box19941_27_gram51_right : Option (Grid 12) := box19941_27_gram51_rightRows.map Grid.ofRows
private theorem box19941_27_gram51_right_eq : splitChild? row19941Orientation.signs box19941_27_gram51_run0 0 0 1 11 (62116941193960) true = box19941_27_gram51_right := by decide +kernel

private def box19941_27_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram51_left.bind (run row19941Orientation.signs 12 0x3120215353623210215353626532213063203210215353b1))).map Grid.toRows)
private def box19941_27_gram52_run0 : Option (Grid 12) := box19941_27_gram52_run0Rows.map Grid.ofRows
private theorem box19941_27_gram52_run0_eq : (box19941_27_gram51_left.bind (run row19941Orientation.signs 12 0x3120215353623210215353626532213063203210215353b1)) = box19941_27_gram52_run0 := by decide +kernel

private theorem box19941_27_gram52_run : box19941_27_gram51_left.bind (run row19941Orientation.signs 12 0x3120215353623210215353626532213063203210215353b1) = box19941_27_gram52_run0 :=
  box19941_27_gram52_run0_eq

def box19941_27_gram52 : Tree 12 := .close 12 0x3120215353623210215353626532213063203210215353b1
private theorem box19941_27_gram52_checked : box19941_27_gram52.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram51_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram52_run (by decide +kernel)

private def box19941_27_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram51_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_27_gram53_run0 : Option (Grid 12) := box19941_27_gram53_run0Rows.map Grid.ofRows
private theorem box19941_27_gram53_run0_eq : (box19941_27_gram51_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_27_gram53_run0 := by decide +kernel

private theorem box19941_27_gram53_run : box19941_27_gram51_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_27_gram53_run0 :=
  box19941_27_gram53_run0_eq

def box19941_27_gram53 : Tree 12 := .close 1 0xb031
private theorem box19941_27_gram53_checked : box19941_27_gram53.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram51_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram53_run (by decide +kernel)

def box19941_27_gram51 : Tree 12 := .split 5 0x21303210215321303210 1 11 (62116941193960) box19941_27_gram52 box19941_27_gram53
private theorem box19941_27_gram51_checked : box19941_27_gram51.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram50_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram51_run box19941_27_gram51_left_eq box19941_27_gram51_right_eq box19941_27_gram52_checked box19941_27_gram53_checked

private def box19941_27_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram50_right.bind (run row19941Orientation.signs 5 0x21303210215321303210))).map Grid.toRows)
private def box19941_27_gram54_run0 : Option (Grid 12) := box19941_27_gram54_run0Rows.map Grid.ofRows
private theorem box19941_27_gram54_run0_eq : (box19941_27_gram50_right.bind (run row19941Orientation.signs 5 0x21303210215321303210)) = box19941_27_gram54_run0 := by decide +kernel

private theorem box19941_27_gram54_run : box19941_27_gram50_right.bind (run row19941Orientation.signs 5 0x21303210215321303210) = box19941_27_gram54_run0 :=
  box19941_27_gram54_run0_eq

private def box19941_27_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram54_run0 0 0 1 11 (62116941193960) false).map Grid.toRows)
private def box19941_27_gram54_left : Option (Grid 12) := box19941_27_gram54_leftRows.map Grid.ofRows
private theorem box19941_27_gram54_left_eq : splitChild? row19941Orientation.signs box19941_27_gram54_run0 0 0 1 11 (62116941193960) false = box19941_27_gram54_left := by decide +kernel

private def box19941_27_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram54_run0 0 0 1 11 (62116941193960) true).map Grid.toRows)
private def box19941_27_gram54_right : Option (Grid 12) := box19941_27_gram54_rightRows.map Grid.ofRows
private theorem box19941_27_gram54_right_eq : splitChild? row19941Orientation.signs box19941_27_gram54_run0 0 0 1 11 (62116941193960) true = box19941_27_gram54_right := by decide +kernel

private def box19941_27_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram54_left.bind (run row19941Orientation.signs 12 0x3120215353623210215353626532213063203210215353b1))).map Grid.toRows)
private def box19941_27_gram55_run0 : Option (Grid 12) := box19941_27_gram55_run0Rows.map Grid.ofRows
private theorem box19941_27_gram55_run0_eq : (box19941_27_gram54_left.bind (run row19941Orientation.signs 12 0x3120215353623210215353626532213063203210215353b1)) = box19941_27_gram55_run0 := by decide +kernel

private theorem box19941_27_gram55_run : box19941_27_gram54_left.bind (run row19941Orientation.signs 12 0x3120215353623210215353626532213063203210215353b1) = box19941_27_gram55_run0 :=
  box19941_27_gram55_run0_eq

def box19941_27_gram55 : Tree 12 := .close 12 0x3120215353623210215353626532213063203210215353b1
private theorem box19941_27_gram55_checked : box19941_27_gram55.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram54_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram55_run (by decide +kernel)

private def box19941_27_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram54_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_27_gram56_run0 : Option (Grid 12) := box19941_27_gram56_run0Rows.map Grid.ofRows
private theorem box19941_27_gram56_run0_eq : (box19941_27_gram54_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_27_gram56_run0 := by decide +kernel

private theorem box19941_27_gram56_run : box19941_27_gram54_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_27_gram56_run0 :=
  box19941_27_gram56_run0_eq

def box19941_27_gram56 : Tree 12 := .close 1 0xb031
private theorem box19941_27_gram56_checked : box19941_27_gram56.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram54_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram56_run (by decide +kernel)

def box19941_27_gram54 : Tree 12 := .split 5 0x21303210215321303210 1 11 (62116941193960) box19941_27_gram55 box19941_27_gram56
private theorem box19941_27_gram54_checked : box19941_27_gram54.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram50_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram54_run box19941_27_gram54_left_eq box19941_27_gram54_right_eq box19941_27_gram55_checked box19941_27_gram56_checked

def box19941_27_gram50 : Tree 12 := .split 2 0x215353b1 4 11 (50821322375375) box19941_27_gram51 box19941_27_gram54
theorem box19941_27_gram50_checked : box19941_27_gram50.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram49_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram50_run box19941_27_gram50_left_eq box19941_27_gram50_right_eq box19941_27_gram51_checked box19941_27_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
