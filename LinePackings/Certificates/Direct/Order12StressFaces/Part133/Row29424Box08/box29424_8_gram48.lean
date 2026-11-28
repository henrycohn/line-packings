module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box08.Bounds

/-! # Gram checks for row 29424 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box29424_8_gram48_run : box29424_8_gram12_right.bind (run row29424Orientation.signs 0 0x0) = box29424_8_gram12_right :=
  run_from_zero row29424Orientation.signs 0 box29424_8_gram12_right

private def box29424_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram12_right 0 0 0 8 (164989643171471) false).map Grid.toRows)
private def box29424_8_gram48_left : Option (Grid 12) := box29424_8_gram48_leftRows.map Grid.ofRows
private theorem box29424_8_gram48_left_eq : splitChild? row29424Orientation.signs box29424_8_gram12_right 0 0 0 8 (164989643171471) false = box29424_8_gram48_left := by decide +kernel

private def box29424_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram12_right 0 0 0 8 (164989643171471) true).map Grid.toRows)
private def box29424_8_gram48_right : Option (Grid 12) := box29424_8_gram48_rightRows.map Grid.ofRows
private theorem box29424_8_gram48_right_eq : splitChild? row29424Orientation.signs box29424_8_gram12_right 0 0 0 8 (164989643171471) true = box29424_8_gram48_right := by decide +kernel

private theorem box29424_8_gram49_run : box29424_8_gram48_left.bind (run row29424Orientation.signs 0 0x0) = box29424_8_gram48_left :=
  run_from_zero row29424Orientation.signs 0 box29424_8_gram48_left

private def box29424_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram48_left 0 0 2 4 (-62285743832671) false).map Grid.toRows)
private def box29424_8_gram49_left : Option (Grid 12) := box29424_8_gram49_leftRows.map Grid.ofRows
private theorem box29424_8_gram49_left_eq : splitChild? row29424Orientation.signs box29424_8_gram48_left 0 0 2 4 (-62285743832671) false = box29424_8_gram49_left := by decide +kernel

private def box29424_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram48_left 0 0 2 4 (-62285743832671) true).map Grid.toRows)
private def box29424_8_gram49_right : Option (Grid 12) := box29424_8_gram49_rightRows.map Grid.ofRows
private theorem box29424_8_gram49_right_eq : splitChild? row29424Orientation.signs box29424_8_gram48_left 0 0 2 4 (-62285743832671) true = box29424_8_gram49_right := by decide +kernel

private def box29424_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram49_left.bind (run row29424Orientation.signs 10 0x3120324032412140217471407062604260747642))).map Grid.toRows)
private def box29424_8_gram50_run0 : Option (Grid 12) := box29424_8_gram50_run0Rows.map Grid.ofRows
private theorem box29424_8_gram50_run0_eq : (box29424_8_gram49_left.bind (run row29424Orientation.signs 10 0x3120324032412140217471407062604260747642)) = box29424_8_gram50_run0 := by decide +kernel

private theorem box29424_8_gram50_run : box29424_8_gram49_left.bind (run row29424Orientation.signs 10 0x3120324032412140217471407062604260747642) = box29424_8_gram50_run0 :=
  box29424_8_gram50_run0_eq

def box29424_8_gram50 : Tree 12 := .close 10 0x3120324032412140217471407062604260747642
private theorem box29424_8_gram50_checked : box29424_8_gram50.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram49_left = true :=
  Tree.checkToFrom_close_eq box29424_8_gram50_run (by decide +kernel)

private def box29424_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram49_right.bind (run row29424Orientation.signs 1 0x7642))).map Grid.toRows)
private def box29424_8_gram51_run0 : Option (Grid 12) := box29424_8_gram51_run0Rows.map Grid.ofRows
private theorem box29424_8_gram51_run0_eq : (box29424_8_gram49_right.bind (run row29424Orientation.signs 1 0x7642)) = box29424_8_gram51_run0 := by decide +kernel

private theorem box29424_8_gram51_run : box29424_8_gram49_right.bind (run row29424Orientation.signs 1 0x7642) = box29424_8_gram51_run0 :=
  box29424_8_gram51_run0_eq

def box29424_8_gram51 : Tree 12 := .close 1 0x7642
private theorem box29424_8_gram51_checked : box29424_8_gram51.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram49_right = true :=
  Tree.checkToFrom_close_eq box29424_8_gram51_run (by decide +kernel)

def box29424_8_gram49 : Tree 12 := .split 0 0x0 2 4 (-62285743832671) box29424_8_gram50 box29424_8_gram51
private theorem box29424_8_gram49_checked : box29424_8_gram49.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram48_left = true :=
  Tree.checkToFrom_split_eq box29424_8_gram49_run box29424_8_gram49_left_eq box29424_8_gram49_right_eq box29424_8_gram50_checked box29424_8_gram51_checked

private theorem box29424_8_gram52_run : box29424_8_gram48_right.bind (run row29424Orientation.signs 0 0x0) = box29424_8_gram48_right :=
  run_from_zero row29424Orientation.signs 0 box29424_8_gram48_right

private def box29424_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram48_right 0 0 2 4 (-62285743832671) false).map Grid.toRows)
private def box29424_8_gram52_left : Option (Grid 12) := box29424_8_gram52_leftRows.map Grid.ofRows
private theorem box29424_8_gram52_left_eq : splitChild? row29424Orientation.signs box29424_8_gram48_right 0 0 2 4 (-62285743832671) false = box29424_8_gram52_left := by decide +kernel

private def box29424_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_8_gram48_right 0 0 2 4 (-62285743832671) true).map Grid.toRows)
private def box29424_8_gram52_right : Option (Grid 12) := box29424_8_gram52_rightRows.map Grid.ofRows
private theorem box29424_8_gram52_right_eq : splitChild? row29424Orientation.signs box29424_8_gram48_right 0 0 2 4 (-62285743832671) true = box29424_8_gram52_right := by decide +kernel

private def box29424_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram52_left.bind (run row29424Orientation.signs 10 0x3120324032412140217471407062604260747642))).map Grid.toRows)
private def box29424_8_gram53_run0 : Option (Grid 12) := box29424_8_gram53_run0Rows.map Grid.ofRows
private theorem box29424_8_gram53_run0_eq : (box29424_8_gram52_left.bind (run row29424Orientation.signs 10 0x3120324032412140217471407062604260747642)) = box29424_8_gram53_run0 := by decide +kernel

private theorem box29424_8_gram53_run : box29424_8_gram52_left.bind (run row29424Orientation.signs 10 0x3120324032412140217471407062604260747642) = box29424_8_gram53_run0 :=
  box29424_8_gram53_run0_eq

def box29424_8_gram53 : Tree 12 := .close 10 0x3120324032412140217471407062604260747642
private theorem box29424_8_gram53_checked : box29424_8_gram53.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram52_left = true :=
  Tree.checkToFrom_close_eq box29424_8_gram53_run (by decide +kernel)

private def box29424_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_8_gram52_right.bind (run row29424Orientation.signs 1 0x7642))).map Grid.toRows)
private def box29424_8_gram54_run0 : Option (Grid 12) := box29424_8_gram54_run0Rows.map Grid.ofRows
private theorem box29424_8_gram54_run0_eq : (box29424_8_gram52_right.bind (run row29424Orientation.signs 1 0x7642)) = box29424_8_gram54_run0 := by decide +kernel

private theorem box29424_8_gram54_run : box29424_8_gram52_right.bind (run row29424Orientation.signs 1 0x7642) = box29424_8_gram54_run0 :=
  box29424_8_gram54_run0_eq

def box29424_8_gram54 : Tree 12 := .close 1 0x7642
private theorem box29424_8_gram54_checked : box29424_8_gram54.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram52_right = true :=
  Tree.checkToFrom_close_eq box29424_8_gram54_run (by decide +kernel)

def box29424_8_gram52 : Tree 12 := .split 0 0x0 2 4 (-62285743832671) box29424_8_gram53 box29424_8_gram54
private theorem box29424_8_gram52_checked : box29424_8_gram52.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram48_right = true :=
  Tree.checkToFrom_split_eq box29424_8_gram52_run box29424_8_gram52_left_eq box29424_8_gram52_right_eq box29424_8_gram53_checked box29424_8_gram54_checked

def box29424_8_gram48 : Tree 12 := .split 0 0x0 0 8 (164989643171471) box29424_8_gram49 box29424_8_gram52
theorem box29424_8_gram48_checked : box29424_8_gram48.checkToFrom row29424Orientation.signs (fun _ => false) box29424_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box29424_8_gram48_run box29424_8_gram48_left_eq box29424_8_gram48_right_eq box29424_8_gram49_checked box29424_8_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
