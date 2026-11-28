module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box13.Bounds

/-! # Gram checks for row 21998 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21998_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram81_left.bind (run row21998Orientation.signs 18 0x215353212190321021859281852121909130218592839083325185318521918021808130))).map Grid.toRows)
private def box21998_13_gram82_run0 : Option (Grid 12) := box21998_13_gram82_run0Rows.map Grid.ofRows
private theorem box21998_13_gram82_run0_eq : (box21998_13_gram81_left.bind (run row21998Orientation.signs 18 0x215353212190321021859281852121909130218592839083325185318521918021808130)) = box21998_13_gram82_run0 := by decide +kernel

private theorem box21998_13_gram82_run : box21998_13_gram81_left.bind (run row21998Orientation.signs 18 0x215353212190321021859281852121909130218592839083325185318521918021808130) = box21998_13_gram82_run0 :=
  box21998_13_gram82_run0_eq

private def box21998_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram82_run0 0 0 2 8 (137480431215640) false).map Grid.toRows)
private def box21998_13_gram82_left : Option (Grid 12) := box21998_13_gram82_leftRows.map Grid.ofRows
private theorem box21998_13_gram82_left_eq : splitChild? row21998Orientation.signs box21998_13_gram82_run0 0 0 2 8 (137480431215640) false = box21998_13_gram82_left := by decide +kernel

private def box21998_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram82_run0 0 0 2 8 (137480431215640) true).map Grid.toRows)
private def box21998_13_gram82_right : Option (Grid 12) := box21998_13_gram82_rightRows.map Grid.ofRows
private theorem box21998_13_gram82_right_eq : splitChild? row21998Orientation.signs box21998_13_gram82_run0 0 0 2 8 (137480431215640) true = box21998_13_gram82_right := by decide +kernel

private theorem box21998_13_gram83_run : box21998_13_gram82_left.bind (run row21998Orientation.signs 0 0x0) = box21998_13_gram82_left :=
  run_from_zero row21998Orientation.signs 0 box21998_13_gram82_left

private def box21998_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram82_left 0 0 0 8 (175720693893040) false).map Grid.toRows)
private def box21998_13_gram83_left : Option (Grid 12) := box21998_13_gram83_leftRows.map Grid.ofRows
private theorem box21998_13_gram83_left_eq : splitChild? row21998Orientation.signs box21998_13_gram82_left 0 0 0 8 (175720693893040) false = box21998_13_gram83_left := by decide +kernel

private def box21998_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_13_gram82_left 0 0 0 8 (175720693893040) true).map Grid.toRows)
private def box21998_13_gram83_right : Option (Grid 12) := box21998_13_gram83_rightRows.map Grid.ofRows
private theorem box21998_13_gram83_right_eq : splitChild? row21998Orientation.signs box21998_13_gram82_left 0 0 0 8 (175720693893040) true = box21998_13_gram83_right := by decide +kernel

private def box21998_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram83_left.bind (run row21998Orientation.signs 5 0x85318521218081308120))).map Grid.toRows)
private def box21998_13_gram84_run0 : Option (Grid 12) := box21998_13_gram84_run0Rows.map Grid.ofRows
private theorem box21998_13_gram84_run0_eq : (box21998_13_gram83_left.bind (run row21998Orientation.signs 5 0x85318521218081308120)) = box21998_13_gram84_run0 := by decide +kernel

private theorem box21998_13_gram84_run : box21998_13_gram83_left.bind (run row21998Orientation.signs 5 0x85318521218081308120) = box21998_13_gram84_run0 :=
  box21998_13_gram84_run0_eq

def box21998_13_gram84 : Tree 12 := .close 5 0x85318521218081308120
private theorem box21998_13_gram84_checked : box21998_13_gram84.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram83_left = true :=
  Tree.checkToFrom_close_eq box21998_13_gram84_run (by decide +kernel)

private def box21998_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram83_right.bind (run row21998Orientation.signs 12 0x821021858132825185318120321021858531852121808130))).map Grid.toRows)
private def box21998_13_gram85_run0 : Option (Grid 12) := box21998_13_gram85_run0Rows.map Grid.ofRows
private theorem box21998_13_gram85_run0_eq : (box21998_13_gram83_right.bind (run row21998Orientation.signs 12 0x821021858132825185318120321021858531852121808130)) = box21998_13_gram85_run0 := by decide +kernel

private theorem box21998_13_gram85_run : box21998_13_gram83_right.bind (run row21998Orientation.signs 12 0x821021858132825185318120321021858531852121808130) = box21998_13_gram85_run0 :=
  box21998_13_gram85_run0_eq

def box21998_13_gram85 : Tree 12 := .close 12 0x821021858132825185318120321021858531852121808130
private theorem box21998_13_gram85_checked : box21998_13_gram85.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram83_right = true :=
  Tree.checkToFrom_close_eq box21998_13_gram85_run (by decide +kernel)

def box21998_13_gram83 : Tree 12 := .split 0 0x0 0 8 (175720693893040) box21998_13_gram84 box21998_13_gram85
private theorem box21998_13_gram83_checked : box21998_13_gram83.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram82_left = true :=
  Tree.checkToFrom_split_eq box21998_13_gram83_run box21998_13_gram83_left_eq box21998_13_gram83_right_eq box21998_13_gram84_checked box21998_13_gram85_checked

private def box21998_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_13_gram82_right.bind (run row21998Orientation.signs 9 0x853253813281825132518531852121808120))).map Grid.toRows)
private def box21998_13_gram86_run0 : Option (Grid 12) := box21998_13_gram86_run0Rows.map Grid.ofRows
private theorem box21998_13_gram86_run0_eq : (box21998_13_gram82_right.bind (run row21998Orientation.signs 9 0x853253813281825132518531852121808120)) = box21998_13_gram86_run0 := by decide +kernel

private theorem box21998_13_gram86_run : box21998_13_gram82_right.bind (run row21998Orientation.signs 9 0x853253813281825132518531852121808120) = box21998_13_gram86_run0 :=
  box21998_13_gram86_run0_eq

def box21998_13_gram86 : Tree 12 := .close 9 0x853253813281825132518531852121808120
private theorem box21998_13_gram86_checked : box21998_13_gram86.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram82_right = true :=
  Tree.checkToFrom_close_eq box21998_13_gram86_run (by decide +kernel)

def box21998_13_gram82 : Tree 12 := .split 18 0x215353212190321021859281852121909130218592839083325185318521918021808130 2 8 (137480431215640) box21998_13_gram83 box21998_13_gram86
theorem box21998_13_gram82_checked : box21998_13_gram82.checkToFrom row21998Orientation.signs (fun _ => false) box21998_13_gram81_left = true :=
  Tree.checkToFrom_split_eq box21998_13_gram82_run box21998_13_gram82_left_eq box21998_13_gram82_right_eq box21998_13_gram83_checked box21998_13_gram86_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
