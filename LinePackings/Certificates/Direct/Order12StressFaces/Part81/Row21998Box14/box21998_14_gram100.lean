module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row21998Box14.Bounds

/-! # Gram checks for row 21998 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box21998_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram99_left.bind (run row21998Orientation.signs 20 0x21535321219032102153928153212190321021859281913090832153325185318521918021808130))).map Grid.toRows)
private def box21998_14_gram100_run0 : Option (Grid 12) := box21998_14_gram100_run0Rows.map Grid.ofRows
private theorem box21998_14_gram100_run0_eq : (box21998_14_gram99_left.bind (run row21998Orientation.signs 20 0x21535321219032102153928153212190321021859281913090832153325185318521918021808130)) = box21998_14_gram100_run0 := by decide +kernel

private theorem box21998_14_gram100_run : box21998_14_gram99_left.bind (run row21998Orientation.signs 20 0x21535321219032102153928153212190321021859281913090832153325185318521918021808130) = box21998_14_gram100_run0 :=
  box21998_14_gram100_run0_eq

private def box21998_14_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram100_run0 0 0 2 8 (137735418752395) false).map Grid.toRows)
private def box21998_14_gram100_left : Option (Grid 12) := box21998_14_gram100_leftRows.map Grid.ofRows
private theorem box21998_14_gram100_left_eq : splitChild? row21998Orientation.signs box21998_14_gram100_run0 0 0 2 8 (137735418752395) false = box21998_14_gram100_left := by decide +kernel

private def box21998_14_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram100_run0 0 0 2 8 (137735418752395) true).map Grid.toRows)
private def box21998_14_gram100_right : Option (Grid 12) := box21998_14_gram100_rightRows.map Grid.ofRows
private theorem box21998_14_gram100_right_eq : splitChild? row21998Orientation.signs box21998_14_gram100_run0 0 0 2 8 (137735418752395) true = box21998_14_gram100_right := by decide +kernel

private def box21998_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram100_left.bind (run row21998Orientation.signs 2 0x21533210))).map Grid.toRows)
private def box21998_14_gram101_run0 : Option (Grid 12) := box21998_14_gram101_run0Rows.map Grid.ofRows
private theorem box21998_14_gram101_run0_eq : (box21998_14_gram100_left.bind (run row21998Orientation.signs 2 0x21533210)) = box21998_14_gram101_run0 := by decide +kernel

private theorem box21998_14_gram101_run : box21998_14_gram100_left.bind (run row21998Orientation.signs 2 0x21533210) = box21998_14_gram101_run0 :=
  box21998_14_gram101_run0_eq

private def box21998_14_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram101_run0 0 0 0 8 (176214689946537) false).map Grid.toRows)
private def box21998_14_gram101_left : Option (Grid 12) := box21998_14_gram101_leftRows.map Grid.ofRows
private theorem box21998_14_gram101_left_eq : splitChild? row21998Orientation.signs box21998_14_gram101_run0 0 0 0 8 (176214689946537) false = box21998_14_gram101_left := by decide +kernel

private def box21998_14_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21998Orientation.signs box21998_14_gram101_run0 0 0 0 8 (176214689946537) true).map Grid.toRows)
private def box21998_14_gram101_right : Option (Grid 12) := box21998_14_gram101_rightRows.map Grid.ofRows
private theorem box21998_14_gram101_right_eq : splitChild? row21998Orientation.signs box21998_14_gram101_run0 0 0 0 8 (176214689946537) true = box21998_14_gram101_right := by decide +kernel

private def box21998_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram101_left.bind (run row21998Orientation.signs 5 0x85318521218081308120))).map Grid.toRows)
private def box21998_14_gram102_run0 : Option (Grid 12) := box21998_14_gram102_run0Rows.map Grid.ofRows
private theorem box21998_14_gram102_run0_eq : (box21998_14_gram101_left.bind (run row21998Orientation.signs 5 0x85318521218081308120)) = box21998_14_gram102_run0 := by decide +kernel

private theorem box21998_14_gram102_run : box21998_14_gram101_left.bind (run row21998Orientation.signs 5 0x85318521218081308120) = box21998_14_gram102_run0 :=
  box21998_14_gram102_run0_eq

def box21998_14_gram102 : Tree 12 := .close 5 0x85318521218081308120
private theorem box21998_14_gram102_checked : box21998_14_gram102.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram101_left = true :=
  Tree.checkToFrom_close_eq box21998_14_gram102_run (by decide +kernel)

private def box21998_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram101_right.bind (run row21998Orientation.signs 11 0x83218120218585318120321021858531852121808130))).map Grid.toRows)
private def box21998_14_gram103_run0 : Option (Grid 12) := box21998_14_gram103_run0Rows.map Grid.ofRows
private theorem box21998_14_gram103_run0_eq : (box21998_14_gram101_right.bind (run row21998Orientation.signs 11 0x83218120218585318120321021858531852121808130)) = box21998_14_gram103_run0 := by decide +kernel

private theorem box21998_14_gram103_run : box21998_14_gram101_right.bind (run row21998Orientation.signs 11 0x83218120218585318120321021858531852121808130) = box21998_14_gram103_run0 :=
  box21998_14_gram103_run0_eq

def box21998_14_gram103 : Tree 12 := .close 11 0x83218120218585318120321021858531852121808130
private theorem box21998_14_gram103_checked : box21998_14_gram103.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram101_right = true :=
  Tree.checkToFrom_close_eq box21998_14_gram103_run (by decide +kernel)

def box21998_14_gram101 : Tree 12 := .split 2 0x21533210 0 8 (176214689946537) box21998_14_gram102 box21998_14_gram103
private theorem box21998_14_gram101_checked : box21998_14_gram101.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram100_left = true :=
  Tree.checkToFrom_split_eq box21998_14_gram101_run box21998_14_gram101_left_eq box21998_14_gram101_right_eq box21998_14_gram102_checked box21998_14_gram103_checked

private def box21998_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21998_14_gram100_right.bind (run row21998Orientation.signs 9 0x853253813281825132518531852121808120))).map Grid.toRows)
private def box21998_14_gram104_run0 : Option (Grid 12) := box21998_14_gram104_run0Rows.map Grid.ofRows
private theorem box21998_14_gram104_run0_eq : (box21998_14_gram100_right.bind (run row21998Orientation.signs 9 0x853253813281825132518531852121808120)) = box21998_14_gram104_run0 := by decide +kernel

private theorem box21998_14_gram104_run : box21998_14_gram100_right.bind (run row21998Orientation.signs 9 0x853253813281825132518531852121808120) = box21998_14_gram104_run0 :=
  box21998_14_gram104_run0_eq

def box21998_14_gram104 : Tree 12 := .close 9 0x853253813281825132518531852121808120
private theorem box21998_14_gram104_checked : box21998_14_gram104.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram100_right = true :=
  Tree.checkToFrom_close_eq box21998_14_gram104_run (by decide +kernel)

def box21998_14_gram100 : Tree 12 := .split 20 0x21535321219032102153928153212190321021859281913090832153325185318521918021808130 2 8 (137735418752395) box21998_14_gram101 box21998_14_gram104
theorem box21998_14_gram100_checked : box21998_14_gram100.checkToFrom row21998Orientation.signs (fun _ => false) box21998_14_gram99_left = true :=
  Tree.checkToFrom_split_eq box21998_14_gram100_run box21998_14_gram100_left_eq box21998_14_gram100_right_eq box21998_14_gram101_checked box21998_14_gram104_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
