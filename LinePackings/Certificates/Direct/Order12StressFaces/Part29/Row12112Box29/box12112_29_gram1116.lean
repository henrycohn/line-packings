module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box29.Bounds

/-! # Gram checks for row 12112 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_29_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1068_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_29_gram1116_run0 : Option (Grid 12) := box12112_29_gram1116_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1116_run0_eq : (box12112_29_gram1068_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_29_gram1116_run0 := by decide +kernel

private theorem box12112_29_gram1116_run : box12112_29_gram1068_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_29_gram1116_run0 :=
  box12112_29_gram1116_run0_eq

private def box12112_29_gram1116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1116_run0 0 0 2 3 (60965778312486) false).map Grid.toRows)
private def box12112_29_gram1116_left : Option (Grid 12) := box12112_29_gram1116_leftRows.map Grid.ofRows
private theorem box12112_29_gram1116_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1116_run0 0 0 2 3 (60965778312486) false = box12112_29_gram1116_left := by decide +kernel

private def box12112_29_gram1116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1116_run0 0 0 2 3 (60965778312486) true).map Grid.toRows)
private def box12112_29_gram1116_right : Option (Grid 12) := box12112_29_gram1116_rightRows.map Grid.ofRows
private theorem box12112_29_gram1116_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1116_run0 0 0 2 3 (60965778312486) true = box12112_29_gram1116_right := by decide +kernel

private def box12112_29_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1116_left.bind (run row12112Orientation.signs 7 0x6052653265825062862060826032))).map Grid.toRows)
private def box12112_29_gram1117_run0 : Option (Grid 12) := box12112_29_gram1117_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1117_run0_eq : (box12112_29_gram1116_left.bind (run row12112Orientation.signs 7 0x6052653265825062862060826032)) = box12112_29_gram1117_run0 := by decide +kernel

private theorem box12112_29_gram1117_run : box12112_29_gram1116_left.bind (run row12112Orientation.signs 7 0x6052653265825062862060826032) = box12112_29_gram1117_run0 :=
  box12112_29_gram1117_run0_eq

def box12112_29_gram1117 : Tree 12 := .close 7 0x6052653265825062862060826032
private theorem box12112_29_gram1117_checked : box12112_29_gram1117.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1116_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1117_run (by decide +kernel)

private def box12112_29_gram1118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1116_right.bind (run row12112Orientation.signs 9 0x608280628673763063206082613260322130))).map Grid.toRows)
private def box12112_29_gram1118_run0 : Option (Grid 12) := box12112_29_gram1118_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1118_run0_eq : (box12112_29_gram1116_right.bind (run row12112Orientation.signs 9 0x608280628673763063206082613260322130)) = box12112_29_gram1118_run0 := by decide +kernel

private theorem box12112_29_gram1118_run : box12112_29_gram1116_right.bind (run row12112Orientation.signs 9 0x608280628673763063206082613260322130) = box12112_29_gram1118_run0 :=
  box12112_29_gram1118_run0_eq

private def box12112_29_gram1118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1118_run0 0 0 2 8 (-51827411798674) false).map Grid.toRows)
private def box12112_29_gram1118_left : Option (Grid 12) := box12112_29_gram1118_leftRows.map Grid.ofRows
private theorem box12112_29_gram1118_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1118_run0 0 0 2 8 (-51827411798674) false = box12112_29_gram1118_left := by decide +kernel

private def box12112_29_gram1118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1118_run0 0 0 2 8 (-51827411798674) true).map Grid.toRows)
private def box12112_29_gram1118_right : Option (Grid 12) := box12112_29_gram1118_rightRows.map Grid.ofRows
private theorem box12112_29_gram1118_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1118_run0 0 0 2 8 (-51827411798674) true = box12112_29_gram1118_right := by decide +kernel

private def box12112_29_gram1119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1118_left.bind (run row12112Orientation.signs 4 0x8162863281328620))).map Grid.toRows)
private def box12112_29_gram1119_run0 : Option (Grid 12) := box12112_29_gram1119_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1119_run0_eq : (box12112_29_gram1118_left.bind (run row12112Orientation.signs 4 0x8162863281328620)) = box12112_29_gram1119_run0 := by decide +kernel

private theorem box12112_29_gram1119_run : box12112_29_gram1118_left.bind (run row12112Orientation.signs 4 0x8162863281328620) = box12112_29_gram1119_run0 :=
  box12112_29_gram1119_run0_eq

def box12112_29_gram1119 : Tree 12 := .close 4 0x8162863281328620
private theorem box12112_29_gram1119_checked : box12112_29_gram1119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1118_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1119_run (by decide +kernel)

private def box12112_29_gram1120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1118_right.bind (run row12112Orientation.signs 2 0x82608620))).map Grid.toRows)
private def box12112_29_gram1120_run0 : Option (Grid 12) := box12112_29_gram1120_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1120_run0_eq : (box12112_29_gram1118_right.bind (run row12112Orientation.signs 2 0x82608620)) = box12112_29_gram1120_run0 := by decide +kernel

private theorem box12112_29_gram1120_run : box12112_29_gram1118_right.bind (run row12112Orientation.signs 2 0x82608620) = box12112_29_gram1120_run0 :=
  box12112_29_gram1120_run0_eq

def box12112_29_gram1120 : Tree 12 := .close 2 0x82608620
private theorem box12112_29_gram1120_checked : box12112_29_gram1120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1118_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1120_run (by decide +kernel)

def box12112_29_gram1118 : Tree 12 := .split 9 0x608280628673763063206082613260322130 2 8 (-51827411798674) box12112_29_gram1119 box12112_29_gram1120
private theorem box12112_29_gram1118_checked : box12112_29_gram1118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1116_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1118_run box12112_29_gram1118_left_eq box12112_29_gram1118_right_eq box12112_29_gram1119_checked box12112_29_gram1120_checked

def box12112_29_gram1116 : Tree 12 := .split 1 0x6582 2 3 (60965778312486) box12112_29_gram1117 box12112_29_gram1118
theorem box12112_29_gram1116_checked : box12112_29_gram1116.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1068_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1116_run box12112_29_gram1116_left_eq box12112_29_gram1116_right_eq box12112_29_gram1117_checked box12112_29_gram1118_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
