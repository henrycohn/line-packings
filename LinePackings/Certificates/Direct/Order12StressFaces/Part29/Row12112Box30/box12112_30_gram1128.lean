module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box30.Bounds

/-! # Gram checks for row 12112 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_30_gram1128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1070_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_30_gram1128_run0 : Option (Grid 12) := box12112_30_gram1128_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1128_run0_eq : (box12112_30_gram1070_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_30_gram1128_run0 := by decide +kernel

private theorem box12112_30_gram1128_run : box12112_30_gram1070_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_30_gram1128_run0 :=
  box12112_30_gram1128_run0_eq

private def box12112_30_gram1128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1128_run0 0 0 2 3 (61446522637750) false).map Grid.toRows)
private def box12112_30_gram1128_left : Option (Grid 12) := box12112_30_gram1128_leftRows.map Grid.ofRows
private theorem box12112_30_gram1128_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1128_run0 0 0 2 3 (61446522637750) false = box12112_30_gram1128_left := by decide +kernel

private def box12112_30_gram1128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1128_run0 0 0 2 3 (61446522637750) true).map Grid.toRows)
private def box12112_30_gram1128_right : Option (Grid 12) := box12112_30_gram1128_rightRows.map Grid.ofRows
private theorem box12112_30_gram1128_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1128_run0 0 0 2 3 (61446522637750) true = box12112_30_gram1128_right := by decide +kernel

private def box12112_30_gram1129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1128_left.bind (run row12112Orientation.signs 7 0x6052653265825062862060826032))).map Grid.toRows)
private def box12112_30_gram1129_run0 : Option (Grid 12) := box12112_30_gram1129_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1129_run0_eq : (box12112_30_gram1128_left.bind (run row12112Orientation.signs 7 0x6052653265825062862060826032)) = box12112_30_gram1129_run0 := by decide +kernel

private theorem box12112_30_gram1129_run : box12112_30_gram1128_left.bind (run row12112Orientation.signs 7 0x6052653265825062862060826032) = box12112_30_gram1129_run0 :=
  box12112_30_gram1129_run0_eq

def box12112_30_gram1129 : Tree 12 := .close 7 0x6052653265825062862060826032
private theorem box12112_30_gram1129_checked : box12112_30_gram1129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1128_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1129_run (by decide +kernel)

private def box12112_30_gram1130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1128_right.bind (run row12112Orientation.signs 3 0x608260322130))).map Grid.toRows)
private def box12112_30_gram1130_run0 : Option (Grid 12) := box12112_30_gram1130_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1130_run0_eq : (box12112_30_gram1128_right.bind (run row12112Orientation.signs 3 0x608260322130)) = box12112_30_gram1130_run0 := by decide +kernel

private theorem box12112_30_gram1130_run : box12112_30_gram1128_right.bind (run row12112Orientation.signs 3 0x608260322130) = box12112_30_gram1130_run0 :=
  box12112_30_gram1130_run0_eq

private def box12112_30_gram1130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1130_run0 0 0 3 6 (91284459607238) false).map Grid.toRows)
private def box12112_30_gram1130_left : Option (Grid 12) := box12112_30_gram1130_leftRows.map Grid.ofRows
private theorem box12112_30_gram1130_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1130_run0 0 0 3 6 (91284459607238) false = box12112_30_gram1130_left := by decide +kernel

private def box12112_30_gram1130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1130_run0 0 0 3 6 (91284459607238) true).map Grid.toRows)
private def box12112_30_gram1130_right : Option (Grid 12) := box12112_30_gram1130_rightRows.map Grid.ofRows
private theorem box12112_30_gram1130_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1130_run0 0 0 3 6 (91284459607238) true = box12112_30_gram1130_right := by decide +kernel

private def box12112_30_gram1131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1130_left.bind (run row12112Orientation.signs 4 0x2183816386326130))).map Grid.toRows)
private def box12112_30_gram1131_run0 : Option (Grid 12) := box12112_30_gram1131_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1131_run0_eq : (box12112_30_gram1130_left.bind (run row12112Orientation.signs 4 0x2183816386326130)) = box12112_30_gram1131_run0 := by decide +kernel

private theorem box12112_30_gram1131_run : box12112_30_gram1130_left.bind (run row12112Orientation.signs 4 0x2183816386326130) = box12112_30_gram1131_run0 :=
  box12112_30_gram1131_run0_eq

def box12112_30_gram1131 : Tree 12 := .close 4 0x2183816386326130
private theorem box12112_30_gram1131_checked : box12112_30_gram1131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1130_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1131_run (by decide +kernel)

private def box12112_30_gram1132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1130_right.bind (run row12112Orientation.signs 4 0x2183816261328630))).map Grid.toRows)
private def box12112_30_gram1132_run0 : Option (Grid 12) := box12112_30_gram1132_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1132_run0_eq : (box12112_30_gram1130_right.bind (run row12112Orientation.signs 4 0x2183816261328630)) = box12112_30_gram1132_run0 := by decide +kernel

private theorem box12112_30_gram1132_run : box12112_30_gram1130_right.bind (run row12112Orientation.signs 4 0x2183816261328630) = box12112_30_gram1132_run0 :=
  box12112_30_gram1132_run0_eq

def box12112_30_gram1132 : Tree 12 := .close 4 0x2183816261328630
private theorem box12112_30_gram1132_checked : box12112_30_gram1132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1130_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1132_run (by decide +kernel)

def box12112_30_gram1130 : Tree 12 := .split 3 0x608260322130 3 6 (91284459607238) box12112_30_gram1131 box12112_30_gram1132
private theorem box12112_30_gram1130_checked : box12112_30_gram1130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1128_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1130_run box12112_30_gram1130_left_eq box12112_30_gram1130_right_eq box12112_30_gram1131_checked box12112_30_gram1132_checked

def box12112_30_gram1128 : Tree 12 := .split 1 0x6582 2 3 (61446522637750) box12112_30_gram1129 box12112_30_gram1130
theorem box12112_30_gram1128_checked : box12112_30_gram1128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1070_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1128_run box12112_30_gram1128_left_eq box12112_30_gram1128_right_eq box12112_30_gram1129_checked box12112_30_gram1130_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
