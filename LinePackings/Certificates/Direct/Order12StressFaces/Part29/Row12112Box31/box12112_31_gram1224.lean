module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box31.Bounds

/-! # Gram checks for row 12112 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_31_gram1224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1164_right.bind (run row12112Orientation.signs 1 0x6582))).map Grid.toRows)
private def box12112_31_gram1224_run0 : Option (Grid 12) := box12112_31_gram1224_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1224_run0_eq : (box12112_31_gram1164_right.bind (run row12112Orientation.signs 1 0x6582)) = box12112_31_gram1224_run0 := by decide +kernel

private theorem box12112_31_gram1224_run : box12112_31_gram1164_right.bind (run row12112Orientation.signs 1 0x6582) = box12112_31_gram1224_run0 :=
  box12112_31_gram1224_run0_eq

private def box12112_31_gram1224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1224_run0 0 0 2 3 (61927691329151) false).map Grid.toRows)
private def box12112_31_gram1224_left : Option (Grid 12) := box12112_31_gram1224_leftRows.map Grid.ofRows
private theorem box12112_31_gram1224_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1224_run0 0 0 2 3 (61927691329151) false = box12112_31_gram1224_left := by decide +kernel

private def box12112_31_gram1224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1224_run0 0 0 2 3 (61927691329151) true).map Grid.toRows)
private def box12112_31_gram1224_right : Option (Grid 12) := box12112_31_gram1224_rightRows.map Grid.ofRows
private theorem box12112_31_gram1224_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1224_run0 0 0 2 3 (61927691329151) true = box12112_31_gram1224_right := by decide +kernel

private def box12112_31_gram1225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1224_left.bind (run row12112Orientation.signs 7 0x6052653265825062862060826032))).map Grid.toRows)
private def box12112_31_gram1225_run0 : Option (Grid 12) := box12112_31_gram1225_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1225_run0_eq : (box12112_31_gram1224_left.bind (run row12112Orientation.signs 7 0x6052653265825062862060826032)) = box12112_31_gram1225_run0 := by decide +kernel

private theorem box12112_31_gram1225_run : box12112_31_gram1224_left.bind (run row12112Orientation.signs 7 0x6052653265825062862060826032) = box12112_31_gram1225_run0 :=
  box12112_31_gram1225_run0_eq

def box12112_31_gram1225 : Tree 12 := .close 7 0x6052653265825062862060826032
private theorem box12112_31_gram1225_checked : box12112_31_gram1225.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1224_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1225_run (by decide +kernel)

private def box12112_31_gram1226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1224_right.bind (run row12112Orientation.signs 3 0x608260322130))).map Grid.toRows)
private def box12112_31_gram1226_run0 : Option (Grid 12) := box12112_31_gram1226_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1226_run0_eq : (box12112_31_gram1224_right.bind (run row12112Orientation.signs 3 0x608260322130)) = box12112_31_gram1226_run0 := by decide +kernel

private theorem box12112_31_gram1226_run : box12112_31_gram1224_right.bind (run row12112Orientation.signs 3 0x608260322130) = box12112_31_gram1226_run0 :=
  box12112_31_gram1226_run0_eq

private def box12112_31_gram1226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1226_run0 0 0 3 6 (91990787595539) false).map Grid.toRows)
private def box12112_31_gram1226_left : Option (Grid 12) := box12112_31_gram1226_leftRows.map Grid.ofRows
private theorem box12112_31_gram1226_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1226_run0 0 0 3 6 (91990787595539) false = box12112_31_gram1226_left := by decide +kernel

private def box12112_31_gram1226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1226_run0 0 0 3 6 (91990787595539) true).map Grid.toRows)
private def box12112_31_gram1226_right : Option (Grid 12) := box12112_31_gram1226_rightRows.map Grid.ofRows
private theorem box12112_31_gram1226_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1226_run0 0 0 3 6 (91990787595539) true = box12112_31_gram1226_right := by decide +kernel

private def box12112_31_gram1227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1226_left.bind (run row12112Orientation.signs 7 0x8132813021838163806286326130))).map Grid.toRows)
private def box12112_31_gram1227_run0 : Option (Grid 12) := box12112_31_gram1227_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1227_run0_eq : (box12112_31_gram1226_left.bind (run row12112Orientation.signs 7 0x8132813021838163806286326130)) = box12112_31_gram1227_run0 := by decide +kernel

private theorem box12112_31_gram1227_run : box12112_31_gram1226_left.bind (run row12112Orientation.signs 7 0x8132813021838163806286326130) = box12112_31_gram1227_run0 :=
  box12112_31_gram1227_run0_eq

def box12112_31_gram1227 : Tree 12 := .close 7 0x8132813021838163806286326130
private theorem box12112_31_gram1227_checked : box12112_31_gram1227.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1226_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1227_run (by decide +kernel)

private def box12112_31_gram1228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1226_right.bind (run row12112Orientation.signs 4 0x2183816261328630))).map Grid.toRows)
private def box12112_31_gram1228_run0 : Option (Grid 12) := box12112_31_gram1228_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1228_run0_eq : (box12112_31_gram1226_right.bind (run row12112Orientation.signs 4 0x2183816261328630)) = box12112_31_gram1228_run0 := by decide +kernel

private theorem box12112_31_gram1228_run : box12112_31_gram1226_right.bind (run row12112Orientation.signs 4 0x2183816261328630) = box12112_31_gram1228_run0 :=
  box12112_31_gram1228_run0_eq

def box12112_31_gram1228 : Tree 12 := .close 4 0x2183816261328630
private theorem box12112_31_gram1228_checked : box12112_31_gram1228.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1226_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1228_run (by decide +kernel)

def box12112_31_gram1226 : Tree 12 := .split 3 0x608260322130 3 6 (91990787595539) box12112_31_gram1227 box12112_31_gram1228
private theorem box12112_31_gram1226_checked : box12112_31_gram1226.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1224_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1226_run box12112_31_gram1226_left_eq box12112_31_gram1226_right_eq box12112_31_gram1227_checked box12112_31_gram1228_checked

def box12112_31_gram1224 : Tree 12 := .split 1 0x6582 2 3 (61927691329151) box12112_31_gram1225 box12112_31_gram1226
theorem box12112_31_gram1224_checked : box12112_31_gram1224.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1164_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1224_run box12112_31_gram1224_left_eq box12112_31_gram1224_right_eq box12112_31_gram1225_checked box12112_31_gram1226_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
