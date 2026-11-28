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
private theorem box12112_30_gram1065_run : box12112_30_gram965_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram965_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram965_right

private def box12112_30_gram1065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram965_right 0 0 2 3 (61446522637750) false).map Grid.toRows)
private def box12112_30_gram1065_left : Option (Grid 12) := box12112_30_gram1065_leftRows.map Grid.ofRows
private theorem box12112_30_gram1065_left_eq : splitChild? row12112Orientation.signs box12112_30_gram965_right 0 0 2 3 (61446522637750) false = box12112_30_gram1065_left := by decide +kernel

private def box12112_30_gram1065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram965_right 0 0 2 3 (61446522637750) true).map Grid.toRows)
private def box12112_30_gram1065_right : Option (Grid 12) := box12112_30_gram1065_rightRows.map Grid.ofRows
private theorem box12112_30_gram1065_right_eq : splitChild? row12112Orientation.signs box12112_30_gram965_right 0 0 2 3 (61446522637750) true = box12112_30_gram1065_right := by decide +kernel

private def box12112_30_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1065_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_30_gram1066_run0 : Option (Grid 12) := box12112_30_gram1066_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1066_run0_eq : (box12112_30_gram1065_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_30_gram1066_run0 := by decide +kernel

private theorem box12112_30_gram1066_run : box12112_30_gram1065_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_30_gram1066_run0 :=
  box12112_30_gram1066_run0_eq

def box12112_30_gram1066 : Tree 12 := .close 3 0x865286326532
private theorem box12112_30_gram1066_checked : box12112_30_gram1066.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1065_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1066_run (by decide +kernel)

private theorem box12112_30_gram1067_run : box12112_30_gram1065_right.bind (run row12112Orientation.signs 0 0x0) = box12112_30_gram1065_right :=
  run_from_zero row12112Orientation.signs 0 box12112_30_gram1065_right

private def box12112_30_gram1067_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1065_right 0 0 3 6 (45271753705121) false).map Grid.toRows)
private def box12112_30_gram1067_left : Option (Grid 12) := box12112_30_gram1067_leftRows.map Grid.ofRows
private theorem box12112_30_gram1067_left_eq : splitChild? row12112Orientation.signs box12112_30_gram1065_right 0 0 3 6 (45271753705121) false = box12112_30_gram1067_left := by decide +kernel

private def box12112_30_gram1067_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_30_gram1065_right 0 0 3 6 (45271753705121) true).map Grid.toRows)
private def box12112_30_gram1067_right : Option (Grid 12) := box12112_30_gram1067_rightRows.map Grid.ofRows
private theorem box12112_30_gram1067_right_eq : splitChild? row12112Orientation.signs box12112_30_gram1065_right 0 0 3 6 (45271753705121) true = box12112_30_gram1067_right := by decide +kernel

private def box12112_30_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1067_left.bind (run row12112Orientation.signs 8 0x63b77683638286326382826386526532))).map Grid.toRows)
private def box12112_30_gram1068_run0 : Option (Grid 12) := box12112_30_gram1068_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1068_run0_eq : (box12112_30_gram1067_left.bind (run row12112Orientation.signs 8 0x63b77683638286326382826386526532)) = box12112_30_gram1068_run0 := by decide +kernel

private theorem box12112_30_gram1068_run : box12112_30_gram1067_left.bind (run row12112Orientation.signs 8 0x63b77683638286326382826386526532) = box12112_30_gram1068_run0 :=
  box12112_30_gram1068_run0_eq

def box12112_30_gram1068 : Tree 12 := .close 8 0x63b77683638286326382826386526532
private theorem box12112_30_gram1068_checked : box12112_30_gram1068.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1067_left = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1068_run (by decide +kernel)

private def box12112_30_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_30_gram1067_right.bind (run row12112Orientation.signs 4 0x8362865286326532))).map Grid.toRows)
private def box12112_30_gram1069_run0 : Option (Grid 12) := box12112_30_gram1069_run0Rows.map Grid.ofRows
private theorem box12112_30_gram1069_run0_eq : (box12112_30_gram1067_right.bind (run row12112Orientation.signs 4 0x8362865286326532)) = box12112_30_gram1069_run0 := by decide +kernel

private theorem box12112_30_gram1069_run : box12112_30_gram1067_right.bind (run row12112Orientation.signs 4 0x8362865286326532) = box12112_30_gram1069_run0 :=
  box12112_30_gram1069_run0_eq

def box12112_30_gram1069 : Tree 12 := .close 4 0x8362865286326532
private theorem box12112_30_gram1069_checked : box12112_30_gram1069.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1067_right = true :=
  Tree.checkToFrom_close_eq box12112_30_gram1069_run (by decide +kernel)

def box12112_30_gram1067 : Tree 12 := .split 0 0x0 3 6 (45271753705121) box12112_30_gram1068 box12112_30_gram1069
private theorem box12112_30_gram1067_checked : box12112_30_gram1067.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram1065_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1067_run box12112_30_gram1067_left_eq box12112_30_gram1067_right_eq box12112_30_gram1068_checked box12112_30_gram1069_checked

def box12112_30_gram1065 : Tree 12 := .split 0 0x0 2 3 (61446522637750) box12112_30_gram1066 box12112_30_gram1067
theorem box12112_30_gram1065_checked : box12112_30_gram1065.checkToFrom row12112Orientation.signs (fun _ => false) box12112_30_gram965_right = true :=
  Tree.checkToFrom_split_eq box12112_30_gram1065_run box12112_30_gram1065_left_eq box12112_30_gram1065_right_eq box12112_30_gram1066_checked box12112_30_gram1067_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
