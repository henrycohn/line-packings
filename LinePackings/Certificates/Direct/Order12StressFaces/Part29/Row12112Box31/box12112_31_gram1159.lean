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
private theorem box12112_31_gram1159_run : box12112_31_gram1041_right.bind (run row12112Orientation.signs 0 0x0) = box12112_31_gram1041_right :=
  run_from_zero row12112Orientation.signs 0 box12112_31_gram1041_right

private def box12112_31_gram1159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1041_right 0 0 2 3 (61927691329151) false).map Grid.toRows)
private def box12112_31_gram1159_left : Option (Grid 12) := box12112_31_gram1159_leftRows.map Grid.ofRows
private theorem box12112_31_gram1159_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1041_right 0 0 2 3 (61927691329151) false = box12112_31_gram1159_left := by decide +kernel

private def box12112_31_gram1159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1041_right 0 0 2 3 (61927691329151) true).map Grid.toRows)
private def box12112_31_gram1159_right : Option (Grid 12) := box12112_31_gram1159_rightRows.map Grid.ofRows
private theorem box12112_31_gram1159_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1041_right 0 0 2 3 (61927691329151) true = box12112_31_gram1159_right := by decide +kernel

private def box12112_31_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1159_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_31_gram1160_run0 : Option (Grid 12) := box12112_31_gram1160_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1160_run0_eq : (box12112_31_gram1159_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_31_gram1160_run0 := by decide +kernel

private theorem box12112_31_gram1160_run : box12112_31_gram1159_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_31_gram1160_run0 :=
  box12112_31_gram1160_run0_eq

def box12112_31_gram1160 : Tree 12 := .close 3 0x865286326532
private theorem box12112_31_gram1160_checked : box12112_31_gram1160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1159_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1160_run (by decide +kernel)

private def box12112_31_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1159_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_31_gram1161_run0 : Option (Grid 12) := box12112_31_gram1161_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1161_run0_eq : (box12112_31_gram1159_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_31_gram1161_run0 := by decide +kernel

private theorem box12112_31_gram1161_run : box12112_31_gram1159_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_31_gram1161_run0 :=
  box12112_31_gram1161_run0_eq

private def box12112_31_gram1161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1161_run0 0 0 3 6 (45669403654382) false).map Grid.toRows)
private def box12112_31_gram1161_left : Option (Grid 12) := box12112_31_gram1161_leftRows.map Grid.ofRows
private theorem box12112_31_gram1161_left_eq : splitChild? row12112Orientation.signs box12112_31_gram1161_run0 0 0 3 6 (45669403654382) false = box12112_31_gram1161_left := by decide +kernel

private def box12112_31_gram1161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_31_gram1161_run0 0 0 3 6 (45669403654382) true).map Grid.toRows)
private def box12112_31_gram1161_right : Option (Grid 12) := box12112_31_gram1161_rightRows.map Grid.ofRows
private theorem box12112_31_gram1161_right_eq : splitChild? row12112Orientation.signs box12112_31_gram1161_run0 0 0 3 6 (45669403654382) true = box12112_31_gram1161_right := by decide +kernel

private def box12112_31_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1161_left.bind (run row12112Orientation.signs 16 0x50a9958665828632328686738263638286737632728372637683826386526532))).map Grid.toRows)
private def box12112_31_gram1162_run0 : Option (Grid 12) := box12112_31_gram1162_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1162_run0_eq : (box12112_31_gram1161_left.bind (run row12112Orientation.signs 16 0x50a9958665828632328686738263638286737632728372637683826386526532)) = box12112_31_gram1162_run0 := by decide +kernel

private theorem box12112_31_gram1162_run : box12112_31_gram1161_left.bind (run row12112Orientation.signs 16 0x50a9958665828632328686738263638286737632728372637683826386526532) = box12112_31_gram1162_run0 :=
  box12112_31_gram1162_run0_eq

def box12112_31_gram1162 : Tree 12 := .close 16 0x50a9958665828632328686738263638286737632728372637683826386526532
private theorem box12112_31_gram1162_checked : box12112_31_gram1162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1161_left = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1162_run (by decide +kernel)

private def box12112_31_gram1163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_31_gram1161_right.bind (run row12112Orientation.signs 9 0x218381638253536261306582608286326032))).map Grid.toRows)
private def box12112_31_gram1163_run0 : Option (Grid 12) := box12112_31_gram1163_run0Rows.map Grid.ofRows
private theorem box12112_31_gram1163_run0_eq : (box12112_31_gram1161_right.bind (run row12112Orientation.signs 9 0x218381638253536261306582608286326032)) = box12112_31_gram1163_run0 := by decide +kernel

private theorem box12112_31_gram1163_run : box12112_31_gram1161_right.bind (run row12112Orientation.signs 9 0x218381638253536261306582608286326032) = box12112_31_gram1163_run0 :=
  box12112_31_gram1163_run0_eq

def box12112_31_gram1163 : Tree 12 := .close 9 0x218381638253536261306582608286326032
private theorem box12112_31_gram1163_checked : box12112_31_gram1163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1161_right = true :=
  Tree.checkToFrom_close_eq box12112_31_gram1163_run (by decide +kernel)

def box12112_31_gram1161 : Tree 12 := .split 1 0x2130 3 6 (45669403654382) box12112_31_gram1162 box12112_31_gram1163
private theorem box12112_31_gram1161_checked : box12112_31_gram1161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1159_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1161_run box12112_31_gram1161_left_eq box12112_31_gram1161_right_eq box12112_31_gram1162_checked box12112_31_gram1163_checked

def box12112_31_gram1159 : Tree 12 := .split 0 0x0 2 3 (61927691329151) box12112_31_gram1160 box12112_31_gram1161
theorem box12112_31_gram1159_checked : box12112_31_gram1159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_31_gram1041_right = true :=
  Tree.checkToFrom_split_eq box12112_31_gram1159_run box12112_31_gram1159_left_eq box12112_31_gram1159_right_eq box12112_31_gram1160_checked box12112_31_gram1161_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
