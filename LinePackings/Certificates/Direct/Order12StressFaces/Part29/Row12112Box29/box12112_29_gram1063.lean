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
private theorem box12112_29_gram1063_run : box12112_29_gram963_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram963_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram963_right

private def box12112_29_gram1063_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram963_right 0 0 2 3 (60965778312486) false).map Grid.toRows)
private def box12112_29_gram1063_left : Option (Grid 12) := box12112_29_gram1063_leftRows.map Grid.ofRows
private theorem box12112_29_gram1063_left_eq : splitChild? row12112Orientation.signs box12112_29_gram963_right 0 0 2 3 (60965778312486) false = box12112_29_gram1063_left := by decide +kernel

private def box12112_29_gram1063_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram963_right 0 0 2 3 (60965778312486) true).map Grid.toRows)
private def box12112_29_gram1063_right : Option (Grid 12) := box12112_29_gram1063_rightRows.map Grid.ofRows
private theorem box12112_29_gram1063_right_eq : splitChild? row12112Orientation.signs box12112_29_gram963_right 0 0 2 3 (60965778312486) true = box12112_29_gram1063_right := by decide +kernel

private def box12112_29_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1063_left.bind (run row12112Orientation.signs 3 0x865286326532))).map Grid.toRows)
private def box12112_29_gram1064_run0 : Option (Grid 12) := box12112_29_gram1064_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1064_run0_eq : (box12112_29_gram1063_left.bind (run row12112Orientation.signs 3 0x865286326532)) = box12112_29_gram1064_run0 := by decide +kernel

private theorem box12112_29_gram1064_run : box12112_29_gram1063_left.bind (run row12112Orientation.signs 3 0x865286326532) = box12112_29_gram1064_run0 :=
  box12112_29_gram1064_run0_eq

def box12112_29_gram1064 : Tree 12 := .close 3 0x865286326532
private theorem box12112_29_gram1064_checked : box12112_29_gram1064.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1063_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1064_run (by decide +kernel)

private theorem box12112_29_gram1065_run : box12112_29_gram1063_right.bind (run row12112Orientation.signs 0 0x0) = box12112_29_gram1063_right :=
  run_from_zero row12112Orientation.signs 0 box12112_29_gram1063_right

private def box12112_29_gram1065_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1063_right 0 0 3 6 (44875049753697) false).map Grid.toRows)
private def box12112_29_gram1065_left : Option (Grid 12) := box12112_29_gram1065_leftRows.map Grid.ofRows
private theorem box12112_29_gram1065_left_eq : splitChild? row12112Orientation.signs box12112_29_gram1063_right 0 0 3 6 (44875049753697) false = box12112_29_gram1065_left := by decide +kernel

private def box12112_29_gram1065_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_29_gram1063_right 0 0 3 6 (44875049753697) true).map Grid.toRows)
private def box12112_29_gram1065_right : Option (Grid 12) := box12112_29_gram1065_rightRows.map Grid.ofRows
private theorem box12112_29_gram1065_right_eq : splitChild? row12112Orientation.signs box12112_29_gram1063_right 0 0 3 6 (44875049753697) true = box12112_29_gram1065_right := by decide +kernel

private def box12112_29_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1065_left.bind (run row12112Orientation.signs 5 0x83628632826386526532))).map Grid.toRows)
private def box12112_29_gram1066_run0 : Option (Grid 12) := box12112_29_gram1066_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1066_run0_eq : (box12112_29_gram1065_left.bind (run row12112Orientation.signs 5 0x83628632826386526532)) = box12112_29_gram1066_run0 := by decide +kernel

private theorem box12112_29_gram1066_run : box12112_29_gram1065_left.bind (run row12112Orientation.signs 5 0x83628632826386526532) = box12112_29_gram1066_run0 :=
  box12112_29_gram1066_run0_eq

def box12112_29_gram1066 : Tree 12 := .close 5 0x83628632826386526532
private theorem box12112_29_gram1066_checked : box12112_29_gram1066.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1065_left = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1066_run (by decide +kernel)

private def box12112_29_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_29_gram1065_right.bind (run row12112Orientation.signs 4 0x8362865286326532))).map Grid.toRows)
private def box12112_29_gram1067_run0 : Option (Grid 12) := box12112_29_gram1067_run0Rows.map Grid.ofRows
private theorem box12112_29_gram1067_run0_eq : (box12112_29_gram1065_right.bind (run row12112Orientation.signs 4 0x8362865286326532)) = box12112_29_gram1067_run0 := by decide +kernel

private theorem box12112_29_gram1067_run : box12112_29_gram1065_right.bind (run row12112Orientation.signs 4 0x8362865286326532) = box12112_29_gram1067_run0 :=
  box12112_29_gram1067_run0_eq

def box12112_29_gram1067 : Tree 12 := .close 4 0x8362865286326532
private theorem box12112_29_gram1067_checked : box12112_29_gram1067.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1065_right = true :=
  Tree.checkToFrom_close_eq box12112_29_gram1067_run (by decide +kernel)

def box12112_29_gram1065 : Tree 12 := .split 0 0x0 3 6 (44875049753697) box12112_29_gram1066 box12112_29_gram1067
private theorem box12112_29_gram1065_checked : box12112_29_gram1065.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram1063_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1065_run box12112_29_gram1065_left_eq box12112_29_gram1065_right_eq box12112_29_gram1066_checked box12112_29_gram1067_checked

def box12112_29_gram1063 : Tree 12 := .split 0 0x0 2 3 (60965778312486) box12112_29_gram1064 box12112_29_gram1065
theorem box12112_29_gram1063_checked : box12112_29_gram1063.checkToFrom row12112Orientation.signs (fun _ => false) box12112_29_gram963_right = true :=
  Tree.checkToFrom_split_eq box12112_29_gram1063_run box12112_29_gram1063_left_eq box12112_29_gram1063_right_eq box12112_29_gram1064_checked box12112_29_gram1065_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
