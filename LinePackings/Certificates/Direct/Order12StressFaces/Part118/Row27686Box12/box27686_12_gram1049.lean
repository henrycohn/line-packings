module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1019_right.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_12_gram1049_run0 : Option (Grid 12) := box27686_12_gram1049_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1049_run0_eq : (box27686_12_gram1019_right.bind (run row27686Orientation.signs 1 0x7531)) = box27686_12_gram1049_run0 := by decide +kernel

private theorem box27686_12_gram1049_run : box27686_12_gram1019_right.bind (run row27686Orientation.signs 1 0x7531) = box27686_12_gram1049_run0 :=
  box27686_12_gram1049_run0_eq

private def box27686_12_gram1049_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1049_run0 0 0 1 7 (-89861023753828) false).map Grid.toRows)
private def box27686_12_gram1049_left : Option (Grid 12) := box27686_12_gram1049_leftRows.map Grid.ofRows
private theorem box27686_12_gram1049_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1049_run0 0 0 1 7 (-89861023753828) false = box27686_12_gram1049_left := by decide +kernel

private def box27686_12_gram1049_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1049_run0 0 0 1 7 (-89861023753828) true).map Grid.toRows)
private def box27686_12_gram1049_right : Option (Grid 12) := box27686_12_gram1049_rightRows.map Grid.ofRows
private theorem box27686_12_gram1049_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1049_run0 0 0 1 7 (-89861023753828) true = box27686_12_gram1049_right := by decide +kernel

private def box27686_12_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1049_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_12_gram1050_run0 : Option (Grid 12) := box27686_12_gram1050_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1050_run0_eq : (box27686_12_gram1049_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_12_gram1050_run0 := by decide +kernel

private theorem box27686_12_gram1050_run : box27686_12_gram1049_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_12_gram1050_run0 :=
  box27686_12_gram1050_run0_eq

def box27686_12_gram1050 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_12_gram1050_checked : box27686_12_gram1050.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1049_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1050_run (by decide +kernel)

private def box27686_12_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1049_right.bind (run row27686Orientation.signs 4 0x8073437187317031))).map Grid.toRows)
private def box27686_12_gram1051_run0 : Option (Grid 12) := box27686_12_gram1051_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1051_run0_eq : (box27686_12_gram1049_right.bind (run row27686Orientation.signs 4 0x8073437187317031)) = box27686_12_gram1051_run0 := by decide +kernel

private theorem box27686_12_gram1051_run : box27686_12_gram1049_right.bind (run row27686Orientation.signs 4 0x8073437187317031) = box27686_12_gram1051_run0 :=
  box27686_12_gram1051_run0_eq

private def box27686_12_gram1051_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1051_run0 0 0 1 10 (136392300865726) false).map Grid.toRows)
private def box27686_12_gram1051_left : Option (Grid 12) := box27686_12_gram1051_leftRows.map Grid.ofRows
private theorem box27686_12_gram1051_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1051_run0 0 0 1 10 (136392300865726) false = box27686_12_gram1051_left := by decide +kernel

private def box27686_12_gram1051_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1051_run0 0 0 1 10 (136392300865726) true).map Grid.toRows)
private def box27686_12_gram1051_right : Option (Grid 12) := box27686_12_gram1051_rightRows.map Grid.ofRows
private theorem box27686_12_gram1051_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1051_run0 0 0 1 10 (136392300865726) true = box27686_12_gram1051_right := by decide +kernel

private def box27686_12_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1051_left.bind (run row27686Orientation.signs 11 0x8493a0514031984084935073435184a775a154a1a471))).map Grid.toRows)
private def box27686_12_gram1052_run0 : Option (Grid 12) := box27686_12_gram1052_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1052_run0_eq : (box27686_12_gram1051_left.bind (run row27686Orientation.signs 11 0x8493a0514031984084935073435184a775a154a1a471)) = box27686_12_gram1052_run0 := by decide +kernel

private theorem box27686_12_gram1052_run : box27686_12_gram1051_left.bind (run row27686Orientation.signs 11 0x8493a0514031984084935073435184a775a154a1a471) = box27686_12_gram1052_run0 :=
  box27686_12_gram1052_run0_eq

private def box27686_12_gram1052_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1052_run0 0 0 3 7 (98244370150290) false).map Grid.toRows)
private def box27686_12_gram1052_left : Option (Grid 12) := box27686_12_gram1052_leftRows.map Grid.ofRows
private theorem box27686_12_gram1052_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1052_run0 0 0 3 7 (98244370150290) false = box27686_12_gram1052_left := by decide +kernel

private def box27686_12_gram1052_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1052_run0 0 0 3 7 (98244370150290) true).map Grid.toRows)
private def box27686_12_gram1052_right : Option (Grid 12) := box27686_12_gram1052_rightRows.map Grid.ofRows
private theorem box27686_12_gram1052_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1052_run0 0 0 3 7 (98244370150290) true = box27686_12_gram1052_right := by decide +kernel

private def box27686_12_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1052_left.bind (run row27686Orientation.signs 6 0x984084a0a0738073a3717031))).map Grid.toRows)
private def box27686_12_gram1053_run0 : Option (Grid 12) := box27686_12_gram1053_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1053_run0_eq : (box27686_12_gram1052_left.bind (run row27686Orientation.signs 6 0x984084a0a0738073a3717031)) = box27686_12_gram1053_run0 := by decide +kernel

private theorem box27686_12_gram1053_run : box27686_12_gram1052_left.bind (run row27686Orientation.signs 6 0x984084a0a0738073a3717031) = box27686_12_gram1053_run0 :=
  box27686_12_gram1053_run0_eq

private def box27686_12_gram1053_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1053_run0 0 0 1 7 (-78228204475853) false).map Grid.toRows)
private def box27686_12_gram1053_left : Option (Grid 12) := box27686_12_gram1053_leftRows.map Grid.ofRows
private theorem box27686_12_gram1053_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1053_run0 0 0 1 7 (-78228204475853) false = box27686_12_gram1053_left := by decide +kernel

private def box27686_12_gram1053_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1053_run0 0 0 1 7 (-78228204475853) true).map Grid.toRows)
private def box27686_12_gram1053_right : Option (Grid 12) := box27686_12_gram1053_rightRows.map Grid.ofRows
private theorem box27686_12_gram1053_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1053_run0 0 0 1 7 (-78228204475853) true = box27686_12_gram1053_right := by decide +kernel

private def box27686_12_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1053_left.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_12_gram1054_run0 : Option (Grid 12) := box27686_12_gram1054_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1054_run0_eq : (box27686_12_gram1053_left.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_12_gram1054_run0 := by decide +kernel

private theorem box27686_12_gram1054_run : box27686_12_gram1053_left.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_12_gram1054_run0 :=
  box27686_12_gram1054_run0_eq

def box27686_12_gram1054 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_12_gram1054_checked : box27686_12_gram1054.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1053_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1054_run (by decide +kernel)

private def box27686_12_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1053_right.bind (run row27686Orientation.signs 32 0x9174917397a1a980984090a884a7a08491749783807387a1874184a0a4908490a980a94081939173a08491749783807387a1874187a084a0804384a09840807387a08073403187a384938193a0739143a471a37143717031))).map Grid.toRows)
private def box27686_12_gram1055_run0 : Option (Grid 12) := box27686_12_gram1055_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1055_run0_eq : (box27686_12_gram1053_right.bind (run row27686Orientation.signs 32 0x9174917397a1a980984090a884a7a08491749783807387a1874184a0a4908490a980a94081939173a08491749783807387a1874187a084a0804384a09840807387a08073403187a384938193a0739143a471a37143717031)) = box27686_12_gram1055_run0 := by decide +kernel

private def box27686_12_gram1055_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1055_run0.bind (run row27686Orientation.signs 12 0x9174917397a1a980984090a884a7a08491749783807387a1))).map Grid.toRows)
private def box27686_12_gram1055_run32 : Option (Grid 12) := box27686_12_gram1055_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1055_run32_eq : (box27686_12_gram1055_run0.bind (run row27686Orientation.signs 12 0x9174917397a1a980984090a884a7a08491749783807387a1)) = box27686_12_gram1055_run32 := by decide +kernel

private theorem box27686_12_gram1055_run : box27686_12_gram1053_right.bind (run row27686Orientation.signs 44 0x9174917397a1a980984090a884a7a08491749783807387a1874184a0a4908490a980a94081939173a08491749783807387a1874187a084a0804384a09840807387a08073403187a384938193a0739143a471a37143717031) = box27686_12_gram1055_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x9174917397a1a980984090a884a7a08491749783807387a1874184a0a4908490a980a94081939173a08491749783807387a1874187a084a0804384a09840807387a08073403187a384938193a0739143a471a37143717031 box27686_12_gram1055_run0_eq (box27686_12_gram1055_run32_eq)

def box27686_12_gram1055 : Tree 12 := .close 44 0x9174917397a1a980984090a884a7a08491749783807387a1874184a0a4908490a980a94081939173a08491749783807387a1874187a084a0804384a09840807387a08073403187a384938193a0739143a471a37143717031
private theorem box27686_12_gram1055_checked : box27686_12_gram1055.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1053_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1055_run (by decide +kernel)

def box27686_12_gram1053 : Tree 12 := .split 6 0x984084a0a0738073a3717031 1 7 (-78228204475853) box27686_12_gram1054 box27686_12_gram1055
private theorem box27686_12_gram1053_checked : box27686_12_gram1053.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1052_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1053_run box27686_12_gram1053_left_eq box27686_12_gram1053_right_eq box27686_12_gram1054_checked box27686_12_gram1055_checked

private def box27686_12_gram1056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1052_right.bind (run row27686Orientation.signs 4 0xa751753171a57531))).map Grid.toRows)
private def box27686_12_gram1056_run0 : Option (Grid 12) := box27686_12_gram1056_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1056_run0_eq : (box27686_12_gram1052_right.bind (run row27686Orientation.signs 4 0xa751753171a57531)) = box27686_12_gram1056_run0 := by decide +kernel

private theorem box27686_12_gram1056_run : box27686_12_gram1052_right.bind (run row27686Orientation.signs 4 0xa751753171a57531) = box27686_12_gram1056_run0 :=
  box27686_12_gram1056_run0_eq

def box27686_12_gram1056 : Tree 12 := .close 4 0xa751753171a57531
private theorem box27686_12_gram1056_checked : box27686_12_gram1056.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1052_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1056_run (by decide +kernel)

def box27686_12_gram1052 : Tree 12 := .split 11 0x8493a0514031984084935073435184a775a154a1a471 3 7 (98244370150290) box27686_12_gram1053 box27686_12_gram1056
private theorem box27686_12_gram1052_checked : box27686_12_gram1052.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1051_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1052_run box27686_12_gram1052_left_eq box27686_12_gram1052_right_eq box27686_12_gram1053_checked box27686_12_gram1056_checked

private def box27686_12_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1051_right.bind (run row27686Orientation.signs 5 0x71a5753171a5753171a5))).map Grid.toRows)
private def box27686_12_gram1057_run0 : Option (Grid 12) := box27686_12_gram1057_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1057_run0_eq : (box27686_12_gram1051_right.bind (run row27686Orientation.signs 5 0x71a5753171a5753171a5)) = box27686_12_gram1057_run0 := by decide +kernel

private theorem box27686_12_gram1057_run : box27686_12_gram1051_right.bind (run row27686Orientation.signs 5 0x71a5753171a5753171a5) = box27686_12_gram1057_run0 :=
  box27686_12_gram1057_run0_eq

def box27686_12_gram1057 : Tree 12 := .close 5 0x71a5753171a5753171a5
private theorem box27686_12_gram1057_checked : box27686_12_gram1057.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1051_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1057_run (by decide +kernel)

def box27686_12_gram1051 : Tree 12 := .split 4 0x8073437187317031 1 10 (136392300865726) box27686_12_gram1052 box27686_12_gram1057
private theorem box27686_12_gram1051_checked : box27686_12_gram1051.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1049_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1051_run box27686_12_gram1051_left_eq box27686_12_gram1051_right_eq box27686_12_gram1052_checked box27686_12_gram1057_checked

def box27686_12_gram1049 : Tree 12 := .split 1 0x7531 1 7 (-89861023753828) box27686_12_gram1050 box27686_12_gram1051
theorem box27686_12_gram1049_checked : box27686_12_gram1049.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1019_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1049_run box27686_12_gram1049_left_eq box27686_12_gram1049_right_eq box27686_12_gram1050_checked box27686_12_gram1051_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
