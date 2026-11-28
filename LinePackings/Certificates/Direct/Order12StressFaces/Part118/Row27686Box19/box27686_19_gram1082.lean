module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1081_left.bind (run row27686Orientation.signs 6 0x437143519741917354717031))).map Grid.toRows)
private def box27686_19_gram1082_run0 : Option (Grid 12) := box27686_19_gram1082_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1082_run0_eq : (box27686_19_gram1081_left.bind (run row27686Orientation.signs 6 0x437143519741917354717031)) = box27686_19_gram1082_run0 := by decide +kernel

private theorem box27686_19_gram1082_run : box27686_19_gram1081_left.bind (run row27686Orientation.signs 6 0x437143519741917354717031) = box27686_19_gram1082_run0 :=
  box27686_19_gram1082_run0_eq

private def box27686_19_gram1082_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1082_run0 0 0 1 10 (138624396537688) false).map Grid.toRows)
private def box27686_19_gram1082_left : Option (Grid 12) := box27686_19_gram1082_leftRows.map Grid.ofRows
private theorem box27686_19_gram1082_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1082_run0 0 0 1 10 (138624396537688) false = box27686_19_gram1082_left := by decide +kernel

private def box27686_19_gram1082_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1082_run0 0 0 1 10 (138624396537688) true).map Grid.toRows)
private def box27686_19_gram1082_right : Option (Grid 12) := box27686_19_gram1082_rightRows.map Grid.ofRows
private theorem box27686_19_gram1082_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1082_run0 0 0 1 10 (138624396537688) true = box27686_19_gram1082_right := by decide +kernel

private def box27686_19_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1082_left.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471))).map Grid.toRows)
private def box27686_19_gram1083_run0 : Option (Grid 12) := box27686_19_gram1083_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1083_run0_eq : (box27686_19_gram1082_left.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471)) = box27686_19_gram1083_run0 := by decide +kernel

private theorem box27686_19_gram1083_run : box27686_19_gram1082_left.bind (run row27686Orientation.signs 5 0xa051a341507375a1a471) = box27686_19_gram1083_run0 :=
  box27686_19_gram1083_run0_eq

private def box27686_19_gram1083_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1083_run0 0 0 3 7 (29065400273049) false).map Grid.toRows)
private def box27686_19_gram1083_left : Option (Grid 12) := box27686_19_gram1083_leftRows.map Grid.ofRows
private theorem box27686_19_gram1083_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1083_run0 0 0 3 7 (29065400273049) false = box27686_19_gram1083_left := by decide +kernel

private def box27686_19_gram1083_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1083_run0 0 0 3 7 (29065400273049) true).map Grid.toRows)
private def box27686_19_gram1083_right : Option (Grid 12) := box27686_19_gram1083_rightRows.map Grid.ofRows
private theorem box27686_19_gram1083_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1083_run0 0 0 3 7 (29065400273049) true = box27686_19_gram1083_right := by decide +kernel

private theorem box27686_19_gram1084_run : box27686_19_gram1083_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram1083_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram1083_left

private def box27686_19_gram1084_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1083_left 0 0 1 7 (-104195473702613) false).map Grid.toRows)
private def box27686_19_gram1084_left : Option (Grid 12) := box27686_19_gram1084_leftRows.map Grid.ofRows
private theorem box27686_19_gram1084_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1083_left 0 0 1 7 (-104195473702613) false = box27686_19_gram1084_left := by decide +kernel

private def box27686_19_gram1084_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1083_left 0 0 1 7 (-104195473702613) true).map Grid.toRows)
private def box27686_19_gram1084_right : Option (Grid 12) := box27686_19_gram1084_rightRows.map Grid.ofRows
private theorem box27686_19_gram1084_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1083_left 0 0 1 7 (-104195473702613) true = box27686_19_gram1084_right := by decide +kernel

private def box27686_19_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1084_left.bind (run row27686Orientation.signs 28 0xa094a084a983987390738073a341a490a940974084a787a387938493a983a0739871a3414031974087a391739143a471a371437197417031))).map Grid.toRows)
private def box27686_19_gram1085_run0 : Option (Grid 12) := box27686_19_gram1085_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1085_run0_eq : (box27686_19_gram1084_left.bind (run row27686Orientation.signs 28 0xa094a084a983987390738073a341a490a940974084a787a387938493a983a0739871a3414031974087a391739143a471a371437197417031)) = box27686_19_gram1085_run0 := by decide +kernel

private theorem box27686_19_gram1085_run : box27686_19_gram1084_left.bind (run row27686Orientation.signs 28 0xa094a084a983987390738073a341a490a940974084a787a387938493a983a0739871a3414031974087a391739143a471a371437197417031) = box27686_19_gram1085_run0 :=
  box27686_19_gram1085_run0_eq

def box27686_19_gram1085 : Tree 12 := .close 28 0xa094a084a983987390738073a341a490a940974084a787a387938493a983a0739871a3414031974087a391739143a471a371437197417031
private theorem box27686_19_gram1085_checked : box27686_19_gram1085.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1084_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1085_run (by decide +kernel)

private def box27686_19_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1084_right.bind (run row27686Orientation.signs 32 0xa08487a3a9839073a341a4909740a084a98397838073847187a3a341a4908173a0739073a341a490a940974087938493a9839783987390739740981087a3a0738073a341403187a39143a471a371437197417031))).map Grid.toRows)
private def box27686_19_gram1086_run0 : Option (Grid 12) := box27686_19_gram1086_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1086_run0_eq : (box27686_19_gram1084_right.bind (run row27686Orientation.signs 32 0xa08487a3a9839073a341a4909740a084a98397838073847187a3a341a4908173a0739073a341a490a940974087938493a9839783987390739740981087a3a0738073a341403187a39143a471a371437197417031)) = box27686_19_gram1086_run0 := by decide +kernel

private def box27686_19_gram1086_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1086_run0.bind (run row27686Orientation.signs 10 0xa08487a3a9839073a341a4909740a084a9839783))).map Grid.toRows)
private def box27686_19_gram1086_run32 : Option (Grid 12) := box27686_19_gram1086_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1086_run32_eq : (box27686_19_gram1086_run0.bind (run row27686Orientation.signs 10 0xa08487a3a9839073a341a4909740a084a9839783)) = box27686_19_gram1086_run32 := by decide +kernel

private theorem box27686_19_gram1086_run : box27686_19_gram1084_right.bind (run row27686Orientation.signs 42 0xa08487a3a9839073a341a4909740a084a98397838073847187a3a341a4908173a0739073a341a490a940974087938493a9839783987390739740981087a3a0738073a341403187a39143a471a371437197417031) = box27686_19_gram1086_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xa08487a3a9839073a341a4909740a084a98397838073847187a3a341a4908173a0739073a341a490a940974087938493a9839783987390739740981087a3a0738073a341403187a39143a471a371437197417031 box27686_19_gram1086_run0_eq (box27686_19_gram1086_run32_eq)

private def box27686_19_gram1086_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1086_run32 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram1086_left : Option (Grid 12) := box27686_19_gram1086_leftRows.map Grid.ofRows
private theorem box27686_19_gram1086_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1086_run32 0 0 1 10 (127148088925996) false = box27686_19_gram1086_left := by decide +kernel

private def box27686_19_gram1086_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1086_run32 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram1086_right : Option (Grid 12) := box27686_19_gram1086_rightRows.map Grid.ofRows
private theorem box27686_19_gram1086_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1086_run32 0 0 1 10 (127148088925996) true = box27686_19_gram1086_right := by decide +kernel

private def box27686_19_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1086_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371))).map Grid.toRows)
private def box27686_19_gram1087_run0 : Option (Grid 12) := box27686_19_gram1087_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1087_run0_eq : (box27686_19_gram1086_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371)) = box27686_19_gram1087_run0 := by decide +kernel

private theorem box27686_19_gram1087_run : box27686_19_gram1086_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371) = box27686_19_gram1087_run0 :=
  box27686_19_gram1087_run0_eq

def box27686_19_gram1087 : Tree 12 := .close 4 0xa094a983a471a371
private theorem box27686_19_gram1087_checked : box27686_19_gram1087.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1086_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1087_run (by decide +kernel)

private def box27686_19_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1086_right.bind (run row27686Orientation.signs 13 0x40a940a890a4a09490a3a983a0738073a471a051a341a490a940))).map Grid.toRows)
private def box27686_19_gram1088_run0 : Option (Grid 12) := box27686_19_gram1088_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1088_run0_eq : (box27686_19_gram1086_right.bind (run row27686Orientation.signs 13 0x40a940a890a4a09490a3a983a0738073a471a051a341a490a940)) = box27686_19_gram1088_run0 := by decide +kernel

private theorem box27686_19_gram1088_run : box27686_19_gram1086_right.bind (run row27686Orientation.signs 13 0x40a940a890a4a09490a3a983a0738073a471a051a341a490a940) = box27686_19_gram1088_run0 :=
  box27686_19_gram1088_run0_eq

def box27686_19_gram1088 : Tree 12 := .close 13 0x40a940a890a4a09490a3a983a0738073a471a051a341a490a940
private theorem box27686_19_gram1088_checked : box27686_19_gram1088.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1086_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1088_run (by decide +kernel)

def box27686_19_gram1086 : Tree 12 := .split 42 0xa08487a3a9839073a341a4909740a084a98397838073847187a3a341a4908173a0739073a341a490a940974087938493a9839783987390739740981087a3a0738073a341403187a39143a471a371437197417031 1 10 (127148088925996) box27686_19_gram1087 box27686_19_gram1088
private theorem box27686_19_gram1086_checked : box27686_19_gram1086.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1084_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1086_run box27686_19_gram1086_left_eq box27686_19_gram1086_right_eq box27686_19_gram1087_checked box27686_19_gram1088_checked

def box27686_19_gram1084 : Tree 12 := .split 0 0x0 1 7 (-104195473702613) box27686_19_gram1085 box27686_19_gram1086
private theorem box27686_19_gram1084_checked : box27686_19_gram1084.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1083_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1084_run box27686_19_gram1084_left_eq box27686_19_gram1084_right_eq box27686_19_gram1085_checked box27686_19_gram1086_checked

private def box27686_19_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1083_right.bind (run row27686Orientation.signs 7 0x87a3a34197314031917391434371))).map Grid.toRows)
private def box27686_19_gram1089_run0 : Option (Grid 12) := box27686_19_gram1089_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1089_run0_eq : (box27686_19_gram1083_right.bind (run row27686Orientation.signs 7 0x87a3a34197314031917391434371)) = box27686_19_gram1089_run0 := by decide +kernel

private theorem box27686_19_gram1089_run : box27686_19_gram1083_right.bind (run row27686Orientation.signs 7 0x87a3a34197314031917391434371) = box27686_19_gram1089_run0 :=
  box27686_19_gram1089_run0_eq

private def box27686_19_gram1089_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1089_run0 0 0 1 7 (-104195473702613) false).map Grid.toRows)
private def box27686_19_gram1089_left : Option (Grid 12) := box27686_19_gram1089_leftRows.map Grid.ofRows
private theorem box27686_19_gram1089_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1089_run0 0 0 1 7 (-104195473702613) false = box27686_19_gram1089_left := by decide +kernel

private def box27686_19_gram1089_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1089_run0 0 0 1 7 (-104195473702613) true).map Grid.toRows)
private def box27686_19_gram1089_right : Option (Grid 12) := box27686_19_gram1089_rightRows.map Grid.ofRows
private theorem box27686_19_gram1089_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1089_run0 0 0 1 7 (-104195473702613) true = box27686_19_gram1089_right := by decide +kernel

private def box27686_19_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1089_left.bind (run row27686Orientation.signs 14 0xa094a983a0739073a34140319870974087a38073a471a37143717031))).map Grid.toRows)
private def box27686_19_gram1090_run0 : Option (Grid 12) := box27686_19_gram1090_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1090_run0_eq : (box27686_19_gram1089_left.bind (run row27686Orientation.signs 14 0xa094a983a0739073a34140319870974087a38073a471a37143717031)) = box27686_19_gram1090_run0 := by decide +kernel

private theorem box27686_19_gram1090_run : box27686_19_gram1089_left.bind (run row27686Orientation.signs 14 0xa094a983a0739073a34140319870974087a38073a471a37143717031) = box27686_19_gram1090_run0 :=
  box27686_19_gram1090_run0_eq

def box27686_19_gram1090 : Tree 12 := .close 14 0xa094a983a0739073a34140319870974087a38073a471a37143717031
private theorem box27686_19_gram1090_checked : box27686_19_gram1090.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1089_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1090_run (by decide +kernel)

private def box27686_19_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1089_right.bind (run row27686Orientation.signs 32 0x93a8a398a9839873a9409740a387a08487a387939073807384718741a341a490974087a384938193a98397839873a07390739871a3414031974087a39143a471a37143717031))).map Grid.toRows)
private def box27686_19_gram1091_run0 : Option (Grid 12) := box27686_19_gram1091_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1091_run0_eq : (box27686_19_gram1089_right.bind (run row27686Orientation.signs 32 0x93a8a398a9839873a9409740a387a08487a387939073807384718741a341a490974087a384938193a98397839873a07390739871a3414031974087a39143a471a37143717031)) = box27686_19_gram1091_run0 := by decide +kernel

private def box27686_19_gram1091_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1091_run0.bind (run row27686Orientation.signs 3 0x93a8a398a983))).map Grid.toRows)
private def box27686_19_gram1091_run32 : Option (Grid 12) := box27686_19_gram1091_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1091_run32_eq : (box27686_19_gram1091_run0.bind (run row27686Orientation.signs 3 0x93a8a398a983)) = box27686_19_gram1091_run32 := by decide +kernel

private theorem box27686_19_gram1091_run : box27686_19_gram1089_right.bind (run row27686Orientation.signs 35 0x93a8a398a9839873a9409740a387a08487a387939073807384718741a341a490974087a384938193a98397839873a07390739871a3414031974087a39143a471a37143717031) = box27686_19_gram1091_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x93a8a398a9839873a9409740a387a08487a387939073807384718741a341a490974087a384938193a98397839873a07390739871a3414031974087a39143a471a37143717031 box27686_19_gram1091_run0_eq (box27686_19_gram1091_run32_eq)

def box27686_19_gram1091 : Tree 12 := .close 35 0x93a8a398a9839873a9409740a387a08487a387939073807384718741a341a490974087a384938193a98397839873a07390739871a3414031974087a39143a471a37143717031
private theorem box27686_19_gram1091_checked : box27686_19_gram1091.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1089_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1091_run (by decide +kernel)

def box27686_19_gram1089 : Tree 12 := .split 7 0x87a3a34197314031917391434371 1 7 (-104195473702613) box27686_19_gram1090 box27686_19_gram1091
private theorem box27686_19_gram1089_checked : box27686_19_gram1089.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1083_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1089_run box27686_19_gram1089_left_eq box27686_19_gram1089_right_eq box27686_19_gram1090_checked box27686_19_gram1091_checked

def box27686_19_gram1083 : Tree 12 := .split 5 0xa051a341507375a1a471 3 7 (29065400273049) box27686_19_gram1084 box27686_19_gram1089
private theorem box27686_19_gram1083_checked : box27686_19_gram1083.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1082_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1083_run box27686_19_gram1083_left_eq box27686_19_gram1083_right_eq box27686_19_gram1084_checked box27686_19_gram1089_checked

private def box27686_19_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1082_right.bind (run row27686Orientation.signs 3 0x87a1a471a341))).map Grid.toRows)
private def box27686_19_gram1092_run0 : Option (Grid 12) := box27686_19_gram1092_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1092_run0_eq : (box27686_19_gram1082_right.bind (run row27686Orientation.signs 3 0x87a1a471a341)) = box27686_19_gram1092_run0 := by decide +kernel

private theorem box27686_19_gram1092_run : box27686_19_gram1082_right.bind (run row27686Orientation.signs 3 0x87a1a471a341) = box27686_19_gram1092_run0 :=
  box27686_19_gram1092_run0_eq

private def box27686_19_gram1092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1092_run0 0 0 3 7 (29065400273049) false).map Grid.toRows)
private def box27686_19_gram1092_left : Option (Grid 12) := box27686_19_gram1092_leftRows.map Grid.ofRows
private theorem box27686_19_gram1092_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1092_run0 0 0 3 7 (29065400273049) false = box27686_19_gram1092_left := by decide +kernel

private def box27686_19_gram1092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1092_run0 0 0 3 7 (29065400273049) true).map Grid.toRows)
private def box27686_19_gram1092_right : Option (Grid 12) := box27686_19_gram1092_rightRows.map Grid.ofRows
private theorem box27686_19_gram1092_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1092_run0 0 0 3 7 (29065400273049) true = box27686_19_gram1092_right := by decide +kernel

private def box27686_19_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1092_left.bind (run row27686Orientation.signs 2 0x403187a3))).map Grid.toRows)
private def box27686_19_gram1093_run0 : Option (Grid 12) := box27686_19_gram1093_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1093_run0_eq : (box27686_19_gram1092_left.bind (run row27686Orientation.signs 2 0x403187a3)) = box27686_19_gram1093_run0 := by decide +kernel

private theorem box27686_19_gram1093_run : box27686_19_gram1092_left.bind (run row27686Orientation.signs 2 0x403187a3) = box27686_19_gram1093_run0 :=
  box27686_19_gram1093_run0_eq

private def box27686_19_gram1093_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1093_run0 0 0 1 7 (-104195473702613) false).map Grid.toRows)
private def box27686_19_gram1093_left : Option (Grid 12) := box27686_19_gram1093_leftRows.map Grid.ofRows
private theorem box27686_19_gram1093_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1093_run0 0 0 1 7 (-104195473702613) false = box27686_19_gram1093_left := by decide +kernel

private def box27686_19_gram1093_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1093_run0 0 0 1 7 (-104195473702613) true).map Grid.toRows)
private def box27686_19_gram1093_right : Option (Grid 12) := box27686_19_gram1093_rightRows.map Grid.ofRows
private theorem box27686_19_gram1093_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1093_run0 0 0 1 7 (-104195473702613) true = box27686_19_gram1093_right := by decide +kernel

private def box27686_19_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1093_left.bind (run row27686Orientation.signs 19 0x87939840974084a787a3879384939073a341403197409810807350739143a471437197417031))).map Grid.toRows)
private def box27686_19_gram1094_run0 : Option (Grid 12) := box27686_19_gram1094_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1094_run0_eq : (box27686_19_gram1093_left.bind (run row27686Orientation.signs 19 0x87939840974084a787a3879384939073a341403197409810807350739143a471437197417031)) = box27686_19_gram1094_run0 := by decide +kernel

private theorem box27686_19_gram1094_run : box27686_19_gram1093_left.bind (run row27686Orientation.signs 19 0x87939840974084a787a3879384939073a341403197409810807350739143a471437197417031) = box27686_19_gram1094_run0 :=
  box27686_19_gram1094_run0_eq

private def box27686_19_gram1094_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1094_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram1094_left : Option (Grid 12) := box27686_19_gram1094_leftRows.map Grid.ofRows
private theorem box27686_19_gram1094_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1094_run0 0 0 1 10 (150100704149380) false = box27686_19_gram1094_left := by decide +kernel

private def box27686_19_gram1094_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1094_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram1094_right : Option (Grid 12) := box27686_19_gram1094_rightRows.map Grid.ofRows
private theorem box27686_19_gram1094_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1094_run0 0 0 1 10 (150100704149380) true = box27686_19_gram1094_right := by decide +kernel

private def box27686_19_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1094_left.bind (run row27686Orientation.signs 15 0xa09490a3a9839873a073a341a490a940984080a3a983a073a471a051a341))).map Grid.toRows)
private def box27686_19_gram1095_run0 : Option (Grid 12) := box27686_19_gram1095_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1095_run0_eq : (box27686_19_gram1094_left.bind (run row27686Orientation.signs 15 0xa09490a3a9839873a073a341a490a940984080a3a983a073a471a051a341)) = box27686_19_gram1095_run0 := by decide +kernel

private theorem box27686_19_gram1095_run : box27686_19_gram1094_left.bind (run row27686Orientation.signs 15 0xa09490a3a9839873a073a341a490a940984080a3a983a073a471a051a341) = box27686_19_gram1095_run0 :=
  box27686_19_gram1095_run0_eq

def box27686_19_gram1095 : Tree 12 := .close 15 0xa09490a3a9839873a073a341a490a940984080a3a983a073a471a051a341
private theorem box27686_19_gram1095_checked : box27686_19_gram1095.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1094_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1095_run (by decide +kernel)

private def box27686_19_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1094_right.bind (run row27686Orientation.signs 18 0xa27332a0a27332a0a273503132a087a3a2735371a34132a0a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_19_gram1096_run0 : Option (Grid 12) := box27686_19_gram1096_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1096_run0_eq : (box27686_19_gram1094_right.bind (run row27686Orientation.signs 18 0xa27332a0a27332a0a273503132a087a3a2735371a34132a0a273a07375a1a471a051a341)) = box27686_19_gram1096_run0 := by decide +kernel

private theorem box27686_19_gram1096_run : box27686_19_gram1094_right.bind (run row27686Orientation.signs 18 0xa27332a0a27332a0a273503132a087a3a2735371a34132a0a273a07375a1a471a051a341) = box27686_19_gram1096_run0 :=
  box27686_19_gram1096_run0_eq

private def box27686_19_gram1096_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1096_run0 0 0 3 7 (23118172208556) false).map Grid.toRows)
private def box27686_19_gram1096_left : Option (Grid 12) := box27686_19_gram1096_leftRows.map Grid.ofRows
private theorem box27686_19_gram1096_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1096_run0 0 0 3 7 (23118172208556) false = box27686_19_gram1096_left := by decide +kernel

private def box27686_19_gram1096_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1096_run0 0 0 3 7 (23118172208556) true).map Grid.toRows)
private def box27686_19_gram1096_right : Option (Grid 12) := box27686_19_gram1096_rightRows.map Grid.ofRows
private theorem box27686_19_gram1096_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1096_run0 0 0 3 7 (23118172208556) true = box27686_19_gram1096_right := by decide +kernel

private def box27686_19_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1096_left.bind (run row27686Orientation.signs 28 0x7052753252b6b2a3b573a2735273ba81b781b7a8b398b198b1938193ba8398739173a341327097409140b39887a387939873907343717031))).map Grid.toRows)
private def box27686_19_gram1097_run0 : Option (Grid 12) := box27686_19_gram1097_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1097_run0_eq : (box27686_19_gram1096_left.bind (run row27686Orientation.signs 28 0x7052753252b6b2a3b573a2735273ba81b781b7a8b398b198b1938193ba8398739173a341327097409140b39887a387939873907343717031)) = box27686_19_gram1097_run0 := by decide +kernel

private theorem box27686_19_gram1097_run : box27686_19_gram1096_left.bind (run row27686Orientation.signs 28 0x7052753252b6b2a3b573a2735273ba81b781b7a8b398b198b1938193ba8398739173a341327097409140b39887a387939873907343717031) = box27686_19_gram1097_run0 :=
  box27686_19_gram1097_run0_eq

def box27686_19_gram1097 : Tree 12 := .close 28 0x7052753252b6b2a3b573a2735273ba81b781b7a8b398b198b1938193ba8398739173a341327097409140b39887a387939873907343717031
private theorem box27686_19_gram1097_checked : box27686_19_gram1097.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1096_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1097_run (by decide +kernel)

private def box27686_19_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1096_right.bind (run row27686Orientation.signs 32 0x21b6b1a561a5a675ba65b2a3b573a62132a0b3a9b7a861a587a375a38793ba83a983b783a2732173a341a62132a0a9409740b39861a5a67575a387939873a2732173a073907353714371703132a0))).map Grid.toRows)
private def box27686_19_gram1098_run0 : Option (Grid 12) := box27686_19_gram1098_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1098_run0_eq : (box27686_19_gram1096_right.bind (run row27686Orientation.signs 32 0x21b6b1a561a5a675ba65b2a3b573a62132a0b3a9b7a861a587a375a38793ba83a983b783a2732173a341a62132a0a9409740b39861a5a67575a387939873a2732173a073907353714371703132a0)) = box27686_19_gram1098_run0 := by decide +kernel

private def box27686_19_gram1098_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1098_run0.bind (run row27686Orientation.signs 7 0x21b6b1a561a5a675ba65b2a3b573))).map Grid.toRows)
private def box27686_19_gram1098_run32 : Option (Grid 12) := box27686_19_gram1098_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1098_run32_eq : (box27686_19_gram1098_run0.bind (run row27686Orientation.signs 7 0x21b6b1a561a5a675ba65b2a3b573)) = box27686_19_gram1098_run32 := by decide +kernel

private theorem box27686_19_gram1098_run : box27686_19_gram1096_right.bind (run row27686Orientation.signs 39 0x21b6b1a561a5a675ba65b2a3b573a62132a0b3a9b7a861a587a375a38793ba83a983b783a2732173a341a62132a0a9409740b39861a5a67575a387939873a2732173a073907353714371703132a0) = box27686_19_gram1098_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x21b6b1a561a5a675ba65b2a3b573a62132a0b3a9b7a861a587a375a38793ba83a983b783a2732173a341a62132a0a9409740b39861a5a67575a387939873a2732173a073907353714371703132a0 box27686_19_gram1098_run0_eq (box27686_19_gram1098_run32_eq)

def box27686_19_gram1098 : Tree 12 := .close 39 0x21b6b1a561a5a675ba65b2a3b573a62132a0b3a9b7a861a587a375a38793ba83a983b783a2732173a341a62132a0a9409740b39861a5a67575a387939873a2732173a073907353714371703132a0
private theorem box27686_19_gram1098_checked : box27686_19_gram1098.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1096_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1098_run (by decide +kernel)

def box27686_19_gram1096 : Tree 12 := .split 18 0xa27332a0a27332a0a273503132a087a3a2735371a34132a0a273a07375a1a471a051a341 3 7 (23118172208556) box27686_19_gram1097 box27686_19_gram1098
private theorem box27686_19_gram1096_checked : box27686_19_gram1096.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1094_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1096_run box27686_19_gram1096_left_eq box27686_19_gram1096_right_eq box27686_19_gram1097_checked box27686_19_gram1098_checked

def box27686_19_gram1094 : Tree 12 := .split 19 0x87939840974084a787a3879384939073a341403197409810807350739143a471437197417031 1 10 (150100704149380) box27686_19_gram1095 box27686_19_gram1096
private theorem box27686_19_gram1094_checked : box27686_19_gram1094.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1093_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1094_run box27686_19_gram1094_left_eq box27686_19_gram1094_right_eq box27686_19_gram1095_checked box27686_19_gram1096_checked

private def box27686_19_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1093_right.bind (run row27686Orientation.signs 23 0x984084a787938493907380739840974084a787a38493a34140313270981080735073914387a1a471437197417031))).map Grid.toRows)
private def box27686_19_gram1099_run0 : Option (Grid 12) := box27686_19_gram1099_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1099_run0_eq : (box27686_19_gram1093_right.bind (run row27686Orientation.signs 23 0x984084a787938493907380739840974084a787a38493a34140313270981080735073914387a1a471437197417031)) = box27686_19_gram1099_run0 := by decide +kernel

private theorem box27686_19_gram1099_run : box27686_19_gram1093_right.bind (run row27686Orientation.signs 23 0x984084a787938493907380739840974084a787a38493a34140313270981080735073914387a1a471437197417031) = box27686_19_gram1099_run0 :=
  box27686_19_gram1099_run0_eq

private def box27686_19_gram1099_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1099_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram1099_left : Option (Grid 12) := box27686_19_gram1099_leftRows.map Grid.ofRows
private theorem box27686_19_gram1099_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1099_run0 0 0 1 10 (150100704149380) false = box27686_19_gram1099_left := by decide +kernel

private def box27686_19_gram1099_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1099_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram1099_right : Option (Grid 12) := box27686_19_gram1099_rightRows.map Grid.ofRows
private theorem box27686_19_gram1099_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1099_run0 0 0 1 10 (150100704149380) true = box27686_19_gram1099_right := by decide +kernel

private def box27686_19_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1099_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b781b3a9b7a8b198b2658793b1938193ba83b573a94097409140b3a9b39890a3b7839873a0515031a940b79497a387a390a38793a9839873a27352735371a341a940974087a3a07375a1a471a371a051a341))).map Grid.toRows)
private def box27686_19_gram1100_run0 : Option (Grid 12) := box27686_19_gram1100_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1100_run0_eq : (box27686_19_gram1099_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573ba32b781b3a9b7a8b198b2658793b1938193ba83b573a94097409140b3a9b39890a3b7839873a0515031a940b79497a387a390a38793a9839873a27352735371a341a940974087a3a07375a1a471a371a051a341)) = box27686_19_gram1100_run0 := by decide +kernel

private def box27686_19_gram1100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1100_run0.bind (run row27686Orientation.signs 13 0x52b6b2a3b573ba32b781b3a9b7a8b198b2658793b1938193ba83))).map Grid.toRows)
private def box27686_19_gram1100_run32 : Option (Grid 12) := box27686_19_gram1100_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1100_run32_eq : (box27686_19_gram1100_run0.bind (run row27686Orientation.signs 13 0x52b6b2a3b573ba32b781b3a9b7a8b198b2658793b1938193ba83)) = box27686_19_gram1100_run32 := by decide +kernel

private theorem box27686_19_gram1100_run : box27686_19_gram1099_left.bind (run row27686Orientation.signs 45 0x52b6b2a3b573ba32b781b3a9b7a8b198b2658793b1938193ba83b573a94097409140b3a9b39890a3b7839873a0515031a940b79497a387a390a38793a9839873a27352735371a341a940974087a3a07375a1a471a371a051a341) = box27686_19_gram1100_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x52b6b2a3b573ba32b781b3a9b7a8b198b2658793b1938193ba83b573a94097409140b3a9b39890a3b7839873a0515031a940b79497a387a390a38793a9839873a27352735371a341a940974087a3a07375a1a471a371a051a341 box27686_19_gram1100_run0_eq (box27686_19_gram1100_run32_eq)

def box27686_19_gram1100 : Tree 12 := .close 45 0x52b6b2a3b573ba32b781b3a9b7a8b198b2658793b1938193ba83b573a94097409140b3a9b39890a3b7839873a0515031a940b79497a387a390a38793a9839873a27352735371a341a940974087a3a07375a1a471a371a051a341
private theorem box27686_19_gram1100_checked : box27686_19_gram1100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1099_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1100_run (by decide +kernel)

private def box27686_19_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1099_right.bind (run row27686Orientation.signs 6 0x5371a34161a5a67575a1a471))).map Grid.toRows)
private def box27686_19_gram1101_run0 : Option (Grid 12) := box27686_19_gram1101_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1101_run0_eq : (box27686_19_gram1099_right.bind (run row27686Orientation.signs 6 0x5371a34161a5a67575a1a471)) = box27686_19_gram1101_run0 := by decide +kernel

private theorem box27686_19_gram1101_run : box27686_19_gram1099_right.bind (run row27686Orientation.signs 6 0x5371a34161a5a67575a1a471) = box27686_19_gram1101_run0 :=
  box27686_19_gram1101_run0_eq

private def box27686_19_gram1101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1101_run0 0 0 3 7 (23118172208556) false).map Grid.toRows)
private def box27686_19_gram1101_left : Option (Grid 12) := box27686_19_gram1101_leftRows.map Grid.ofRows
private theorem box27686_19_gram1101_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1101_run0 0 0 3 7 (23118172208556) false = box27686_19_gram1101_left := by decide +kernel

private def box27686_19_gram1101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1101_run0 0 0 3 7 (23118172208556) true).map Grid.toRows)
private def box27686_19_gram1101_right : Option (Grid 12) := box27686_19_gram1101_rightRows.map Grid.ofRows
private theorem box27686_19_gram1101_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1101_run0 0 0 3 7 (23118172208556) true = box27686_19_gram1101_right := by decide +kernel

private def box27686_19_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1101_left.bind (run row27686Orientation.signs 29 0x86b996b898b6967186217621974061a590a3819398738273917376a2a621a9409740914061a5a653635287a3a27352732173a073637232707031))).map Grid.toRows)
private def box27686_19_gram1102_run0 : Option (Grid 12) := box27686_19_gram1102_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1102_run0_eq : (box27686_19_gram1101_left.bind (run row27686Orientation.signs 29 0x86b996b898b6967186217621974061a590a3819398738273917376a2a621a9409740914061a5a653635287a3a27352732173a073637232707031)) = box27686_19_gram1102_run0 := by decide +kernel

private theorem box27686_19_gram1102_run : box27686_19_gram1101_left.bind (run row27686Orientation.signs 29 0x86b996b898b6967186217621974061a590a3819398738273917376a2a621a9409740914061a5a653635287a3a27352732173a073637232707031) = box27686_19_gram1102_run0 :=
  box27686_19_gram1102_run0_eq

def box27686_19_gram1102 : Tree 12 := .close 29 0x86b996b898b6967186217621974061a590a3819398738273917376a2a621a9409740914061a5a653635287a3a27352732173a073637232707031
private theorem box27686_19_gram1102_checked : box27686_19_gram1102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1101_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1102_run (by decide +kernel)

private def box27686_19_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1101_right.bind (run row27686Orientation.signs 32 0x816286919671826186b996b861a5819398739673917376a29671a621862163219740914061a5819398738273907376a2a6219740914061a587a3a27321734031a6213270a273217363726371437170313270))).map Grid.toRows)
private def box27686_19_gram1103_run0 : Option (Grid 12) := box27686_19_gram1103_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1103_run0_eq : (box27686_19_gram1101_right.bind (run row27686Orientation.signs 32 0x816286919671826186b996b861a5819398739673917376a29671a621862163219740914061a5819398738273907376a2a6219740914061a587a3a27321734031a6213270a273217363726371437170313270)) = box27686_19_gram1103_run0 := by decide +kernel

private def box27686_19_gram1103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1103_run0.bind (run row27686Orientation.signs 9 0x816286919671826186b996b861a581939873))).map Grid.toRows)
private def box27686_19_gram1103_run32 : Option (Grid 12) := box27686_19_gram1103_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1103_run32_eq : (box27686_19_gram1103_run0.bind (run row27686Orientation.signs 9 0x816286919671826186b996b861a581939873)) = box27686_19_gram1103_run32 := by decide +kernel

private theorem box27686_19_gram1103_run : box27686_19_gram1101_right.bind (run row27686Orientation.signs 41 0x816286919671826186b996b861a5819398739673917376a29671a621862163219740914061a5819398738273907376a2a6219740914061a587a3a27321734031a6213270a273217363726371437170313270) = box27686_19_gram1103_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x816286919671826186b996b861a5819398739673917376a29671a621862163219740914061a5819398738273907376a2a6219740914061a587a3a27321734031a6213270a273217363726371437170313270 box27686_19_gram1103_run0_eq (box27686_19_gram1103_run32_eq)

def box27686_19_gram1103 : Tree 12 := .close 41 0x816286919671826186b996b861a5819398739673917376a29671a621862163219740914061a5819398738273907376a2a6219740914061a587a3a27321734031a6213270a273217363726371437170313270
private theorem box27686_19_gram1103_checked : box27686_19_gram1103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1101_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1103_run (by decide +kernel)

def box27686_19_gram1101 : Tree 12 := .split 6 0x5371a34161a5a67575a1a471 3 7 (23118172208556) box27686_19_gram1102 box27686_19_gram1103
private theorem box27686_19_gram1101_checked : box27686_19_gram1101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1099_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1101_run box27686_19_gram1101_left_eq box27686_19_gram1101_right_eq box27686_19_gram1102_checked box27686_19_gram1103_checked

def box27686_19_gram1099 : Tree 12 := .split 23 0x984084a787938493907380739840974084a787a38493a34140313270981080735073914387a1a471437197417031 1 10 (150100704149380) box27686_19_gram1100 box27686_19_gram1101
private theorem box27686_19_gram1099_checked : box27686_19_gram1099.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1093_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1099_run box27686_19_gram1099_left_eq box27686_19_gram1099_right_eq box27686_19_gram1100_checked box27686_19_gram1101_checked

def box27686_19_gram1093 : Tree 12 := .split 2 0x403187a3 1 7 (-104195473702613) box27686_19_gram1094 box27686_19_gram1099
private theorem box27686_19_gram1093_checked : box27686_19_gram1093.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1092_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1093_run box27686_19_gram1093_left_eq box27686_19_gram1093_right_eq box27686_19_gram1094_checked box27686_19_gram1099_checked

private def box27686_19_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1092_right.bind (run row27686Orientation.signs 3 0x87a3a3414031))).map Grid.toRows)
private def box27686_19_gram1104_run0 : Option (Grid 12) := box27686_19_gram1104_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1104_run0_eq : (box27686_19_gram1092_right.bind (run row27686Orientation.signs 3 0x87a3a3414031)) = box27686_19_gram1104_run0 := by decide +kernel

private theorem box27686_19_gram1104_run : box27686_19_gram1092_right.bind (run row27686Orientation.signs 3 0x87a3a3414031) = box27686_19_gram1104_run0 :=
  box27686_19_gram1104_run0_eq

private def box27686_19_gram1104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1104_run0 0 0 1 7 (-104195473702613) false).map Grid.toRows)
private def box27686_19_gram1104_left : Option (Grid 12) := box27686_19_gram1104_leftRows.map Grid.ofRows
private theorem box27686_19_gram1104_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1104_run0 0 0 1 7 (-104195473702613) false = box27686_19_gram1104_left := by decide +kernel

private def box27686_19_gram1104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1104_run0 0 0 1 7 (-104195473702613) true).map Grid.toRows)
private def box27686_19_gram1104_right : Option (Grid 12) := box27686_19_gram1104_rightRows.map Grid.ofRows
private theorem box27686_19_gram1104_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1104_run0 0 0 1 7 (-104195473702613) true = box27686_19_gram1104_right := by decide +kernel

private def box27686_19_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1104_left.bind (run row27686Orientation.signs 16 0xb78390739840974084a787938493403197409810807350739143a47143717031))).map Grid.toRows)
private def box27686_19_gram1105_run0 : Option (Grid 12) := box27686_19_gram1105_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1105_run0_eq : (box27686_19_gram1104_left.bind (run row27686Orientation.signs 16 0xb78390739840974084a787938493403197409810807350739143a47143717031)) = box27686_19_gram1105_run0 := by decide +kernel

private theorem box27686_19_gram1105_run : box27686_19_gram1104_left.bind (run row27686Orientation.signs 16 0xb78390739840974084a787938493403197409810807350739143a47143717031) = box27686_19_gram1105_run0 :=
  box27686_19_gram1105_run0_eq

private def box27686_19_gram1105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1105_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram1105_left : Option (Grid 12) := box27686_19_gram1105_leftRows.map Grid.ofRows
private theorem box27686_19_gram1105_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1105_run0 0 0 1 10 (150100704149380) false = box27686_19_gram1105_left := by decide +kernel

private def box27686_19_gram1105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1105_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram1105_right : Option (Grid 12) := box27686_19_gram1105_rightRows.map Grid.ofRows
private theorem box27686_19_gram1105_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1105_run0 0 0 1 10 (150100704149380) true = box27686_19_gram1105_right := by decide +kernel

private def box27686_19_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1105_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a051a341))).map Grid.toRows)
private def box27686_19_gram1106_run0 : Option (Grid 12) := box27686_19_gram1106_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1106_run0_eq : (box27686_19_gram1105_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a051a341)) = box27686_19_gram1106_run0 := by decide +kernel

private theorem box27686_19_gram1106_run : box27686_19_gram1105_left.bind (run row27686Orientation.signs 6 0xa094a983a073a471a051a341) = box27686_19_gram1106_run0 :=
  box27686_19_gram1106_run0_eq

def box27686_19_gram1106 : Tree 12 := .close 6 0xa094a983a073a471a051a341
private theorem box27686_19_gram1106_checked : box27686_19_gram1106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1105_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1106_run (by decide +kernel)

private def box27686_19_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1105_right.bind (run row27686Orientation.signs 22 0x52b6b2a3b573a2735273537132a0b3a9b398b794a9839873a273a3413270a94087a375a3a073a471a051a341))).map Grid.toRows)
private def box27686_19_gram1107_run0 : Option (Grid 12) := box27686_19_gram1107_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1107_run0_eq : (box27686_19_gram1105_right.bind (run row27686Orientation.signs 22 0x52b6b2a3b573a2735273537132a0b3a9b398b794a9839873a273a3413270a94087a375a3a073a471a051a341)) = box27686_19_gram1107_run0 := by decide +kernel

private theorem box27686_19_gram1107_run : box27686_19_gram1105_right.bind (run row27686Orientation.signs 22 0x52b6b2a3b573a2735273537132a0b3a9b398b794a9839873a273a3413270a94087a375a3a073a471a051a341) = box27686_19_gram1107_run0 :=
  box27686_19_gram1107_run0_eq

def box27686_19_gram1107 : Tree 12 := .close 22 0x52b6b2a3b573a2735273537132a0b3a9b398b794a9839873a273a3413270a94087a375a3a073a471a051a341
private theorem box27686_19_gram1107_checked : box27686_19_gram1107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1105_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1107_run (by decide +kernel)

def box27686_19_gram1105 : Tree 12 := .split 16 0xb78390739840974084a787938493403197409810807350739143a47143717031 1 10 (150100704149380) box27686_19_gram1106 box27686_19_gram1107
private theorem box27686_19_gram1105_checked : box27686_19_gram1105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1104_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1105_run box27686_19_gram1105_left_eq box27686_19_gram1105_right_eq box27686_19_gram1106_checked box27686_19_gram1107_checked

private def box27686_19_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1104_right.bind (run row27686Orientation.signs 16 0x984084a787a384939273a34140313270984084a7849380735073a47143717031))).map Grid.toRows)
private def box27686_19_gram1108_run0 : Option (Grid 12) := box27686_19_gram1108_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1108_run0_eq : (box27686_19_gram1104_right.bind (run row27686Orientation.signs 16 0x984084a787a384939273a34140313270984084a7849380735073a47143717031)) = box27686_19_gram1108_run0 := by decide +kernel

private theorem box27686_19_gram1108_run : box27686_19_gram1104_right.bind (run row27686Orientation.signs 16 0x984084a787a384939273a34140313270984084a7849380735073a47143717031) = box27686_19_gram1108_run0 :=
  box27686_19_gram1108_run0_eq

private def box27686_19_gram1108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1108_run0 0 0 1 10 (150100704149380) false).map Grid.toRows)
private def box27686_19_gram1108_left : Option (Grid 12) := box27686_19_gram1108_leftRows.map Grid.ofRows
private theorem box27686_19_gram1108_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1108_run0 0 0 1 10 (150100704149380) false = box27686_19_gram1108_left := by decide +kernel

private def box27686_19_gram1108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1108_run0 0 0 1 10 (150100704149380) true).map Grid.toRows)
private def box27686_19_gram1108_right : Option (Grid 12) := box27686_19_gram1108_rightRows.map Grid.ofRows
private theorem box27686_19_gram1108_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1108_run0 0 0 1 10 (150100704149380) true = box27686_19_gram1108_right := by decide +kernel

private def box27686_19_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1108_left.bind (run row27686Orientation.signs 24 0x52b6b2a3ba83b5735273b792b398b79498a397a392a3a9839873a273a34192a0a940974087a3a07375a1a471a051a341))).map Grid.toRows)
private def box27686_19_gram1109_run0 : Option (Grid 12) := box27686_19_gram1109_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1109_run0_eq : (box27686_19_gram1108_left.bind (run row27686Orientation.signs 24 0x52b6b2a3ba83b5735273b792b398b79498a397a392a3a9839873a273a34192a0a940974087a3a07375a1a471a051a341)) = box27686_19_gram1109_run0 := by decide +kernel

private theorem box27686_19_gram1109_run : box27686_19_gram1108_left.bind (run row27686Orientation.signs 24 0x52b6b2a3ba83b5735273b792b398b79498a397a392a3a9839873a273a34192a0a940974087a3a07375a1a471a051a341) = box27686_19_gram1109_run0 :=
  box27686_19_gram1109_run0_eq

def box27686_19_gram1109 : Tree 12 := .close 24 0x52b6b2a3ba83b5735273b792b398b79498a397a392a3a9839873a273a34192a0a940974087a3a07375a1a471a051a341
private theorem box27686_19_gram1109_checked : box27686_19_gram1109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1108_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1109_run (by decide +kernel)

private def box27686_19_gram1110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1108_right.bind (run row27686Orientation.signs 32 0x98b6967186217621974086b996b861a590a3827321739671a651a6218621762132a0a94061a5819398738273917376a2a6219740914061a590a38793a2732173a62132a0a940974061a5a67587a3a2732173a073a34132a0a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_19_gram1110_run0 : Option (Grid 12) := box27686_19_gram1110_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1110_run0_eq : (box27686_19_gram1108_right.bind (run row27686Orientation.signs 32 0x98b6967186217621974086b996b861a590a3827321739671a651a6218621762132a0a94061a5819398738273917376a2a6219740914061a590a38793a2732173a62132a0a940974061a5a67587a3a2732173a073a34132a0a273a07375a1a471a051a341)) = box27686_19_gram1110_run0 := by decide +kernel

private def box27686_19_gram1110_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1110_run0.bind (run row27686Orientation.signs 18 0x98b6967186217621974086b996b861a590a3827321739671a651a6218621762132a0a940))).map Grid.toRows)
private def box27686_19_gram1110_run32 : Option (Grid 12) := box27686_19_gram1110_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1110_run32_eq : (box27686_19_gram1110_run0.bind (run row27686Orientation.signs 18 0x98b6967186217621974086b996b861a590a3827321739671a651a6218621762132a0a940)) = box27686_19_gram1110_run32 := by decide +kernel

private theorem box27686_19_gram1110_run : box27686_19_gram1108_right.bind (run row27686Orientation.signs 50 0x98b6967186217621974086b996b861a590a3827321739671a651a6218621762132a0a94061a5819398738273917376a2a6219740914061a590a38793a2732173a62132a0a940974061a5a67587a3a2732173a073a34132a0a273a07375a1a471a051a341) = box27686_19_gram1110_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x98b6967186217621974086b996b861a590a3827321739671a651a6218621762132a0a94061a5819398738273917376a2a6219740914061a590a38793a2732173a62132a0a940974061a5a67587a3a2732173a073a34132a0a273a07375a1a471a051a341 box27686_19_gram1110_run0_eq (box27686_19_gram1110_run32_eq)

def box27686_19_gram1110 : Tree 12 := .close 50 0x98b6967186217621974086b996b861a590a3827321739671a651a6218621762132a0a94061a5819398738273917376a2a6219740914061a590a38793a2732173a62132a0a940974061a5a67587a3a2732173a073a34132a0a273a07375a1a471a051a341
private theorem box27686_19_gram1110_checked : box27686_19_gram1110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1108_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1110_run (by decide +kernel)

def box27686_19_gram1108 : Tree 12 := .split 16 0x984084a787a384939273a34140313270984084a7849380735073a47143717031 1 10 (150100704149380) box27686_19_gram1109 box27686_19_gram1110
private theorem box27686_19_gram1108_checked : box27686_19_gram1108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1104_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1108_run box27686_19_gram1108_left_eq box27686_19_gram1108_right_eq box27686_19_gram1109_checked box27686_19_gram1110_checked

def box27686_19_gram1104 : Tree 12 := .split 3 0x87a3a3414031 1 7 (-104195473702613) box27686_19_gram1105 box27686_19_gram1108
private theorem box27686_19_gram1104_checked : box27686_19_gram1104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1092_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1104_run box27686_19_gram1104_left_eq box27686_19_gram1104_right_eq box27686_19_gram1105_checked box27686_19_gram1108_checked

def box27686_19_gram1092 : Tree 12 := .split 3 0x87a1a471a341 3 7 (29065400273049) box27686_19_gram1093 box27686_19_gram1104
private theorem box27686_19_gram1092_checked : box27686_19_gram1092.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1082_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1092_run box27686_19_gram1092_left_eq box27686_19_gram1092_right_eq box27686_19_gram1093_checked box27686_19_gram1104_checked

def box27686_19_gram1082 : Tree 12 := .split 6 0x437143519741917354717031 1 10 (138624396537688) box27686_19_gram1083 box27686_19_gram1092
theorem box27686_19_gram1082_checked : box27686_19_gram1082.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1081_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1082_run box27686_19_gram1082_left_eq box27686_19_gram1082_right_eq box27686_19_gram1083_checked box27686_19_gram1092_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
