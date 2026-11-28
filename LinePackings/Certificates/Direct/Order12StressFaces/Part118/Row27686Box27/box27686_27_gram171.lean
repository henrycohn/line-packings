module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram170_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941))).map Grid.toRows)
private def box27686_27_gram171_run0 : Option (Grid 12) := box27686_27_gram171_run0Rows.map Grid.ofRows
private theorem box27686_27_gram171_run0_eq : (box27686_27_gram170_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941)) = box27686_27_gram171_run0 := by decide +kernel

private theorem box27686_27_gram171_run : box27686_27_gram170_left.bind (run row27686Orientation.signs 4 0x437575a154a1a941) = box27686_27_gram171_run0 :=
  box27686_27_gram171_run0_eq

private def box27686_27_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram171_run0 0 0 1 7 (-139537192592443) false).map Grid.toRows)
private def box27686_27_gram171_left : Option (Grid 12) := box27686_27_gram171_leftRows.map Grid.ofRows
private theorem box27686_27_gram171_left_eq : splitChild? row27686Orientation.signs box27686_27_gram171_run0 0 0 1 7 (-139537192592443) false = box27686_27_gram171_left := by decide +kernel

private def box27686_27_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram171_run0 0 0 1 7 (-139537192592443) true).map Grid.toRows)
private def box27686_27_gram171_right : Option (Grid 12) := box27686_27_gram171_rightRows.map Grid.ofRows
private theorem box27686_27_gram171_right_eq : splitChild? row27686Orientation.signs box27686_27_gram171_run0 0 0 1 7 (-139537192592443) true = box27686_27_gram171_right := by decide +kernel

private def box27686_27_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram171_left.bind (run row27686Orientation.signs 6 0x974075a1a471437197417031))).map Grid.toRows)
private def box27686_27_gram172_run0 : Option (Grid 12) := box27686_27_gram172_run0Rows.map Grid.ofRows
private theorem box27686_27_gram172_run0_eq : (box27686_27_gram171_left.bind (run row27686Orientation.signs 6 0x974075a1a471437197417031)) = box27686_27_gram172_run0 := by decide +kernel

private theorem box27686_27_gram172_run : box27686_27_gram171_left.bind (run row27686Orientation.signs 6 0x974075a1a471437197417031) = box27686_27_gram172_run0 :=
  box27686_27_gram172_run0_eq

private def box27686_27_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram172_run0 0 0 3 7 (-14799633971490) false).map Grid.toRows)
private def box27686_27_gram172_left : Option (Grid 12) := box27686_27_gram172_leftRows.map Grid.ofRows
private theorem box27686_27_gram172_left_eq : splitChild? row27686Orientation.signs box27686_27_gram172_run0 0 0 3 7 (-14799633971490) false = box27686_27_gram172_left := by decide +kernel

private def box27686_27_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram172_run0 0 0 3 7 (-14799633971490) true).map Grid.toRows)
private def box27686_27_gram172_right : Option (Grid 12) := box27686_27_gram172_rightRows.map Grid.ofRows
private theorem box27686_27_gram172_right_eq : splitChild? row27686Orientation.signs box27686_27_gram172_run0 0 0 3 7 (-14799633971490) true = box27686_27_gram172_right := by decide +kernel

private def box27686_27_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram172_left.bind (run row27686Orientation.signs 9 0x8091974091739073a0414031507343717031))).map Grid.toRows)
private def box27686_27_gram173_run0 : Option (Grid 12) := box27686_27_gram173_run0Rows.map Grid.ofRows
private theorem box27686_27_gram173_run0_eq : (box27686_27_gram172_left.bind (run row27686Orientation.signs 9 0x8091974091739073a0414031507343717031)) = box27686_27_gram173_run0 := by decide +kernel

private theorem box27686_27_gram173_run : box27686_27_gram172_left.bind (run row27686Orientation.signs 9 0x8091974091739073a0414031507343717031) = box27686_27_gram173_run0 :=
  box27686_27_gram173_run0_eq

private def box27686_27_gram173_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram173_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram173_left : Option (Grid 12) := box27686_27_gram173_leftRows.map Grid.ofRows
private theorem box27686_27_gram173_left_eq : splitChild? row27686Orientation.signs box27686_27_gram173_run0 0 0 1 10 (129890654105473) false = box27686_27_gram173_left := by decide +kernel

private def box27686_27_gram173_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram173_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram173_right : Option (Grid 12) := box27686_27_gram173_rightRows.map Grid.ofRows
private theorem box27686_27_gram173_right_eq : splitChild? row27686Orientation.signs box27686_27_gram173_run0 0 0 1 10 (129890654105473) true = box27686_27_gram173_right := by decide +kernel

private def box27686_27_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram173_left.bind (run row27686Orientation.signs 8 0x73a88793a341987087a380a3a471a341))).map Grid.toRows)
private def box27686_27_gram174_run0 : Option (Grid 12) := box27686_27_gram174_run0Rows.map Grid.ofRows
private theorem box27686_27_gram174_run0_eq : (box27686_27_gram173_left.bind (run row27686Orientation.signs 8 0x73a88793a341987087a380a3a471a341)) = box27686_27_gram174_run0 := by decide +kernel

private theorem box27686_27_gram174_run : box27686_27_gram173_left.bind (run row27686Orientation.signs 8 0x73a88793a341987087a380a3a471a341) = box27686_27_gram174_run0 :=
  box27686_27_gram174_run0_eq

def box27686_27_gram174 : Tree 12 := .close 8 0x73a88793a341987087a380a3a471a341
private theorem box27686_27_gram174_checked : box27686_27_gram174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram173_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram174_run (by decide +kernel)

private def box27686_27_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram173_right.bind (run row27686Orientation.signs 16 0x987087939870807387a380a38793a341a041987087a380a3a471a051a341a041))).map Grid.toRows)
private def box27686_27_gram175_run0 : Option (Grid 12) := box27686_27_gram175_run0Rows.map Grid.ofRows
private theorem box27686_27_gram175_run0_eq : (box27686_27_gram173_right.bind (run row27686Orientation.signs 16 0x987087939870807387a380a38793a341a041987087a380a3a471a051a341a041)) = box27686_27_gram175_run0 := by decide +kernel

private theorem box27686_27_gram175_run : box27686_27_gram173_right.bind (run row27686Orientation.signs 16 0x987087939870807387a380a38793a341a041987087a380a3a471a051a341a041) = box27686_27_gram175_run0 :=
  box27686_27_gram175_run0_eq

private def box27686_27_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram175_run0 0 0 1 7 (-150008271245220) false).map Grid.toRows)
private def box27686_27_gram175_left : Option (Grid 12) := box27686_27_gram175_leftRows.map Grid.ofRows
private theorem box27686_27_gram175_left_eq : splitChild? row27686Orientation.signs box27686_27_gram175_run0 0 0 1 7 (-150008271245220) false = box27686_27_gram175_left := by decide +kernel

private def box27686_27_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram175_run0 0 0 1 7 (-150008271245220) true).map Grid.toRows)
private def box27686_27_gram175_right : Option (Grid 12) := box27686_27_gram175_rightRows.map Grid.ofRows
private theorem box27686_27_gram175_right_eq : splitChild? row27686Orientation.signs box27686_27_gram175_run0 0 0 1 7 (-150008271245220) true = box27686_27_gram175_right := by decide +kernel

private def box27686_27_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram175_left.bind (run row27686Orientation.signs 8 0x70a880a7a094a9838073a471a3717031))).map Grid.toRows)
private def box27686_27_gram176_run0 : Option (Grid 12) := box27686_27_gram176_run0Rows.map Grid.ofRows
private theorem box27686_27_gram176_run0_eq : (box27686_27_gram175_left.bind (run row27686Orientation.signs 8 0x70a880a7a094a9838073a471a3717031)) = box27686_27_gram176_run0 := by decide +kernel

private theorem box27686_27_gram176_run : box27686_27_gram175_left.bind (run row27686Orientation.signs 8 0x70a880a7a094a9838073a471a3717031) = box27686_27_gram176_run0 :=
  box27686_27_gram176_run0_eq

def box27686_27_gram176 : Tree 12 := .close 8 0x70a880a7a094a9838073a471a3717031
private theorem box27686_27_gram176_checked : box27686_27_gram176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram175_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram176_run (by decide +kernel)

private def box27686_27_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram175_right.bind (run row27686Orientation.signs 2 0x73a8a371))).map Grid.toRows)
private def box27686_27_gram177_run0 : Option (Grid 12) := box27686_27_gram177_run0Rows.map Grid.ofRows
private theorem box27686_27_gram177_run0_eq : (box27686_27_gram175_right.bind (run row27686Orientation.signs 2 0x73a8a371)) = box27686_27_gram177_run0 := by decide +kernel

private theorem box27686_27_gram177_run : box27686_27_gram175_right.bind (run row27686Orientation.signs 2 0x73a8a371) = box27686_27_gram177_run0 :=
  box27686_27_gram177_run0_eq

def box27686_27_gram177 : Tree 12 := .close 2 0x73a8a371
private theorem box27686_27_gram177_checked : box27686_27_gram177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram175_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram177_run (by decide +kernel)

def box27686_27_gram175 : Tree 12 := .split 16 0x987087939870807387a380a38793a341a041987087a380a3a471a051a341a041 1 7 (-150008271245220) box27686_27_gram176 box27686_27_gram177
private theorem box27686_27_gram175_checked : box27686_27_gram175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram173_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram175_run box27686_27_gram175_left_eq box27686_27_gram175_right_eq box27686_27_gram176_checked box27686_27_gram177_checked

def box27686_27_gram173 : Tree 12 := .split 9 0x8091974091739073a0414031507343717031 1 10 (129890654105473) box27686_27_gram174 box27686_27_gram175
private theorem box27686_27_gram173_checked : box27686_27_gram173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram172_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram173_run box27686_27_gram173_left_eq box27686_27_gram173_right_eq box27686_27_gram174_checked box27686_27_gram175_checked

private def box27686_27_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram172_right.bind (run row27686Orientation.signs 5 0x90739740907350737031))).map Grid.toRows)
private def box27686_27_gram178_run0 : Option (Grid 12) := box27686_27_gram178_run0Rows.map Grid.ofRows
private theorem box27686_27_gram178_run0_eq : (box27686_27_gram172_right.bind (run row27686Orientation.signs 5 0x90739740907350737031)) = box27686_27_gram178_run0 := by decide +kernel

private theorem box27686_27_gram178_run : box27686_27_gram172_right.bind (run row27686Orientation.signs 5 0x90739740907350737031) = box27686_27_gram178_run0 :=
  box27686_27_gram178_run0_eq

private def box27686_27_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram178_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram178_left : Option (Grid 12) := box27686_27_gram178_leftRows.map Grid.ofRows
private theorem box27686_27_gram178_left_eq : splitChild? row27686Orientation.signs box27686_27_gram178_run0 0 0 1 10 (129890654105473) false = box27686_27_gram178_left := by decide +kernel

private def box27686_27_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram178_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram178_right : Option (Grid 12) := box27686_27_gram178_rightRows.map Grid.ofRows
private theorem box27686_27_gram178_right_eq : splitChild? row27686Orientation.signs box27686_27_gram178_run0 0 0 1 10 (129890654105473) true = box27686_27_gram178_right := by decide +kernel

private def box27686_27_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram178_left.bind (run row27686Orientation.signs 19 0xa094a983a341a4909870a94087a38793a9838073a341a041987087a380a38073a471a051a341))).map Grid.toRows)
private def box27686_27_gram179_run0 : Option (Grid 12) := box27686_27_gram179_run0Rows.map Grid.ofRows
private theorem box27686_27_gram179_run0_eq : (box27686_27_gram178_left.bind (run row27686Orientation.signs 19 0xa094a983a341a4909870a94087a38793a9838073a341a041987087a380a38073a471a051a341)) = box27686_27_gram179_run0 := by decide +kernel

private theorem box27686_27_gram179_run : box27686_27_gram178_left.bind (run row27686Orientation.signs 19 0xa094a983a341a4909870a94087a38793a9838073a341a041987087a380a38073a471a051a341) = box27686_27_gram179_run0 :=
  box27686_27_gram179_run0_eq

def box27686_27_gram179 : Tree 12 := .close 19 0xa094a983a341a4909870a94087a38793a9838073a341a041987087a380a38073a471a051a341
private theorem box27686_27_gram179_checked : box27686_27_gram179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram178_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram179_run (by decide +kernel)

private def box27686_27_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram178_right.bind (run row27686Orientation.signs 4 0x807387a3a051a341))).map Grid.toRows)
private def box27686_27_gram180_run0 : Option (Grid 12) := box27686_27_gram180_run0Rows.map Grid.ofRows
private theorem box27686_27_gram180_run0_eq : (box27686_27_gram178_right.bind (run row27686Orientation.signs 4 0x807387a3a051a341)) = box27686_27_gram180_run0 := by decide +kernel

private theorem box27686_27_gram180_run : box27686_27_gram178_right.bind (run row27686Orientation.signs 4 0x807387a3a051a341) = box27686_27_gram180_run0 :=
  box27686_27_gram180_run0_eq

private def box27686_27_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram180_run0 0 0 1 7 (-150008271245220) false).map Grid.toRows)
private def box27686_27_gram180_left : Option (Grid 12) := box27686_27_gram180_leftRows.map Grid.ofRows
private theorem box27686_27_gram180_left_eq : splitChild? row27686Orientation.signs box27686_27_gram180_run0 0 0 1 7 (-150008271245220) false = box27686_27_gram180_left := by decide +kernel

private def box27686_27_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram180_run0 0 0 1 7 (-150008271245220) true).map Grid.toRows)
private def box27686_27_gram180_right : Option (Grid 12) := box27686_27_gram180_rightRows.map Grid.ofRows
private theorem box27686_27_gram180_right_eq : splitChild? row27686Orientation.signs box27686_27_gram180_run0 0 0 1 7 (-150008271245220) true = box27686_27_gram180_right := by decide +kernel

private def box27686_27_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram180_left.bind (run row27686Orientation.signs 14 0xa983a341a4909870a9409740a983a0739073a471a371437170319870))).map Grid.toRows)
private def box27686_27_gram181_run0 : Option (Grid 12) := box27686_27_gram181_run0Rows.map Grid.ofRows
private theorem box27686_27_gram181_run0_eq : (box27686_27_gram180_left.bind (run row27686Orientation.signs 14 0xa983a341a4909870a9409740a983a0739073a471a371437170319870)) = box27686_27_gram181_run0 := by decide +kernel

private theorem box27686_27_gram181_run : box27686_27_gram180_left.bind (run row27686Orientation.signs 14 0xa983a341a4909870a9409740a983a0739073a471a371437170319870) = box27686_27_gram181_run0 :=
  box27686_27_gram181_run0_eq

def box27686_27_gram181 : Tree 12 := .close 14 0xa983a341a4909870a9409740a983a0739073a471a371437170319870
private theorem box27686_27_gram181_checked : box27686_27_gram181.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram180_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram181_run (by decide +kernel)

private def box27686_27_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram180_right.bind (run row27686Orientation.signs 9 0xa094a983a073a3414031a471437170319870))).map Grid.toRows)
private def box27686_27_gram182_run0 : Option (Grid 12) := box27686_27_gram182_run0Rows.map Grid.ofRows
private theorem box27686_27_gram182_run0_eq : (box27686_27_gram180_right.bind (run row27686Orientation.signs 9 0xa094a983a073a3414031a471437170319870)) = box27686_27_gram182_run0 := by decide +kernel

private theorem box27686_27_gram182_run : box27686_27_gram180_right.bind (run row27686Orientation.signs 9 0xa094a983a073a3414031a471437170319870) = box27686_27_gram182_run0 :=
  box27686_27_gram182_run0_eq

def box27686_27_gram182 : Tree 12 := .close 9 0xa094a983a073a3414031a471437170319870
private theorem box27686_27_gram182_checked : box27686_27_gram182.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram180_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram182_run (by decide +kernel)

def box27686_27_gram180 : Tree 12 := .split 4 0x807387a3a051a341 1 7 (-150008271245220) box27686_27_gram181 box27686_27_gram182
private theorem box27686_27_gram180_checked : box27686_27_gram180.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram178_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram180_run box27686_27_gram180_left_eq box27686_27_gram180_right_eq box27686_27_gram181_checked box27686_27_gram182_checked

def box27686_27_gram178 : Tree 12 := .split 5 0x90739740907350737031 1 10 (129890654105473) box27686_27_gram179 box27686_27_gram180
private theorem box27686_27_gram178_checked : box27686_27_gram178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram172_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram178_run box27686_27_gram178_left_eq box27686_27_gram178_right_eq box27686_27_gram179_checked box27686_27_gram180_checked

def box27686_27_gram172 : Tree 12 := .split 6 0x974075a1a471437197417031 3 7 (-14799633971490) box27686_27_gram173 box27686_27_gram178
private theorem box27686_27_gram172_checked : box27686_27_gram172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram171_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram172_run box27686_27_gram172_left_eq box27686_27_gram172_right_eq box27686_27_gram173_checked box27686_27_gram178_checked

private def box27686_27_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram171_right.bind (run row27686Orientation.signs 5 0x974140319143a4714371))).map Grid.toRows)
private def box27686_27_gram183_run0 : Option (Grid 12) := box27686_27_gram183_run0Rows.map Grid.ofRows
private theorem box27686_27_gram183_run0_eq : (box27686_27_gram171_right.bind (run row27686Orientation.signs 5 0x974140319143a4714371)) = box27686_27_gram183_run0 := by decide +kernel

private theorem box27686_27_gram183_run : box27686_27_gram171_right.bind (run row27686Orientation.signs 5 0x974140319143a4714371) = box27686_27_gram183_run0 :=
  box27686_27_gram183_run0_eq

private def box27686_27_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram183_run0 0 0 3 7 (-14799633971490) false).map Grid.toRows)
private def box27686_27_gram183_left : Option (Grid 12) := box27686_27_gram183_leftRows.map Grid.ofRows
private theorem box27686_27_gram183_left_eq : splitChild? row27686Orientation.signs box27686_27_gram183_run0 0 0 3 7 (-14799633971490) false = box27686_27_gram183_left := by decide +kernel

private def box27686_27_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram183_run0 0 0 3 7 (-14799633971490) true).map Grid.toRows)
private def box27686_27_gram183_right : Option (Grid 12) := box27686_27_gram183_rightRows.map Grid.ofRows
private theorem box27686_27_gram183_right_eq : splitChild? row27686Orientation.signs box27686_27_gram183_run0 0 0 3 7 (-14799633971490) true = box27686_27_gram183_right := by decide +kernel

private def box27686_27_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram183_left.bind (run row27686Orientation.signs 7 0x9173907397409140403143717031))).map Grid.toRows)
private def box27686_27_gram184_run0 : Option (Grid 12) := box27686_27_gram184_run0Rows.map Grid.ofRows
private theorem box27686_27_gram184_run0_eq : (box27686_27_gram183_left.bind (run row27686Orientation.signs 7 0x9173907397409140403143717031)) = box27686_27_gram184_run0 := by decide +kernel

private theorem box27686_27_gram184_run : box27686_27_gram183_left.bind (run row27686Orientation.signs 7 0x9173907397409140403143717031) = box27686_27_gram184_run0 :=
  box27686_27_gram184_run0_eq

private def box27686_27_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram184_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram184_left : Option (Grid 12) := box27686_27_gram184_leftRows.map Grid.ofRows
private theorem box27686_27_gram184_left_eq : splitChild? row27686Orientation.signs box27686_27_gram184_run0 0 0 1 10 (129890654105473) false = box27686_27_gram184_left := by decide +kernel

private def box27686_27_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram184_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram184_right : Option (Grid 12) := box27686_27_gram184_rightRows.map Grid.ofRows
private theorem box27686_27_gram184_right_eq : splitChild? row27686Orientation.signs box27686_27_gram184_run0 0 0 1 10 (129890654105473) true = box27686_27_gram184_right := by decide +kernel

private def box27686_27_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram184_left.bind (run row27686Orientation.signs 32 0x73a887939873a341a490974073a897a387a38793a9839073a091a341a4909840974097a380a38493a983917390738091a341a4909840974097a38493a983984084938471a940984084a787a380a38793849380919871a341a04187a3a471a051a341))).map Grid.toRows)
private def box27686_27_gram185_run0 : Option (Grid 12) := box27686_27_gram185_run0Rows.map Grid.ofRows
private theorem box27686_27_gram185_run0_eq : (box27686_27_gram184_left.bind (run row27686Orientation.signs 32 0x73a887939873a341a490974073a897a387a38793a9839073a091a341a4909840974097a380a38493a983917390738091a341a4909840974097a38493a983984084938471a940984084a787a380a38793849380919871a341a04187a3a471a051a341)) = box27686_27_gram185_run0 := by decide +kernel

private def box27686_27_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram185_run0.bind (run row27686Orientation.signs 17 0x73a887939873a341a490974073a897a387a38793a9839073a091a341a49098409740))).map Grid.toRows)
private def box27686_27_gram185_run32 : Option (Grid 12) := box27686_27_gram185_run32Rows.map Grid.ofRows
private theorem box27686_27_gram185_run32_eq : (box27686_27_gram185_run0.bind (run row27686Orientation.signs 17 0x73a887939873a341a490974073a897a387a38793a9839073a091a341a49098409740)) = box27686_27_gram185_run32 := by decide +kernel

private theorem box27686_27_gram185_run : box27686_27_gram184_left.bind (run row27686Orientation.signs 49 0x73a887939873a341a490974073a897a387a38793a9839073a091a341a4909840974097a380a38493a983917390738091a341a4909840974097a38493a983984084938471a940984084a787a380a38793849380919871a341a04187a3a471a051a341) = box27686_27_gram185_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x73a887939873a341a490974073a897a387a38793a9839073a091a341a4909840974097a380a38493a983917390738091a341a4909840974097a38493a983984084938471a940984084a787a380a38793849380919871a341a04187a3a471a051a341 box27686_27_gram185_run0_eq (box27686_27_gram185_run32_eq)

def box27686_27_gram185 : Tree 12 := .close 49 0x73a887939873a341a490974073a897a387a38793a9839073a091a341a4909840974097a380a38493a983917390738091a341a4909840974097a38493a983984084938471a940984084a787a380a38793849380919871a341a04187a3a471a051a341
private theorem box27686_27_gram185_checked : box27686_27_gram185.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram184_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram185_run (by decide +kernel)

private def box27686_27_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram184_right.bind (run row27686Orientation.signs 9 0x84a78793981087a380a38091a341a041a471))).map Grid.toRows)
private def box27686_27_gram186_run0 : Option (Grid 12) := box27686_27_gram186_run0Rows.map Grid.ofRows
private theorem box27686_27_gram186_run0_eq : (box27686_27_gram184_right.bind (run row27686Orientation.signs 9 0x84a78793981087a380a38091a341a041a471)) = box27686_27_gram186_run0 := by decide +kernel

private theorem box27686_27_gram186_run : box27686_27_gram184_right.bind (run row27686Orientation.signs 9 0x84a78793981087a380a38091a341a041a471) = box27686_27_gram186_run0 :=
  box27686_27_gram186_run0_eq

private def box27686_27_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram186_run0 0 0 1 7 (-129066113939666) false).map Grid.toRows)
private def box27686_27_gram186_left : Option (Grid 12) := box27686_27_gram186_leftRows.map Grid.ofRows
private theorem box27686_27_gram186_left_eq : splitChild? row27686Orientation.signs box27686_27_gram186_run0 0 0 1 7 (-129066113939666) false = box27686_27_gram186_left := by decide +kernel

private def box27686_27_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram186_run0 0 0 1 7 (-129066113939666) true).map Grid.toRows)
private def box27686_27_gram186_right : Option (Grid 12) := box27686_27_gram186_rightRows.map Grid.ofRows
private theorem box27686_27_gram186_right_eq : splitChild? row27686Orientation.signs box27686_27_gram186_run0 0 0 1 7 (-129066113939666) true = box27686_27_gram186_right := by decide +kernel

private def box27686_27_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram186_left.bind (run row27686Orientation.signs 12 0x73a88793a3419840974080a38493a4718471a37143717031))).map Grid.toRows)
private def box27686_27_gram187_run0 : Option (Grid 12) := box27686_27_gram187_run0Rows.map Grid.ofRows
private theorem box27686_27_gram187_run0_eq : (box27686_27_gram186_left.bind (run row27686Orientation.signs 12 0x73a88793a3419840974080a38493a4718471a37143717031)) = box27686_27_gram187_run0 := by decide +kernel

private theorem box27686_27_gram187_run : box27686_27_gram186_left.bind (run row27686Orientation.signs 12 0x73a88793a3419840974080a38493a4718471a37143717031) = box27686_27_gram187_run0 :=
  box27686_27_gram187_run0_eq

def box27686_27_gram187 : Tree 12 := .close 12 0x73a88793a3419840974080a38493a4718471a37143717031
private theorem box27686_27_gram187_checked : box27686_27_gram187.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram186_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram187_run (by decide +kernel)

private def box27686_27_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram186_right.bind (run row27686Orientation.signs 32 0xb75475b3b793b493b573b75354a1a490b3a9a9b8b7a8b375b7a3ba93b793b573b3a9b7a8b375b783b573ba81a940b3a9b1988793b193b7839073a9409740b3a9b398b79497a3a983987390735371a341a0414031a9409840974087a380a38493a07375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_27_gram188_run0 : Option (Grid 12) := box27686_27_gram188_run0Rows.map Grid.ofRows
private theorem box27686_27_gram188_run0_eq : (box27686_27_gram186_right.bind (run row27686Orientation.signs 32 0xb75475b3b793b493b573b75354a1a490b3a9a9b8b7a8b375b7a3ba93b793b573b3a9b7a8b375b783b573ba81a940b3a9b1988793b193b7839073a9409740b3a9b398b79497a3a983987390735371a341a0414031a9409840974087a380a38493a07375a1a4718471a37143717031)) = box27686_27_gram188_run0 := by decide +kernel

private def box27686_27_gram188_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram188_run0.bind (run row27686Orientation.signs 23 0xb75475b3b793b493b573b75354a1a490b3a9a9b8b7a8b375b7a3ba93b793b573b3a9b7a8b375b783b573ba81a940))).map Grid.toRows)
private def box27686_27_gram188_run32 : Option (Grid 12) := box27686_27_gram188_run32Rows.map Grid.ofRows
private theorem box27686_27_gram188_run32_eq : (box27686_27_gram188_run0.bind (run row27686Orientation.signs 23 0xb75475b3b793b493b573b75354a1a490b3a9a9b8b7a8b375b7a3ba93b793b573b3a9b7a8b375b783b573ba81a940)) = box27686_27_gram188_run32 := by decide +kernel

private theorem box27686_27_gram188_run : box27686_27_gram186_right.bind (run row27686Orientation.signs 55 0xb75475b3b793b493b573b75354a1a490b3a9a9b8b7a8b375b7a3ba93b793b573b3a9b7a8b375b783b573ba81a940b3a9b1988793b193b7839073a9409740b3a9b398b79497a3a983987390735371a341a0414031a9409840974087a380a38493a07375a1a4718471a37143717031) = box27686_27_gram188_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xb75475b3b793b493b573b75354a1a490b3a9a9b8b7a8b375b7a3ba93b793b573b3a9b7a8b375b783b573ba81a940b3a9b1988793b193b7839073a9409740b3a9b398b79497a3a983987390735371a341a0414031a9409840974087a380a38493a07375a1a4718471a37143717031 box27686_27_gram188_run0_eq (box27686_27_gram188_run32_eq)

def box27686_27_gram188 : Tree 12 := .close 55 0xb75475b3b793b493b573b75354a1a490b3a9a9b8b7a8b375b7a3ba93b793b573b3a9b7a8b375b783b573ba81a940b3a9b1988793b193b7839073a9409740b3a9b398b79497a3a983987390735371a341a0414031a9409840974087a380a38493a07375a1a4718471a37143717031
private theorem box27686_27_gram188_checked : box27686_27_gram188.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram186_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram188_run (by decide +kernel)

def box27686_27_gram186 : Tree 12 := .split 9 0x84a78793981087a380a38091a341a041a471 1 7 (-129066113939666) box27686_27_gram187 box27686_27_gram188
private theorem box27686_27_gram186_checked : box27686_27_gram186.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram184_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram186_run box27686_27_gram186_left_eq box27686_27_gram186_right_eq box27686_27_gram187_checked box27686_27_gram188_checked

def box27686_27_gram184 : Tree 12 := .split 7 0x9173907397409140403143717031 1 10 (129890654105473) box27686_27_gram185 box27686_27_gram186
private theorem box27686_27_gram184_checked : box27686_27_gram184.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram183_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram184_run box27686_27_gram184_left_eq box27686_27_gram184_right_eq box27686_27_gram185_checked box27686_27_gram186_checked

private def box27686_27_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram183_right.bind (run row27686Orientation.signs 8 0x80919740917390739740907397407031))).map Grid.toRows)
private def box27686_27_gram189_run0 : Option (Grid 12) := box27686_27_gram189_run0Rows.map Grid.ofRows
private theorem box27686_27_gram189_run0_eq : (box27686_27_gram183_right.bind (run row27686Orientation.signs 8 0x80919740917390739740907397407031)) = box27686_27_gram189_run0 := by decide +kernel

private theorem box27686_27_gram189_run : box27686_27_gram183_right.bind (run row27686Orientation.signs 8 0x80919740917390739740907397407031) = box27686_27_gram189_run0 :=
  box27686_27_gram189_run0_eq

private def box27686_27_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram189_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram189_left : Option (Grid 12) := box27686_27_gram189_leftRows.map Grid.ofRows
private theorem box27686_27_gram189_left_eq : splitChild? row27686Orientation.signs box27686_27_gram189_run0 0 0 1 10 (129890654105473) false = box27686_27_gram189_left := by decide +kernel

private def box27686_27_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram189_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram189_right : Option (Grid 12) := box27686_27_gram189_rightRows.map Grid.ofRows
private theorem box27686_27_gram189_right_eq : splitChild? row27686Orientation.signs box27686_27_gram189_run0 0 0 1 10 (129890654105473) true = box27686_27_gram189_right := by decide +kernel

private def box27686_27_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram189_left.bind (run row27686Orientation.signs 32 0x849380739840879384939840847184a78793984084a787938493984084a787938493984084a787938493984084a787938493984084a7879384939870807387a3a341a041a471a051))).map Grid.toRows)
private def box27686_27_gram190_run0 : Option (Grid 12) := box27686_27_gram190_run0Rows.map Grid.ofRows
private theorem box27686_27_gram190_run0_eq : (box27686_27_gram189_left.bind (run row27686Orientation.signs 32 0x849380739840879384939840847184a78793984084a787938493984084a787938493984084a787938493984084a787938493984084a7879384939870807387a3a341a041a471a051)) = box27686_27_gram190_run0 := by decide +kernel

private def box27686_27_gram190_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram190_run0.bind (run row27686Orientation.signs 4 0x8493807398408793))).map Grid.toRows)
private def box27686_27_gram190_run32 : Option (Grid 12) := box27686_27_gram190_run32Rows.map Grid.ofRows
private theorem box27686_27_gram190_run32_eq : (box27686_27_gram190_run0.bind (run row27686Orientation.signs 4 0x8493807398408793)) = box27686_27_gram190_run32 := by decide +kernel

private theorem box27686_27_gram190_run : box27686_27_gram189_left.bind (run row27686Orientation.signs 36 0x849380739840879384939840847184a78793984084a787938493984084a787938493984084a787938493984084a787938493984084a7879384939870807387a3a341a041a471a051) = box27686_27_gram190_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x849380739840879384939840847184a78793984084a787938493984084a787938493984084a787938493984084a787938493984084a7879384939870807387a3a341a041a471a051 box27686_27_gram190_run0_eq (box27686_27_gram190_run32_eq)

private def box27686_27_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram190_run32 0 0 1 7 (-129066113939666) false).map Grid.toRows)
private def box27686_27_gram190_left : Option (Grid 12) := box27686_27_gram190_leftRows.map Grid.ofRows
private theorem box27686_27_gram190_left_eq : splitChild? row27686Orientation.signs box27686_27_gram190_run32 0 0 1 7 (-129066113939666) false = box27686_27_gram190_left := by decide +kernel

private def box27686_27_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram190_run32 0 0 1 7 (-129066113939666) true).map Grid.toRows)
private def box27686_27_gram190_right : Option (Grid 12) := box27686_27_gram190_rightRows.map Grid.ofRows
private theorem box27686_27_gram190_right_eq : splitChild? row27686Orientation.signs box27686_27_gram190_run32 0 0 1 7 (-129066113939666) true = box27686_27_gram190_right := by decide +kernel

private def box27686_27_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram190_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371))).map Grid.toRows)
private def box27686_27_gram191_run0 : Option (Grid 12) := box27686_27_gram191_run0Rows.map Grid.ofRows
private theorem box27686_27_gram191_run0_eq : (box27686_27_gram190_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371)) = box27686_27_gram191_run0 := by decide +kernel

private theorem box27686_27_gram191_run : box27686_27_gram190_left.bind (run row27686Orientation.signs 4 0xa094a983a471a371) = box27686_27_gram191_run0 :=
  box27686_27_gram191_run0_eq

def box27686_27_gram191 : Tree 12 := .close 4 0xa094a983a471a371
private theorem box27686_27_gram191_checked : box27686_27_gram191.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram190_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram191_run (by decide +kernel)

private def box27686_27_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram190_right.bind (run row27686Orientation.signs 16 0x40a940a880a790a4a09480a38493a983a0739073a471a37143717031a9409840))).map Grid.toRows)
private def box27686_27_gram192_run0 : Option (Grid 12) := box27686_27_gram192_run0Rows.map Grid.ofRows
private theorem box27686_27_gram192_run0_eq : (box27686_27_gram190_right.bind (run row27686Orientation.signs 16 0x40a940a880a790a4a09480a38493a983a0739073a471a37143717031a9409840)) = box27686_27_gram192_run0 := by decide +kernel

private theorem box27686_27_gram192_run : box27686_27_gram190_right.bind (run row27686Orientation.signs 16 0x40a940a880a790a4a09480a38493a983a0739073a471a37143717031a9409840) = box27686_27_gram192_run0 :=
  box27686_27_gram192_run0_eq

def box27686_27_gram192 : Tree 12 := .close 16 0x40a940a880a790a4a09480a38493a983a0739073a471a37143717031a9409840
private theorem box27686_27_gram192_checked : box27686_27_gram192.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram190_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram192_run (by decide +kernel)

def box27686_27_gram190 : Tree 12 := .split 36 0x849380739840879384939840847184a78793984084a787938493984084a787938493984084a787938493984084a787938493984084a7879384939870807387a3a341a041a471a051 1 7 (-129066113939666) box27686_27_gram191 box27686_27_gram192
private theorem box27686_27_gram190_checked : box27686_27_gram190.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram189_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram190_run box27686_27_gram190_left_eq box27686_27_gram190_right_eq box27686_27_gram191_checked box27686_27_gram192_checked

private def box27686_27_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram189_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051))).map Grid.toRows)
private def box27686_27_gram193_run0 : Option (Grid 12) := box27686_27_gram193_run0Rows.map Grid.ofRows
private theorem box27686_27_gram193_run0_eq : (box27686_27_gram189_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051)) = box27686_27_gram193_run0 := by decide +kernel

private theorem box27686_27_gram193_run : box27686_27_gram189_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051) = box27686_27_gram193_run0 :=
  box27686_27_gram193_run0_eq

private def box27686_27_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram193_run0 0 0 1 7 (-129066113939666) false).map Grid.toRows)
private def box27686_27_gram193_left : Option (Grid 12) := box27686_27_gram193_leftRows.map Grid.ofRows
private theorem box27686_27_gram193_left_eq : splitChild? row27686Orientation.signs box27686_27_gram193_run0 0 0 1 7 (-129066113939666) false = box27686_27_gram193_left := by decide +kernel

private def box27686_27_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram193_run0 0 0 1 7 (-129066113939666) true).map Grid.toRows)
private def box27686_27_gram193_right : Option (Grid 12) := box27686_27_gram193_rightRows.map Grid.ofRows
private theorem box27686_27_gram193_right_eq : splitChild? row27686Orientation.signs box27686_27_gram193_run0 0 0 1 7 (-129066113939666) true = box27686_27_gram193_right := by decide +kernel

private def box27686_27_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram193_left.bind (run row27686Orientation.signs 20 0x807387a080a7a0948793a98390738073a341a04140319870974087a390738073a471a37143717031))).map Grid.toRows)
private def box27686_27_gram194_run0 : Option (Grid 12) := box27686_27_gram194_run0Rows.map Grid.ofRows
private theorem box27686_27_gram194_run0_eq : (box27686_27_gram193_left.bind (run row27686Orientation.signs 20 0x807387a080a7a0948793a98390738073a341a04140319870974087a390738073a471a37143717031)) = box27686_27_gram194_run0 := by decide +kernel

private theorem box27686_27_gram194_run : box27686_27_gram193_left.bind (run row27686Orientation.signs 20 0x807387a080a7a0948793a98390738073a341a04140319870974087a390738073a471a37143717031) = box27686_27_gram194_run0 :=
  box27686_27_gram194_run0_eq

def box27686_27_gram194 : Tree 12 := .close 20 0x807387a080a7a0948793a98390738073a341a04140319870974087a390738073a471a37143717031
private theorem box27686_27_gram194_checked : box27686_27_gram194.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram193_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram194_run (by decide +kernel)

private def box27686_27_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram193_right.bind (run row27686Orientation.signs 32 0xb791b73171b9b3a9a3b8b1a5b3759174b7a397a3ba93b793a983b573b1739173a341a490b3a9a9b8a3b8b7a8ba98b37597a3ba93b793b3a9a9b8b375ba32b732b375b265b573b73252b6b265b7a3ba73b573b73252b6b265b7a3ba73b573b3a9b7a8b783ba81a940b3a9b198b193917381739073a940b3a9b39897a38793a98398739073a0515031a9409740981097a387a38793a983a2735273917390738073507398715371a341a04140313270a940974087a375a1a471a37143717031))).map Grid.toRows)
private def box27686_27_gram195_run0 : Option (Grid 12) := box27686_27_gram195_run0Rows.map Grid.ofRows
private theorem box27686_27_gram195_run0_eq : (box27686_27_gram193_right.bind (run row27686Orientation.signs 32 0xb791b73171b9b3a9a3b8b1a5b3759174b7a397a3ba93b793a983b573b1739173a341a490b3a9a9b8a3b8b7a8ba98b37597a3ba93b793b3a9a9b8b375ba32b732b375b265b573b73252b6b265b7a3ba73b573b73252b6b265b7a3ba73b573b3a9b7a8b783ba81a940b3a9b198b193917381739073a940b3a9b39897a38793a98398739073a0515031a9409740981097a387a38793a983a2735273917390738073507398715371a341a04140313270a940974087a375a1a471a37143717031)) = box27686_27_gram195_run0 := by decide +kernel

private def box27686_27_gram195_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram195_run0.bind (run row27686Orientation.signs 32 0xb791b73171b9b3a9a3b8b1a5b3759174b7a397a3ba93b793a983b573b1739173a341a490b3a9a9b8a3b8b7a8ba98b37597a3ba93b793b3a9a9b8b375ba32b732b375b265b573b73252b6b265b7a3ba73b573b73252b6b265b7a3ba73b573b3a9b7a8b783ba81a940b3a9b198b193917381739073a940b3a9b39897a38793))).map Grid.toRows)
private def box27686_27_gram195_run32 : Option (Grid 12) := box27686_27_gram195_run32Rows.map Grid.ofRows
private theorem box27686_27_gram195_run32_eq : (box27686_27_gram195_run0.bind (run row27686Orientation.signs 32 0xb791b73171b9b3a9a3b8b1a5b3759174b7a397a3ba93b793a983b573b1739173a341a490b3a9a9b8a3b8b7a8ba98b37597a3ba93b793b3a9a9b8b375ba32b732b375b265b573b73252b6b265b7a3ba73b573b73252b6b265b7a3ba73b573b3a9b7a8b783ba81a940b3a9b198b193917381739073a940b3a9b39897a38793)) = box27686_27_gram195_run32 := by decide +kernel

private def box27686_27_gram195_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram195_run32.bind (run row27686Orientation.signs 31 0xb791b73171b9b3a9a3b8b1a5b3759174b7a397a3ba93b793a983b573b1739173a341a490b3a9a9b8a3b8b7a8ba98b37597a3ba93b793b3a9a9b8b375ba32))).map Grid.toRows)
private def box27686_27_gram195_run64 : Option (Grid 12) := box27686_27_gram195_run64Rows.map Grid.ofRows
private theorem box27686_27_gram195_run64_eq : (box27686_27_gram195_run32.bind (run row27686Orientation.signs 31 0xb791b73171b9b3a9a3b8b1a5b3759174b7a397a3ba93b793a983b573b1739173a341a490b3a9a9b8a3b8b7a8ba98b37597a3ba93b793b3a9a9b8b375ba32)) = box27686_27_gram195_run64 := by decide +kernel

private theorem box27686_27_gram195_run : box27686_27_gram193_right.bind (run row27686Orientation.signs 95 0xb791b73171b9b3a9a3b8b1a5b3759174b7a397a3ba93b793a983b573b1739173a341a490b3a9a9b8a3b8b7a8ba98b37597a3ba93b793b3a9a9b8b375ba32b732b375b265b573b73252b6b265b7a3ba73b573b73252b6b265b7a3ba73b573b3a9b7a8b783ba81a940b3a9b198b193917381739073a940b3a9b39897a38793a98398739073a0515031a9409740981097a387a38793a983a2735273917390738073507398715371a341a04140313270a940974087a375a1a471a37143717031) = box27686_27_gram195_run64 :=
  run_from_eq row27686Orientation.signs 32 63 0xb791b73171b9b3a9a3b8b1a5b3759174b7a397a3ba93b793a983b573b1739173a341a490b3a9a9b8a3b8b7a8ba98b37597a3ba93b793b3a9a9b8b375ba32b732b375b265b573b73252b6b265b7a3ba73b573b73252b6b265b7a3ba73b573b3a9b7a8b783ba81a940b3a9b198b193917381739073a940b3a9b39897a38793a98398739073a0515031a9409740981097a387a38793a983a2735273917390738073507398715371a341a04140313270a940974087a375a1a471a37143717031 box27686_27_gram195_run0_eq (run_from_eq row27686Orientation.signs 32 31 0xb791b73171b9b3a9a3b8b1a5b3759174b7a397a3ba93b793a983b573b1739173a341a490b3a9a9b8a3b8b7a8ba98b37597a3ba93b793b3a9a9b8b375ba32b732b375b265b573b73252b6b265b7a3ba73b573b73252b6b265b7a3ba73b573b3a9b7a8b783ba81a940b3a9b198b193917381739073a940b3a9b39897a38793 box27686_27_gram195_run32_eq (box27686_27_gram195_run64_eq))

def box27686_27_gram195 : Tree 12 := .close 95 0xb791b73171b9b3a9a3b8b1a5b3759174b7a397a3ba93b793a983b573b1739173a341a490b3a9a9b8a3b8b7a8ba98b37597a3ba93b793b3a9a9b8b375ba32b732b375b265b573b73252b6b265b7a3ba73b573b73252b6b265b7a3ba73b573b3a9b7a8b783ba81a940b3a9b198b193917381739073a940b3a9b39897a38793a98398739073a0515031a9409740981097a387a38793a983a2735273917390738073507398715371a341a04140313270a940974087a375a1a471a37143717031
private theorem box27686_27_gram195_checked : box27686_27_gram195.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram193_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram195_run (by decide +kernel)

def box27686_27_gram193 : Tree 12 := .split 4 0x87a3a341a471a051 1 7 (-129066113939666) box27686_27_gram194 box27686_27_gram195
private theorem box27686_27_gram193_checked : box27686_27_gram193.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram189_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram193_run box27686_27_gram193_left_eq box27686_27_gram193_right_eq box27686_27_gram194_checked box27686_27_gram195_checked

def box27686_27_gram189 : Tree 12 := .split 8 0x80919740917390739740907397407031 1 10 (129890654105473) box27686_27_gram190 box27686_27_gram193
private theorem box27686_27_gram189_checked : box27686_27_gram189.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram183_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram189_run box27686_27_gram189_left_eq box27686_27_gram189_right_eq box27686_27_gram190_checked box27686_27_gram193_checked

def box27686_27_gram183 : Tree 12 := .split 5 0x974140319143a4714371 3 7 (-14799633971490) box27686_27_gram184 box27686_27_gram189
private theorem box27686_27_gram183_checked : box27686_27_gram183.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram171_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram183_run box27686_27_gram183_left_eq box27686_27_gram183_right_eq box27686_27_gram184_checked box27686_27_gram189_checked

def box27686_27_gram171 : Tree 12 := .split 4 0x437575a154a1a941 1 7 (-139537192592443) box27686_27_gram172 box27686_27_gram183
theorem box27686_27_gram171_checked : box27686_27_gram171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram170_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram171_run box27686_27_gram171_left_eq box27686_27_gram171_right_eq box27686_27_gram172_checked box27686_27_gram183_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
