module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_14_gram1160_run : box36647_14_gram922_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram922_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram922_right

private def box36647_14_gram1160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram922_right 0 0 5 6 (102039267064658) false).map Grid.toRows)
private def box36647_14_gram1160_left : Option (Grid 11) := box36647_14_gram1160_leftRows.map Grid.ofRows
private theorem box36647_14_gram1160_left_eq : splitChild? row36647Orientation.signs box36647_14_gram922_right 0 0 5 6 (102039267064658) false = box36647_14_gram1160_left := by decide +kernel

private def box36647_14_gram1160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram922_right 0 0 5 6 (102039267064658) true).map Grid.toRows)
private def box36647_14_gram1160_right : Option (Grid 11) := box36647_14_gram1160_rightRows.map Grid.ofRows
private theorem box36647_14_gram1160_right_eq : splitChild? row36647Orientation.signs box36647_14_gram922_right 0 0 5 6 (102039267064658) true = box36647_14_gram1160_right := by decide +kernel

private def box36647_14_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1160_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
private def box36647_14_gram1161_run0 : Option (Grid 11) := box36647_14_gram1161_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1161_run0_eq : (box36647_14_gram1160_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_14_gram1161_run0 := by decide +kernel

private theorem box36647_14_gram1161_run : box36647_14_gram1160_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_14_gram1161_run0 :=
  box36647_14_gram1161_run0_eq

private def box36647_14_gram1161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1161_run0 0 0 4 5 (151352488492470) false).map Grid.toRows)
private def box36647_14_gram1161_left : Option (Grid 11) := box36647_14_gram1161_leftRows.map Grid.ofRows
private theorem box36647_14_gram1161_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1161_run0 0 0 4 5 (151352488492470) false = box36647_14_gram1161_left := by decide +kernel

private def box36647_14_gram1161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1161_run0 0 0 4 5 (151352488492470) true).map Grid.toRows)
private def box36647_14_gram1161_right : Option (Grid 11) := box36647_14_gram1161_rightRows.map Grid.ofRows
private theorem box36647_14_gram1161_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1161_run0 0 0 4 5 (151352488492470) true = box36647_14_gram1161_right := by decide +kernel

private def box36647_14_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1161_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_14_gram1162_run0 : Option (Grid 11) := box36647_14_gram1162_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1162_run0_eq : (box36647_14_gram1161_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_14_gram1162_run0 := by decide +kernel

private theorem box36647_14_gram1162_run : box36647_14_gram1161_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_14_gram1162_run0 :=
  box36647_14_gram1162_run0_eq

private def box36647_14_gram1162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1162_run0 0 0 4 6 (-52726045636846) false).map Grid.toRows)
private def box36647_14_gram1162_left : Option (Grid 11) := box36647_14_gram1162_leftRows.map Grid.ofRows
private theorem box36647_14_gram1162_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1162_run0 0 0 4 6 (-52726045636846) false = box36647_14_gram1162_left := by decide +kernel

private def box36647_14_gram1162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1162_run0 0 0 4 6 (-52726045636846) true).map Grid.toRows)
private def box36647_14_gram1162_right : Option (Grid 11) := box36647_14_gram1162_rightRows.map Grid.ofRows
private theorem box36647_14_gram1162_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1162_run0 0 0 4 6 (-52726045636846) true = box36647_14_gram1162_right := by decide +kernel

private def box36647_14_gram1163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1162_left.bind (run row36647Orientation.signs 2 0x42a66194))).map Grid.toRows)
private def box36647_14_gram1163_run0 : Option (Grid 11) := box36647_14_gram1163_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1163_run0_eq : (box36647_14_gram1162_left.bind (run row36647Orientation.signs 2 0x42a66194)) = box36647_14_gram1163_run0 := by decide +kernel

private theorem box36647_14_gram1163_run : box36647_14_gram1162_left.bind (run row36647Orientation.signs 2 0x42a66194) = box36647_14_gram1163_run0 :=
  box36647_14_gram1163_run0_eq

private def box36647_14_gram1163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1163_run0 0 0 5 6 (52726045636846) false).map Grid.toRows)
private def box36647_14_gram1163_left : Option (Grid 11) := box36647_14_gram1163_leftRows.map Grid.ofRows
private theorem box36647_14_gram1163_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1163_run0 0 0 5 6 (52726045636846) false = box36647_14_gram1163_left := by decide +kernel

private def box36647_14_gram1163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1163_run0 0 0 5 6 (52726045636846) true).map Grid.toRows)
private def box36647_14_gram1163_right : Option (Grid 11) := box36647_14_gram1163_rightRows.map Grid.ofRows
private theorem box36647_14_gram1163_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1163_run0 0 0 5 6 (52726045636846) true = box36647_14_gram1163_right := by decide +kernel

private def box36647_14_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1163_left.bind (run row36647Orientation.signs 2 0x654161a5))).map Grid.toRows)
private def box36647_14_gram1164_run0 : Option (Grid 11) := box36647_14_gram1164_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1164_run0_eq : (box36647_14_gram1163_left.bind (run row36647Orientation.signs 2 0x654161a5)) = box36647_14_gram1164_run0 := by decide +kernel

private theorem box36647_14_gram1164_run : box36647_14_gram1163_left.bind (run row36647Orientation.signs 2 0x654161a5) = box36647_14_gram1164_run0 :=
  box36647_14_gram1164_run0_eq

def box36647_14_gram1164 : Tree 11 := .close 2 0x654161a5
private theorem box36647_14_gram1164_checked : box36647_14_gram1164.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1163_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1164_run (by decide +kernel)

private def box36647_14_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1163_right.bind (run row36647Orientation.signs 4 0x21a6615221a6a265))).map Grid.toRows)
private def box36647_14_gram1165_run0 : Option (Grid 11) := box36647_14_gram1165_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1165_run0_eq : (box36647_14_gram1163_right.bind (run row36647Orientation.signs 4 0x21a6615221a6a265)) = box36647_14_gram1165_run0 := by decide +kernel

private theorem box36647_14_gram1165_run : box36647_14_gram1163_right.bind (run row36647Orientation.signs 4 0x21a6615221a6a265) = box36647_14_gram1165_run0 :=
  box36647_14_gram1165_run0_eq

private def box36647_14_gram1165_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1165_run0 0 0 4 5 (126695877778564) false).map Grid.toRows)
private def box36647_14_gram1165_left : Option (Grid 11) := box36647_14_gram1165_leftRows.map Grid.ofRows
private theorem box36647_14_gram1165_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1165_run0 0 0 4 5 (126695877778564) false = box36647_14_gram1165_left := by decide +kernel

private def box36647_14_gram1165_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1165_run0 0 0 4 5 (126695877778564) true).map Grid.toRows)
private def box36647_14_gram1165_right : Option (Grid 11) := box36647_14_gram1165_rightRows.map Grid.ofRows
private theorem box36647_14_gram1165_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1165_run0 0 0 4 5 (126695877778564) true = box36647_14_gram1165_right := by decide +kernel

private def box36647_14_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1165_left.bind (run row36647Orientation.signs 4 0x5462645265424251))).map Grid.toRows)
private def box36647_14_gram1166_run0 : Option (Grid 11) := box36647_14_gram1166_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1166_run0_eq : (box36647_14_gram1165_left.bind (run row36647Orientation.signs 4 0x5462645265424251)) = box36647_14_gram1166_run0 := by decide +kernel

private theorem box36647_14_gram1166_run : box36647_14_gram1165_left.bind (run row36647Orientation.signs 4 0x5462645265424251) = box36647_14_gram1166_run0 :=
  box36647_14_gram1166_run0_eq

def box36647_14_gram1166 : Tree 11 := .close 4 0x5462645265424251
private theorem box36647_14_gram1166_checked : box36647_14_gram1166.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1165_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1166_run (by decide +kernel)

private def box36647_14_gram1167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1165_right.bind (run row36647Orientation.signs 6 0x425142a621a661949154a451))).map Grid.toRows)
private def box36647_14_gram1167_run0 : Option (Grid 11) := box36647_14_gram1167_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1167_run0_eq : (box36647_14_gram1165_right.bind (run row36647Orientation.signs 6 0x425142a621a661949154a451)) = box36647_14_gram1167_run0 := by decide +kernel

private theorem box36647_14_gram1167_run : box36647_14_gram1165_right.bind (run row36647Orientation.signs 6 0x425142a621a661949154a451) = box36647_14_gram1167_run0 :=
  box36647_14_gram1167_run0_eq

def box36647_14_gram1167 : Tree 11 := .close 6 0x425142a621a661949154a451
private theorem box36647_14_gram1167_checked : box36647_14_gram1167.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1165_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1167_run (by decide +kernel)

def box36647_14_gram1165 : Tree 11 := .split 4 0x21a6615221a6a265 4 5 (126695877778564) box36647_14_gram1166 box36647_14_gram1167
private theorem box36647_14_gram1165_checked : box36647_14_gram1165.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1163_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1165_run box36647_14_gram1165_left_eq box36647_14_gram1165_right_eq box36647_14_gram1166_checked box36647_14_gram1167_checked

def box36647_14_gram1163 : Tree 11 := .split 2 0x42a66194 5 6 (52726045636846) box36647_14_gram1164 box36647_14_gram1165
private theorem box36647_14_gram1163_checked : box36647_14_gram1163.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1162_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1163_run box36647_14_gram1163_left_eq box36647_14_gram1163_right_eq box36647_14_gram1164_checked box36647_14_gram1165_checked

private def box36647_14_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1162_right.bind (run row36647Orientation.signs 6 0x65424251654142a621a66194))).map Grid.toRows)
private def box36647_14_gram1168_run0 : Option (Grid 11) := box36647_14_gram1168_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1168_run0_eq : (box36647_14_gram1162_right.bind (run row36647Orientation.signs 6 0x65424251654142a621a66194)) = box36647_14_gram1168_run0 := by decide +kernel

private theorem box36647_14_gram1168_run : box36647_14_gram1162_right.bind (run row36647Orientation.signs 6 0x65424251654142a621a66194) = box36647_14_gram1168_run0 :=
  box36647_14_gram1168_run0_eq

def box36647_14_gram1168 : Tree 11 := .close 6 0x65424251654142a621a66194
private theorem box36647_14_gram1168_checked : box36647_14_gram1168.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1162_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1168_run (by decide +kernel)

def box36647_14_gram1162 : Tree 11 := .split 1 0x9154 4 6 (-52726045636846) box36647_14_gram1163 box36647_14_gram1168
private theorem box36647_14_gram1162_checked : box36647_14_gram1162.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1161_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1162_run box36647_14_gram1162_left_eq box36647_14_gram1162_right_eq box36647_14_gram1163_checked box36647_14_gram1168_checked

private def box36647_14_gram1169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1161_right.bind (run row36647Orientation.signs 8 0x42519154954121505041915440519541504140515041a4514051))).map Grid.toRows)
private def box36647_14_gram1169_run0 : Option (Grid 11) := box36647_14_gram1169_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1169_run0_eq : (box36647_14_gram1161_right.bind (run row36647Orientation.signs 8 0x42519154954121505041915440519541504140515041a4514051)) = box36647_14_gram1169_run0 := by decide +kernel

private def box36647_14_gram1169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1169_run0.bind (run row36647Orientation.signs 5 0x42519154954121505041))).map Grid.toRows)
private def box36647_14_gram1169_run8 : Option (Grid 11) := box36647_14_gram1169_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1169_run8_eq : (box36647_14_gram1169_run0.bind (run row36647Orientation.signs 5 0x42519154954121505041)) = box36647_14_gram1169_run8 := by decide +kernel

private theorem box36647_14_gram1169_run : box36647_14_gram1161_right.bind (run row36647Orientation.signs 13 0x42519154954121505041915440519541504140515041a4514051) = box36647_14_gram1169_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x42519154954121505041915440519541504140515041a4514051 box36647_14_gram1169_run0_eq (box36647_14_gram1169_run8_eq)

private def box36647_14_gram1169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1169_run8 0 0 4 6 (-52726045636846) false).map Grid.toRows)
private def box36647_14_gram1169_left : Option (Grid 11) := box36647_14_gram1169_leftRows.map Grid.ofRows
private theorem box36647_14_gram1169_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1169_run8 0 0 4 6 (-52726045636846) false = box36647_14_gram1169_left := by decide +kernel

private def box36647_14_gram1169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1169_run8 0 0 4 6 (-52726045636846) true).map Grid.toRows)
private def box36647_14_gram1169_right : Option (Grid 11) := box36647_14_gram1169_rightRows.map Grid.ofRows
private theorem box36647_14_gram1169_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1169_run8 0 0 4 6 (-52726045636846) true = box36647_14_gram1169_right := by decide +kernel

private theorem box36647_14_gram1170_run : box36647_14_gram1169_left.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram1169_left :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram1169_left

private def box36647_14_gram1170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1169_left 0 0 5 6 (52726045636846) false).map Grid.toRows)
private def box36647_14_gram1170_left : Option (Grid 11) := box36647_14_gram1170_leftRows.map Grid.ofRows
private theorem box36647_14_gram1170_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1169_left 0 0 5 6 (52726045636846) false = box36647_14_gram1170_left := by decide +kernel

private def box36647_14_gram1170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1169_left 0 0 5 6 (52726045636846) true).map Grid.toRows)
private def box36647_14_gram1170_right : Option (Grid 11) := box36647_14_gram1170_rightRows.map Grid.ofRows
private theorem box36647_14_gram1170_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1169_left 0 0 5 6 (52726045636846) true = box36647_14_gram1170_right := by decide +kernel

private def box36647_14_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1170_left.bind (run row36647Orientation.signs 7 0x654161949164615465a261a5a265))).map Grid.toRows)
private def box36647_14_gram1171_run0 : Option (Grid 11) := box36647_14_gram1171_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1171_run0_eq : (box36647_14_gram1170_left.bind (run row36647Orientation.signs 7 0x654161949164615465a261a5a265)) = box36647_14_gram1171_run0 := by decide +kernel

private theorem box36647_14_gram1171_run : box36647_14_gram1170_left.bind (run row36647Orientation.signs 7 0x654161949164615465a261a5a265) = box36647_14_gram1171_run0 :=
  box36647_14_gram1171_run0_eq

def box36647_14_gram1171 : Tree 11 := .close 7 0x654161949164615465a261a5a265
private theorem box36647_14_gram1171_checked : box36647_14_gram1171.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1170_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1171_run (by decide +kernel)

private theorem box36647_14_gram1172_run : box36647_14_gram1170_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram1170_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram1170_right

private def box36647_14_gram1172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1170_right 0 0 4 5 (176009099206376) false).map Grid.toRows)
private def box36647_14_gram1172_left : Option (Grid 11) := box36647_14_gram1172_leftRows.map Grid.ofRows
private theorem box36647_14_gram1172_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1170_right 0 0 4 5 (176009099206376) false = box36647_14_gram1172_left := by decide +kernel

private def box36647_14_gram1172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1170_right 0 0 4 5 (176009099206376) true).map Grid.toRows)
private def box36647_14_gram1172_right : Option (Grid 11) := box36647_14_gram1172_rightRows.map Grid.ofRows
private theorem box36647_14_gram1172_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1170_right 0 0 4 5 (176009099206376) true = box36647_14_gram1172_right := by decide +kernel

private def box36647_14_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1172_left.bind (run row36647Orientation.signs 5 0x425142a621a661949154))).map Grid.toRows)
private def box36647_14_gram1173_run0 : Option (Grid 11) := box36647_14_gram1173_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1173_run0_eq : (box36647_14_gram1172_left.bind (run row36647Orientation.signs 5 0x425142a621a661949154)) = box36647_14_gram1173_run0 := by decide +kernel

private theorem box36647_14_gram1173_run : box36647_14_gram1172_left.bind (run row36647Orientation.signs 5 0x425142a621a661949154) = box36647_14_gram1173_run0 :=
  box36647_14_gram1173_run0_eq

def box36647_14_gram1173 : Tree 11 := .close 5 0x425142a621a661949154
private theorem box36647_14_gram1173_checked : box36647_14_gram1173.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1172_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1173_run (by decide +kernel)

private def box36647_14_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1172_right.bind (run row36647Orientation.signs 8 0x61a46194a164615221a691a46194a9649154a4519541))).map Grid.toRows)
private def box36647_14_gram1174_run0 : Option (Grid 11) := box36647_14_gram1174_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1174_run0_eq : (box36647_14_gram1172_right.bind (run row36647Orientation.signs 8 0x61a46194a164615221a691a46194a9649154a4519541)) = box36647_14_gram1174_run0 := by decide +kernel

private def box36647_14_gram1174_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1174_run0.bind (run row36647Orientation.signs 3 0x61a46194a164))).map Grid.toRows)
private def box36647_14_gram1174_run8 : Option (Grid 11) := box36647_14_gram1174_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1174_run8_eq : (box36647_14_gram1174_run0.bind (run row36647Orientation.signs 3 0x61a46194a164)) = box36647_14_gram1174_run8 := by decide +kernel

private theorem box36647_14_gram1174_run : box36647_14_gram1172_right.bind (run row36647Orientation.signs 11 0x61a46194a164615221a691a46194a9649154a4519541) = box36647_14_gram1174_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x61a46194a164615221a691a46194a9649154a4519541 box36647_14_gram1174_run0_eq (box36647_14_gram1174_run8_eq)

def box36647_14_gram1174 : Tree 11 := .close 11 0x61a46194a164615221a691a46194a9649154a4519541
private theorem box36647_14_gram1174_checked : box36647_14_gram1174.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1172_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1174_run (by decide +kernel)

def box36647_14_gram1172 : Tree 11 := .split 0 0x0 4 5 (176009099206376) box36647_14_gram1173 box36647_14_gram1174
private theorem box36647_14_gram1172_checked : box36647_14_gram1172.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1170_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1172_run box36647_14_gram1172_left_eq box36647_14_gram1172_right_eq box36647_14_gram1173_checked box36647_14_gram1174_checked

def box36647_14_gram1170 : Tree 11 := .split 0 0x0 5 6 (52726045636846) box36647_14_gram1171 box36647_14_gram1172
private theorem box36647_14_gram1170_checked : box36647_14_gram1170.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1169_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1170_run box36647_14_gram1170_left_eq box36647_14_gram1170_right_eq box36647_14_gram1171_checked box36647_14_gram1172_checked

private def box36647_14_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1169_right.bind (run row36647Orientation.signs 7 0x4251215054a6a4626542504242a6))).map Grid.toRows)
private def box36647_14_gram1175_run0 : Option (Grid 11) := box36647_14_gram1175_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1175_run0_eq : (box36647_14_gram1169_right.bind (run row36647Orientation.signs 7 0x4251215054a6a4626542504242a6)) = box36647_14_gram1175_run0 := by decide +kernel

private theorem box36647_14_gram1175_run : box36647_14_gram1169_right.bind (run row36647Orientation.signs 7 0x4251215054a6a4626542504242a6) = box36647_14_gram1175_run0 :=
  box36647_14_gram1175_run0_eq

def box36647_14_gram1175 : Tree 11 := .close 7 0x4251215054a6a4626542504242a6
private theorem box36647_14_gram1175_checked : box36647_14_gram1175.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1169_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1175_run (by decide +kernel)

def box36647_14_gram1169 : Tree 11 := .split 13 0x42519154954121505041915440519541504140515041a4514051 4 6 (-52726045636846) box36647_14_gram1170 box36647_14_gram1175
private theorem box36647_14_gram1169_checked : box36647_14_gram1169.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1161_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1169_run box36647_14_gram1169_left_eq box36647_14_gram1169_right_eq box36647_14_gram1170_checked box36647_14_gram1175_checked

def box36647_14_gram1161 : Tree 11 := .split 2 0x61a5a265 4 5 (151352488492470) box36647_14_gram1162 box36647_14_gram1169
private theorem box36647_14_gram1161_checked : box36647_14_gram1161.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1160_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1161_run box36647_14_gram1161_left_eq box36647_14_gram1161_right_eq box36647_14_gram1162_checked box36647_14_gram1169_checked

private def box36647_14_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1160_right.bind (run row36647Orientation.signs 1 0x9276))).map Grid.toRows)
private def box36647_14_gram1176_run0 : Option (Grid 11) := box36647_14_gram1176_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1176_run0_eq : (box36647_14_gram1160_right.bind (run row36647Orientation.signs 1 0x9276)) = box36647_14_gram1176_run0 := by decide +kernel

private theorem box36647_14_gram1176_run : box36647_14_gram1160_right.bind (run row36647Orientation.signs 1 0x9276) = box36647_14_gram1176_run0 :=
  box36647_14_gram1176_run0_eq

private def box36647_14_gram1176_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1176_run0 0 0 4 5 (151352488492470) false).map Grid.toRows)
private def box36647_14_gram1176_left : Option (Grid 11) := box36647_14_gram1176_leftRows.map Grid.ofRows
private theorem box36647_14_gram1176_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1176_run0 0 0 4 5 (151352488492470) false = box36647_14_gram1176_left := by decide +kernel

private def box36647_14_gram1176_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1176_run0 0 0 4 5 (151352488492470) true).map Grid.toRows)
private def box36647_14_gram1176_right : Option (Grid 11) := box36647_14_gram1176_rightRows.map Grid.ofRows
private theorem box36647_14_gram1176_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1176_run0 0 0 4 5 (151352488492470) true = box36647_14_gram1176_right := by decide +kernel

private theorem box36647_14_gram1177_run : box36647_14_gram1176_left.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram1176_left :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram1176_left

private def box36647_14_gram1177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1176_left 0 0 4 6 (-52726045636846) false).map Grid.toRows)
private def box36647_14_gram1177_left : Option (Grid 11) := box36647_14_gram1177_leftRows.map Grid.ofRows
private theorem box36647_14_gram1177_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1176_left 0 0 4 6 (-52726045636846) false = box36647_14_gram1177_left := by decide +kernel

private def box36647_14_gram1177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1176_left 0 0 4 6 (-52726045636846) true).map Grid.toRows)
private def box36647_14_gram1177_right : Option (Grid 11) := box36647_14_gram1177_rightRows.map Grid.ofRows
private theorem box36647_14_gram1177_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1176_left 0 0 4 6 (-52726045636846) true = box36647_14_gram1177_right := by decide +kernel

private theorem box36647_14_gram1178_run : box36647_14_gram1177_left.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram1177_left :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram1177_left

private def box36647_14_gram1178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1177_left 0 0 5 6 (151352488492470) false).map Grid.toRows)
private def box36647_14_gram1178_left : Option (Grid 11) := box36647_14_gram1178_leftRows.map Grid.ofRows
private theorem box36647_14_gram1178_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1177_left 0 0 5 6 (151352488492470) false = box36647_14_gram1178_left := by decide +kernel

private def box36647_14_gram1178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1177_left 0 0 5 6 (151352488492470) true).map Grid.toRows)
private def box36647_14_gram1178_right : Option (Grid 11) := box36647_14_gram1178_rightRows.map Grid.ofRows
private theorem box36647_14_gram1178_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1177_left 0 0 5 6 (151352488492470) true = box36647_14_gram1178_right := by decide +kernel

private def box36647_14_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1178_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_14_gram1179_run0 : Option (Grid 11) := box36647_14_gram1179_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1179_run0_eq : (box36647_14_gram1178_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_14_gram1179_run0 := by decide +kernel

private theorem box36647_14_gram1179_run : box36647_14_gram1178_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_14_gram1179_run0 :=
  box36647_14_gram1179_run0_eq

private def box36647_14_gram1179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1179_run0 0 0 4 5 (126695877778564) false).map Grid.toRows)
private def box36647_14_gram1179_left : Option (Grid 11) := box36647_14_gram1179_leftRows.map Grid.ofRows
private theorem box36647_14_gram1179_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1179_run0 0 0 4 5 (126695877778564) false = box36647_14_gram1179_left := by decide +kernel

private def box36647_14_gram1179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1179_run0 0 0 4 5 (126695877778564) true).map Grid.toRows)
private def box36647_14_gram1179_right : Option (Grid 11) := box36647_14_gram1179_rightRows.map Grid.ofRows
private theorem box36647_14_gram1179_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1179_run0 0 0 4 5 (126695877778564) true = box36647_14_gram1179_right := by decide +kernel

private def box36647_14_gram1180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1179_left.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_14_gram1180_run0 : Option (Grid 11) := box36647_14_gram1180_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1180_run0_eq : (box36647_14_gram1179_left.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_14_gram1180_run0 := by decide +kernel

private theorem box36647_14_gram1180_run : box36647_14_gram1179_left.bind (run row36647Orientation.signs 1 0x42a6) = box36647_14_gram1180_run0 :=
  box36647_14_gram1180_run0_eq

private def box36647_14_gram1180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1180_run0 0 0 5 6 (126695877778564) false).map Grid.toRows)
private def box36647_14_gram1180_left : Option (Grid 11) := box36647_14_gram1180_leftRows.map Grid.ofRows
private theorem box36647_14_gram1180_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1180_run0 0 0 5 6 (126695877778564) false = box36647_14_gram1180_left := by decide +kernel

private def box36647_14_gram1180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1180_run0 0 0 5 6 (126695877778564) true).map Grid.toRows)
private def box36647_14_gram1180_right : Option (Grid 11) := box36647_14_gram1180_rightRows.map Grid.ofRows
private theorem box36647_14_gram1180_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1180_run0 0 0 5 6 (126695877778564) true = box36647_14_gram1180_right := by decide +kernel

private def box36647_14_gram1181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1180_left.bind (run row36647Orientation.signs 4 0x425121a5a2654265))).map Grid.toRows)
private def box36647_14_gram1181_run0 : Option (Grid 11) := box36647_14_gram1181_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1181_run0_eq : (box36647_14_gram1180_left.bind (run row36647Orientation.signs 4 0x425121a5a2654265)) = box36647_14_gram1181_run0 := by decide +kernel

private theorem box36647_14_gram1181_run : box36647_14_gram1180_left.bind (run row36647Orientation.signs 4 0x425121a5a2654265) = box36647_14_gram1181_run0 :=
  box36647_14_gram1181_run0_eq

def box36647_14_gram1181 : Tree 11 := .close 4 0x425121a5a2654265
private theorem box36647_14_gram1181_checked : box36647_14_gram1181.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1180_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1181_run (by decide +kernel)

private def box36647_14_gram1182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1180_right.bind (run row36647Orientation.signs 4 0x425121a5a2654265))).map Grid.toRows)
private def box36647_14_gram1182_run0 : Option (Grid 11) := box36647_14_gram1182_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1182_run0_eq : (box36647_14_gram1180_right.bind (run row36647Orientation.signs 4 0x425121a5a2654265)) = box36647_14_gram1182_run0 := by decide +kernel

private theorem box36647_14_gram1182_run : box36647_14_gram1180_right.bind (run row36647Orientation.signs 4 0x425121a5a2654265) = box36647_14_gram1182_run0 :=
  box36647_14_gram1182_run0_eq

def box36647_14_gram1182 : Tree 11 := .close 4 0x425121a5a2654265
private theorem box36647_14_gram1182_checked : box36647_14_gram1182.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1180_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1182_run (by decide +kernel)

def box36647_14_gram1180 : Tree 11 := .split 1 0x42a6 5 6 (126695877778564) box36647_14_gram1181 box36647_14_gram1182
private theorem box36647_14_gram1180_checked : box36647_14_gram1180.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1179_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1180_run box36647_14_gram1180_left_eq box36647_14_gram1180_right_eq box36647_14_gram1181_checked box36647_14_gram1182_checked

private def box36647_14_gram1183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1179_right.bind (run row36647Orientation.signs 8 0x62a5a2646452425121a6619491546152215042a69564a4515041))).map Grid.toRows)
private def box36647_14_gram1183_run0 : Option (Grid 11) := box36647_14_gram1183_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1183_run0_eq : (box36647_14_gram1179_right.bind (run row36647Orientation.signs 8 0x62a5a2646452425121a6619491546152215042a69564a4515041)) = box36647_14_gram1183_run0 := by decide +kernel

private def box36647_14_gram1183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1183_run0.bind (run row36647Orientation.signs 5 0x62a5a2646452425121a6))).map Grid.toRows)
private def box36647_14_gram1183_run8 : Option (Grid 11) := box36647_14_gram1183_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1183_run8_eq : (box36647_14_gram1183_run0.bind (run row36647Orientation.signs 5 0x62a5a2646452425121a6)) = box36647_14_gram1183_run8 := by decide +kernel

private theorem box36647_14_gram1183_run : box36647_14_gram1179_right.bind (run row36647Orientation.signs 13 0x62a5a2646452425121a6619491546152215042a69564a4515041) = box36647_14_gram1183_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x62a5a2646452425121a6619491546152215042a69564a4515041 box36647_14_gram1183_run0_eq (box36647_14_gram1183_run8_eq)

def box36647_14_gram1183 : Tree 11 := .close 13 0x62a5a2646452425121a6619491546152215042a69564a4515041
private theorem box36647_14_gram1183_checked : box36647_14_gram1183.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1179_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1183_run (by decide +kernel)

def box36647_14_gram1179 : Tree 11 := .split 1 0xa265 4 5 (126695877778564) box36647_14_gram1180 box36647_14_gram1183
private theorem box36647_14_gram1179_checked : box36647_14_gram1179.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1178_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1179_run box36647_14_gram1179_left_eq box36647_14_gram1179_right_eq box36647_14_gram1180_checked box36647_14_gram1183_checked

private def box36647_14_gram1184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1178_right.bind (run row36647Orientation.signs 8 0x215050626052506260525062605242969276a265506276526052))).map Grid.toRows)
private def box36647_14_gram1184_run0 : Option (Grid 11) := box36647_14_gram1184_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1184_run0_eq : (box36647_14_gram1178_right.bind (run row36647Orientation.signs 8 0x215050626052506260525062605242969276a265506276526052)) = box36647_14_gram1184_run0 := by decide +kernel

private def box36647_14_gram1184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1184_run0.bind (run row36647Orientation.signs 5 0x21505062605250626052))).map Grid.toRows)
private def box36647_14_gram1184_run8 : Option (Grid 11) := box36647_14_gram1184_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1184_run8_eq : (box36647_14_gram1184_run0.bind (run row36647Orientation.signs 5 0x21505062605250626052)) = box36647_14_gram1184_run8 := by decide +kernel

private theorem box36647_14_gram1184_run : box36647_14_gram1178_right.bind (run row36647Orientation.signs 13 0x215050626052506260525062605242969276a265506276526052) = box36647_14_gram1184_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x215050626052506260525062605242969276a265506276526052 box36647_14_gram1184_run0_eq (box36647_14_gram1184_run8_eq)

private def box36647_14_gram1184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1184_run8 0 0 4 5 (126695877778564) false).map Grid.toRows)
private def box36647_14_gram1184_left : Option (Grid 11) := box36647_14_gram1184_leftRows.map Grid.ofRows
private theorem box36647_14_gram1184_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1184_run8 0 0 4 5 (126695877778564) false = box36647_14_gram1184_left := by decide +kernel

private def box36647_14_gram1184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1184_run8 0 0 4 5 (126695877778564) true).map Grid.toRows)
private def box36647_14_gram1184_right : Option (Grid 11) := box36647_14_gram1184_rightRows.map Grid.ofRows
private theorem box36647_14_gram1184_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1184_run8 0 0 4 5 (126695877778564) true = box36647_14_gram1184_right := by decide +kernel

private def box36647_14_gram1185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1184_left.bind (run row36647Orientation.signs 8 0x6472746276424251429621a5a264a45292a14251429721a5a964a26491547462a4524251429721a59574a2647462a4524251429721a5a2647462a4524251429721a5a2647462a4524297a2647462a4524297a2647462a452429774624251))).map Grid.toRows)
private def box36647_14_gram1185_run0 : Option (Grid 11) := box36647_14_gram1185_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1185_run0_eq : (box36647_14_gram1184_left.bind (run row36647Orientation.signs 8 0x6472746276424251429621a5a264a45292a14251429721a5a964a26491547462a4524251429721a59574a2647462a4524251429721a5a2647462a4524251429721a5a2647462a4524297a2647462a4524297a2647462a452429774624251)) = box36647_14_gram1185_run0 := by decide +kernel

private def box36647_14_gram1185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1185_run0.bind (run row36647Orientation.signs 8 0x6472746276424251429621a5a264a45292a14251429721a5a964a26491547462a4524251429721a59574a2647462a4524251429721a5a2647462a4524251429721a5a2647462a4524297a2647462))).map Grid.toRows)
private def box36647_14_gram1185_run8 : Option (Grid 11) := box36647_14_gram1185_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1185_run8_eq : (box36647_14_gram1185_run0.bind (run row36647Orientation.signs 8 0x6472746276424251429621a5a264a45292a14251429721a5a964a26491547462a4524251429721a59574a2647462a4524251429721a5a2647462a4524251429721a5a2647462a4524297a2647462)) = box36647_14_gram1185_run8 := by decide +kernel

private def box36647_14_gram1185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1185_run8.bind (run row36647Orientation.signs 8 0x6472746276424251429621a5a264a45292a14251429721a5a964a26491547462a4524251429721a59574a2647462a4524251429721a5a2647462a4524251))).map Grid.toRows)
private def box36647_14_gram1185_run16 : Option (Grid 11) := box36647_14_gram1185_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1185_run16_eq : (box36647_14_gram1185_run8.bind (run row36647Orientation.signs 8 0x6472746276424251429621a5a264a45292a14251429721a5a964a26491547462a4524251429721a59574a2647462a4524251429721a5a2647462a4524251)) = box36647_14_gram1185_run16 := by decide +kernel

private def box36647_14_gram1185_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1185_run16.bind (run row36647Orientation.signs 8 0x6472746276424251429621a5a264a45292a14251429721a5a964a26491547462a4524251429721a59574a2647462))).map Grid.toRows)
private def box36647_14_gram1185_run24 : Option (Grid 11) := box36647_14_gram1185_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1185_run24_eq : (box36647_14_gram1185_run16.bind (run row36647Orientation.signs 8 0x6472746276424251429621a5a264a45292a14251429721a5a964a26491547462a4524251429721a59574a2647462)) = box36647_14_gram1185_run24 := by decide +kernel

private def box36647_14_gram1185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1185_run24.bind (run row36647Orientation.signs 8 0x6472746276424251429621a5a264a45292a14251429721a5a964a2649154))).map Grid.toRows)
private def box36647_14_gram1185_run32 : Option (Grid 11) := box36647_14_gram1185_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1185_run32_eq : (box36647_14_gram1185_run24.bind (run row36647Orientation.signs 8 0x6472746276424251429621a5a264a45292a14251429721a5a964a2649154)) = box36647_14_gram1185_run32 := by decide +kernel

private def box36647_14_gram1185_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1185_run32.bind (run row36647Orientation.signs 7 0x6472746276424251429621a5a264))).map Grid.toRows)
private def box36647_14_gram1185_run40 : Option (Grid 11) := box36647_14_gram1185_run40Rows.map Grid.ofRows
private theorem box36647_14_gram1185_run40_eq : (box36647_14_gram1185_run32.bind (run row36647Orientation.signs 7 0x6472746276424251429621a5a264)) = box36647_14_gram1185_run40 := by decide +kernel

private theorem box36647_14_gram1185_run : box36647_14_gram1184_left.bind (run row36647Orientation.signs 47 0x6472746276424251429621a5a264a45292a14251429721a5a964a26491547462a4524251429721a59574a2647462a4524251429721a5a2647462a4524251429721a5a2647462a4524297a2647462a4524297a2647462a452429774624251) = box36647_14_gram1185_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x6472746276424251429621a5a264a45292a14251429721a5a964a26491547462a4524251429721a59574a2647462a4524251429721a5a2647462a4524251429721a5a2647462a4524297a2647462a4524297a2647462a452429774624251 box36647_14_gram1185_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x6472746276424251429621a5a264a45292a14251429721a5a964a26491547462a4524251429721a59574a2647462a4524251429721a5a2647462a4524251429721a5a2647462a4524297a2647462 box36647_14_gram1185_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x6472746276424251429621a5a264a45292a14251429721a5a964a26491547462a4524251429721a59574a2647462a4524251429721a5a2647462a4524251 box36647_14_gram1185_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x6472746276424251429621a5a264a45292a14251429721a5a964a26491547462a4524251429721a59574a2647462 box36647_14_gram1185_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x6472746276424251429621a5a264a45292a14251429721a5a964a2649154 box36647_14_gram1185_run32_eq (box36647_14_gram1185_run40_eq)))))

def box36647_14_gram1185 : Tree 11 := .close 47 0x6472746276424251429621a5a264a45292a14251429721a5a964a26491547462a4524251429721a59574a2647462a4524251429721a5a2647462a4524251429721a5a2647462a4524297a2647462a4524297a2647462a452429774624251
private theorem box36647_14_gram1185_checked : box36647_14_gram1185.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1184_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1185_run (by decide +kernel)

private def box36647_14_gram1186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1184_right.bind (run row36647Orientation.signs 8 0x76424251427642a521a47694a26464727462a452425142a521a5a26442a5a264a4514251))).map Grid.toRows)
private def box36647_14_gram1186_run0 : Option (Grid 11) := box36647_14_gram1186_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1186_run0_eq : (box36647_14_gram1184_right.bind (run row36647Orientation.signs 8 0x76424251427642a521a47694a26464727462a452425142a521a5a26442a5a264a4514251)) = box36647_14_gram1186_run0 := by decide +kernel

private def box36647_14_gram1186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1186_run0.bind (run row36647Orientation.signs 8 0x76424251427642a521a47694a26464727462a452))).map Grid.toRows)
private def box36647_14_gram1186_run8 : Option (Grid 11) := box36647_14_gram1186_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1186_run8_eq : (box36647_14_gram1186_run0.bind (run row36647Orientation.signs 8 0x76424251427642a521a47694a26464727462a452)) = box36647_14_gram1186_run8 := by decide +kernel

private def box36647_14_gram1186_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1186_run8.bind (run row36647Orientation.signs 2 0x76424251))).map Grid.toRows)
private def box36647_14_gram1186_run16 : Option (Grid 11) := box36647_14_gram1186_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1186_run16_eq : (box36647_14_gram1186_run8.bind (run row36647Orientation.signs 2 0x76424251)) = box36647_14_gram1186_run16 := by decide +kernel

private theorem box36647_14_gram1186_run : box36647_14_gram1184_right.bind (run row36647Orientation.signs 18 0x76424251427642a521a47694a26464727462a452425142a521a5a26442a5a264a4514251) = box36647_14_gram1186_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x76424251427642a521a47694a26464727462a452425142a521a5a26442a5a264a4514251 box36647_14_gram1186_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x76424251427642a521a47694a26464727462a452 box36647_14_gram1186_run8_eq (box36647_14_gram1186_run16_eq))

def box36647_14_gram1186 : Tree 11 := .close 18 0x76424251427642a521a47694a26464727462a452425142a521a5a26442a5a264a4514251
private theorem box36647_14_gram1186_checked : box36647_14_gram1186.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1184_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1186_run (by decide +kernel)

def box36647_14_gram1184 : Tree 11 := .split 13 0x215050626052506260525062605242969276a265506276526052 4 5 (126695877778564) box36647_14_gram1185 box36647_14_gram1186
private theorem box36647_14_gram1184_checked : box36647_14_gram1184.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1178_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1184_run box36647_14_gram1184_left_eq box36647_14_gram1184_right_eq box36647_14_gram1185_checked box36647_14_gram1186_checked

def box36647_14_gram1178 : Tree 11 := .split 0 0x0 5 6 (151352488492470) box36647_14_gram1179 box36647_14_gram1184
private theorem box36647_14_gram1178_checked : box36647_14_gram1178.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1177_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1178_run box36647_14_gram1178_left_eq box36647_14_gram1178_right_eq box36647_14_gram1179_checked box36647_14_gram1184_checked

private theorem box36647_14_gram1187_run : box36647_14_gram1177_right.bind (run row36647Orientation.signs 0 0x0) = box36647_14_gram1177_right :=
  run_from_zero row36647Orientation.signs 0 box36647_14_gram1177_right

private def box36647_14_gram1187_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1177_right 0 0 5 6 (151352488492470) false).map Grid.toRows)
private def box36647_14_gram1187_left : Option (Grid 11) := box36647_14_gram1187_leftRows.map Grid.ofRows
private theorem box36647_14_gram1187_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1177_right 0 0 5 6 (151352488492470) false = box36647_14_gram1187_left := by decide +kernel

private def box36647_14_gram1187_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1177_right 0 0 5 6 (151352488492470) true).map Grid.toRows)
private def box36647_14_gram1187_right : Option (Grid 11) := box36647_14_gram1187_rightRows.map Grid.ofRows
private theorem box36647_14_gram1187_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1177_right 0 0 5 6 (151352488492470) true = box36647_14_gram1187_right := by decide +kernel

private def box36647_14_gram1188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1187_left.bind (run row36647Orientation.signs 8 0x425121a5a26542656542425142a6a265))).map Grid.toRows)
private def box36647_14_gram1188_run0 : Option (Grid 11) := box36647_14_gram1188_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1188_run0_eq : (box36647_14_gram1187_left.bind (run row36647Orientation.signs 8 0x425121a5a26542656542425142a6a265)) = box36647_14_gram1188_run0 := by decide +kernel

private theorem box36647_14_gram1188_run : box36647_14_gram1187_left.bind (run row36647Orientation.signs 8 0x425121a5a26542656542425142a6a265) = box36647_14_gram1188_run0 :=
  box36647_14_gram1188_run0_eq

def box36647_14_gram1188 : Tree 11 := .close 8 0x425121a5a26542656542425142a6a265
private theorem box36647_14_gram1188_checked : box36647_14_gram1188.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1187_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1188_run (by decide +kernel)

private def box36647_14_gram1189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1187_right.bind (run row36647Orientation.signs 8 0x429692764276746276424251429621a5a2657652))).map Grid.toRows)
private def box36647_14_gram1189_run0 : Option (Grid 11) := box36647_14_gram1189_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1189_run0_eq : (box36647_14_gram1187_right.bind (run row36647Orientation.signs 8 0x429692764276746276424251429621a5a2657652)) = box36647_14_gram1189_run0 := by decide +kernel

private def box36647_14_gram1189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1189_run0.bind (run row36647Orientation.signs 2 0x42969276))).map Grid.toRows)
private def box36647_14_gram1189_run8 : Option (Grid 11) := box36647_14_gram1189_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1189_run8_eq : (box36647_14_gram1189_run0.bind (run row36647Orientation.signs 2 0x42969276)) = box36647_14_gram1189_run8 := by decide +kernel

private theorem box36647_14_gram1189_run : box36647_14_gram1187_right.bind (run row36647Orientation.signs 10 0x429692764276746276424251429621a5a2657652) = box36647_14_gram1189_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x429692764276746276424251429621a5a2657652 box36647_14_gram1189_run0_eq (box36647_14_gram1189_run8_eq)

def box36647_14_gram1189 : Tree 11 := .close 10 0x429692764276746276424251429621a5a2657652
private theorem box36647_14_gram1189_checked : box36647_14_gram1189.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1187_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1189_run (by decide +kernel)

def box36647_14_gram1187 : Tree 11 := .split 0 0x0 5 6 (151352488492470) box36647_14_gram1188 box36647_14_gram1189
private theorem box36647_14_gram1187_checked : box36647_14_gram1187.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1177_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1187_run box36647_14_gram1187_left_eq box36647_14_gram1187_right_eq box36647_14_gram1188_checked box36647_14_gram1189_checked

def box36647_14_gram1177 : Tree 11 := .split 0 0x0 4 6 (-52726045636846) box36647_14_gram1178 box36647_14_gram1187
private theorem box36647_14_gram1177_checked : box36647_14_gram1177.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1176_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1177_run box36647_14_gram1177_left_eq box36647_14_gram1177_right_eq box36647_14_gram1178_checked box36647_14_gram1187_checked

private def box36647_14_gram1190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1176_right.bind (run row36647Orientation.signs 8 0x425121504051504140515041a45140515041))).map Grid.toRows)
private def box36647_14_gram1190_run0 : Option (Grid 11) := box36647_14_gram1190_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1190_run0_eq : (box36647_14_gram1176_right.bind (run row36647Orientation.signs 8 0x425121504051504140515041a45140515041)) = box36647_14_gram1190_run0 := by decide +kernel

private def box36647_14_gram1190_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1190_run0.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_14_gram1190_run8 : Option (Grid 11) := box36647_14_gram1190_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1190_run8_eq : (box36647_14_gram1190_run0.bind (run row36647Orientation.signs 1 0x4251)) = box36647_14_gram1190_run8 := by decide +kernel

private theorem box36647_14_gram1190_run : box36647_14_gram1176_right.bind (run row36647Orientation.signs 9 0x425121504051504140515041a45140515041) = box36647_14_gram1190_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x425121504051504140515041a45140515041 box36647_14_gram1190_run0_eq (box36647_14_gram1190_run8_eq)

private def box36647_14_gram1190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1190_run8 0 0 4 6 (-52726045636846) false).map Grid.toRows)
private def box36647_14_gram1190_left : Option (Grid 11) := box36647_14_gram1190_leftRows.map Grid.ofRows
private theorem box36647_14_gram1190_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1190_run8 0 0 4 6 (-52726045636846) false = box36647_14_gram1190_left := by decide +kernel

private def box36647_14_gram1190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1190_run8 0 0 4 6 (-52726045636846) true).map Grid.toRows)
private def box36647_14_gram1190_right : Option (Grid 11) := box36647_14_gram1190_rightRows.map Grid.ofRows
private theorem box36647_14_gram1190_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1190_run8 0 0 4 6 (-52726045636846) true = box36647_14_gram1190_right := by decide +kernel

private def box36647_14_gram1191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1190_left.bind (run row36647Orientation.signs 2 0xa9649564))).map Grid.toRows)
private def box36647_14_gram1191_run0 : Option (Grid 11) := box36647_14_gram1191_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1191_run0_eq : (box36647_14_gram1190_left.bind (run row36647Orientation.signs 2 0xa9649564)) = box36647_14_gram1191_run0 := by decide +kernel

private theorem box36647_14_gram1191_run : box36647_14_gram1190_left.bind (run row36647Orientation.signs 2 0xa9649564) = box36647_14_gram1191_run0 :=
  box36647_14_gram1191_run0_eq

private def box36647_14_gram1191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1191_run0 0 0 5 6 (151352488492470) false).map Grid.toRows)
private def box36647_14_gram1191_left : Option (Grid 11) := box36647_14_gram1191_leftRows.map Grid.ofRows
private theorem box36647_14_gram1191_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1191_run0 0 0 5 6 (151352488492470) false = box36647_14_gram1191_left := by decide +kernel

private def box36647_14_gram1191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1191_run0 0 0 5 6 (151352488492470) true).map Grid.toRows)
private def box36647_14_gram1191_right : Option (Grid 11) := box36647_14_gram1191_rightRows.map Grid.ofRows
private theorem box36647_14_gram1191_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1191_run0 0 0 5 6 (151352488492470) true = box36647_14_gram1191_right := by decide +kernel

private def box36647_14_gram1192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1191_left.bind (run row36647Orientation.signs 3 0x42a6a2656152))).map Grid.toRows)
private def box36647_14_gram1192_run0 : Option (Grid 11) := box36647_14_gram1192_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1192_run0_eq : (box36647_14_gram1191_left.bind (run row36647Orientation.signs 3 0x42a6a2656152)) = box36647_14_gram1192_run0 := by decide +kernel

private theorem box36647_14_gram1192_run : box36647_14_gram1191_left.bind (run row36647Orientation.signs 3 0x42a6a2656152) = box36647_14_gram1192_run0 :=
  box36647_14_gram1192_run0_eq

private def box36647_14_gram1192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1192_run0 0 0 4 5 (176009099206376) false).map Grid.toRows)
private def box36647_14_gram1192_left : Option (Grid 11) := box36647_14_gram1192_leftRows.map Grid.ofRows
private theorem box36647_14_gram1192_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1192_run0 0 0 4 5 (176009099206376) false = box36647_14_gram1192_left := by decide +kernel

private def box36647_14_gram1192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1192_run0 0 0 4 5 (176009099206376) true).map Grid.toRows)
private def box36647_14_gram1192_right : Option (Grid 11) := box36647_14_gram1192_rightRows.map Grid.ofRows
private theorem box36647_14_gram1192_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1192_run0 0 0 4 5 (176009099206376) true = box36647_14_gram1192_right := by decide +kernel

private def box36647_14_gram1193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1192_left.bind (run row36647Orientation.signs 8 0xa164a46261526542425121a991a46194a96191a461949154))).map Grid.toRows)
private def box36647_14_gram1193_run0 : Option (Grid 11) := box36647_14_gram1193_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1193_run0_eq : (box36647_14_gram1192_left.bind (run row36647Orientation.signs 8 0xa164a46261526542425121a991a46194a96191a461949154)) = box36647_14_gram1193_run0 := by decide +kernel

private def box36647_14_gram1193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1193_run0.bind (run row36647Orientation.signs 4 0xa164a46261526542))).map Grid.toRows)
private def box36647_14_gram1193_run8 : Option (Grid 11) := box36647_14_gram1193_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1193_run8_eq : (box36647_14_gram1193_run0.bind (run row36647Orientation.signs 4 0xa164a46261526542)) = box36647_14_gram1193_run8 := by decide +kernel

private theorem box36647_14_gram1193_run : box36647_14_gram1192_left.bind (run row36647Orientation.signs 12 0xa164a46261526542425121a991a46194a96191a461949154) = box36647_14_gram1193_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0xa164a46261526542425121a991a46194a96191a461949154 box36647_14_gram1193_run0_eq (box36647_14_gram1193_run8_eq)

def box36647_14_gram1193 : Tree 11 := .close 12 0xa164a46261526542425121a991a46194a96191a461949154
private theorem box36647_14_gram1193_checked : box36647_14_gram1193.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1192_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1193_run (by decide +kernel)

private def box36647_14_gram1194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1192_right.bind (run row36647Orientation.signs 8 0xa164615221a661a461949154a4519541))).map Grid.toRows)
private def box36647_14_gram1194_run0 : Option (Grid 11) := box36647_14_gram1194_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1194_run0_eq : (box36647_14_gram1192_right.bind (run row36647Orientation.signs 8 0xa164615221a661a461949154a4519541)) = box36647_14_gram1194_run0 := by decide +kernel

private theorem box36647_14_gram1194_run : box36647_14_gram1192_right.bind (run row36647Orientation.signs 8 0xa164615221a661a461949154a4519541) = box36647_14_gram1194_run0 :=
  box36647_14_gram1194_run0_eq

def box36647_14_gram1194 : Tree 11 := .close 8 0xa164615221a661a461949154a4519541
private theorem box36647_14_gram1194_checked : box36647_14_gram1194.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1192_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1194_run (by decide +kernel)

def box36647_14_gram1192 : Tree 11 := .split 3 0x42a6a2656152 4 5 (176009099206376) box36647_14_gram1193 box36647_14_gram1194
private theorem box36647_14_gram1192_checked : box36647_14_gram1192.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1191_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1192_run box36647_14_gram1192_left_eq box36647_14_gram1192_right_eq box36647_14_gram1193_checked box36647_14_gram1194_checked

private def box36647_14_gram1195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1191_right.bind (run row36647Orientation.signs 6 0x427642a57465a26576526152))).map Grid.toRows)
private def box36647_14_gram1195_run0 : Option (Grid 11) := box36647_14_gram1195_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1195_run0_eq : (box36647_14_gram1191_right.bind (run row36647Orientation.signs 6 0x427642a57465a26576526152)) = box36647_14_gram1195_run0 := by decide +kernel

private theorem box36647_14_gram1195_run : box36647_14_gram1191_right.bind (run row36647Orientation.signs 6 0x427642a57465a26576526152) = box36647_14_gram1195_run0 :=
  box36647_14_gram1195_run0_eq

private def box36647_14_gram1195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1195_run0 0 0 4 5 (176009099206376) false).map Grid.toRows)
private def box36647_14_gram1195_left : Option (Grid 11) := box36647_14_gram1195_leftRows.map Grid.ofRows
private theorem box36647_14_gram1195_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1195_run0 0 0 4 5 (176009099206376) false = box36647_14_gram1195_left := by decide +kernel

private def box36647_14_gram1195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1195_run0 0 0 4 5 (176009099206376) true).map Grid.toRows)
private def box36647_14_gram1195_right : Option (Grid 11) := box36647_14_gram1195_rightRows.map Grid.ofRows
private theorem box36647_14_gram1195_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1195_run0 0 0 4 5 (176009099206376) true = box36647_14_gram1195_right := by decide +kernel

private def box36647_14_gram1196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1195_left.bind (run row36647Orientation.signs 8 0x432042a532a4a26443727462a452425121a4a2644251))).map Grid.toRows)
private def box36647_14_gram1196_run0 : Option (Grid 11) := box36647_14_gram1196_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1196_run0_eq : (box36647_14_gram1195_left.bind (run row36647Orientation.signs 8 0x432042a532a4a26443727462a452425121a4a2644251)) = box36647_14_gram1196_run0 := by decide +kernel

private def box36647_14_gram1196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1196_run0.bind (run row36647Orientation.signs 3 0x432042a532a4))).map Grid.toRows)
private def box36647_14_gram1196_run8 : Option (Grid 11) := box36647_14_gram1196_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1196_run8_eq : (box36647_14_gram1196_run0.bind (run row36647Orientation.signs 3 0x432042a532a4)) = box36647_14_gram1196_run8 := by decide +kernel

private theorem box36647_14_gram1196_run : box36647_14_gram1195_left.bind (run row36647Orientation.signs 11 0x432042a532a4a26443727462a452425121a4a2644251) = box36647_14_gram1196_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x432042a532a4a26443727462a452425121a4a2644251 box36647_14_gram1196_run0_eq (box36647_14_gram1196_run8_eq)

def box36647_14_gram1196 : Tree 11 := .close 11 0x432042a532a4a26443727462a452425121a4a2644251
private theorem box36647_14_gram1196_checked : box36647_14_gram1196.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1195_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1196_run (by decide +kernel)

private def box36647_14_gram1197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1195_right.bind (run row36647Orientation.signs 8 0xa14242a14251a241a42142a5216561a421a461949154a4519541))).map Grid.toRows)
private def box36647_14_gram1197_run0 : Option (Grid 11) := box36647_14_gram1197_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1197_run0_eq : (box36647_14_gram1195_right.bind (run row36647Orientation.signs 8 0xa14242a14251a241a42142a5216561a421a461949154a4519541)) = box36647_14_gram1197_run0 := by decide +kernel

private def box36647_14_gram1197_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1197_run0.bind (run row36647Orientation.signs 5 0xa14242a14251a241a421))).map Grid.toRows)
private def box36647_14_gram1197_run8 : Option (Grid 11) := box36647_14_gram1197_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1197_run8_eq : (box36647_14_gram1197_run0.bind (run row36647Orientation.signs 5 0xa14242a14251a241a421)) = box36647_14_gram1197_run8 := by decide +kernel

private theorem box36647_14_gram1197_run : box36647_14_gram1195_right.bind (run row36647Orientation.signs 13 0xa14242a14251a241a42142a5216561a421a461949154a4519541) = box36647_14_gram1197_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0xa14242a14251a241a42142a5216561a421a461949154a4519541 box36647_14_gram1197_run0_eq (box36647_14_gram1197_run8_eq)

def box36647_14_gram1197 : Tree 11 := .close 13 0xa14242a14251a241a42142a5216561a421a461949154a4519541
private theorem box36647_14_gram1197_checked : box36647_14_gram1197.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1195_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1197_run (by decide +kernel)

def box36647_14_gram1195 : Tree 11 := .split 6 0x427642a57465a26576526152 4 5 (176009099206376) box36647_14_gram1196 box36647_14_gram1197
private theorem box36647_14_gram1195_checked : box36647_14_gram1195.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1191_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1195_run box36647_14_gram1195_left_eq box36647_14_gram1195_right_eq box36647_14_gram1196_checked box36647_14_gram1197_checked

def box36647_14_gram1191 : Tree 11 := .split 2 0xa9649564 5 6 (151352488492470) box36647_14_gram1192 box36647_14_gram1195
private theorem box36647_14_gram1191_checked : box36647_14_gram1191.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1190_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1191_run box36647_14_gram1191_left_eq box36647_14_gram1191_right_eq box36647_14_gram1192_checked box36647_14_gram1195_checked

private def box36647_14_gram1198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1190_right.bind (run row36647Orientation.signs 6 0x619491549541915495419564))).map Grid.toRows)
private def box36647_14_gram1198_run0 : Option (Grid 11) := box36647_14_gram1198_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1198_run0_eq : (box36647_14_gram1190_right.bind (run row36647Orientation.signs 6 0x619491549541915495419564)) = box36647_14_gram1198_run0 := by decide +kernel

private theorem box36647_14_gram1198_run : box36647_14_gram1190_right.bind (run row36647Orientation.signs 6 0x619491549541915495419564) = box36647_14_gram1198_run0 :=
  box36647_14_gram1198_run0_eq

private def box36647_14_gram1198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1198_run0 0 0 5 6 (151352488492470) false).map Grid.toRows)
private def box36647_14_gram1198_left : Option (Grid 11) := box36647_14_gram1198_leftRows.map Grid.ofRows
private theorem box36647_14_gram1198_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1198_run0 0 0 5 6 (151352488492470) false = box36647_14_gram1198_left := by decide +kernel

private def box36647_14_gram1198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1198_run0 0 0 5 6 (151352488492470) true).map Grid.toRows)
private def box36647_14_gram1198_right : Option (Grid 11) := box36647_14_gram1198_rightRows.map Grid.ofRows
private theorem box36647_14_gram1198_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1198_run0 0 0 5 6 (151352488492470) true = box36647_14_gram1198_right := by decide +kernel

private def box36647_14_gram1199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1198_left.bind (run row36647Orientation.signs 8 0x6452654254a1a4614251215042a661a4619464525042a46142a6a2656152))).map Grid.toRows)
private def box36647_14_gram1199_run0 : Option (Grid 11) := box36647_14_gram1199_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1199_run0_eq : (box36647_14_gram1198_left.bind (run row36647Orientation.signs 8 0x6452654254a1a4614251215042a661a4619464525042a46142a6a2656152)) = box36647_14_gram1199_run0 := by decide +kernel

private def box36647_14_gram1199_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1199_run0.bind (run row36647Orientation.signs 7 0x6452654254a1a4614251215042a6))).map Grid.toRows)
private def box36647_14_gram1199_run8 : Option (Grid 11) := box36647_14_gram1199_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1199_run8_eq : (box36647_14_gram1199_run0.bind (run row36647Orientation.signs 7 0x6452654254a1a4614251215042a6)) = box36647_14_gram1199_run8 := by decide +kernel

private theorem box36647_14_gram1199_run : box36647_14_gram1198_left.bind (run row36647Orientation.signs 15 0x6452654254a1a4614251215042a661a4619464525042a46142a6a2656152) = box36647_14_gram1199_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x6452654254a1a4614251215042a661a4619464525042a46142a6a2656152 box36647_14_gram1199_run0_eq (box36647_14_gram1199_run8_eq)

def box36647_14_gram1199 : Tree 11 := .close 15 0x6452654254a1a4614251215042a661a4619464525042a46142a6a2656152
private theorem box36647_14_gram1199_checked : box36647_14_gram1199.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1198_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1199_run (by decide +kernel)

private def box36647_14_gram1200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1198_right.bind (run row36647Orientation.signs 8 0xa24121a4a4524251427642a521a5a264749642a5a2657652))).map Grid.toRows)
private def box36647_14_gram1200_run0 : Option (Grid 11) := box36647_14_gram1200_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1200_run0_eq : (box36647_14_gram1198_right.bind (run row36647Orientation.signs 8 0xa24121a4a4524251427642a521a5a264749642a5a2657652)) = box36647_14_gram1200_run0 := by decide +kernel

private def box36647_14_gram1200_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1200_run0.bind (run row36647Orientation.signs 4 0xa24121a4a4524251))).map Grid.toRows)
private def box36647_14_gram1200_run8 : Option (Grid 11) := box36647_14_gram1200_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1200_run8_eq : (box36647_14_gram1200_run0.bind (run row36647Orientation.signs 4 0xa24121a4a4524251)) = box36647_14_gram1200_run8 := by decide +kernel

private theorem box36647_14_gram1200_run : box36647_14_gram1198_right.bind (run row36647Orientation.signs 12 0xa24121a4a4524251427642a521a5a264749642a5a2657652) = box36647_14_gram1200_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0xa24121a4a4524251427642a521a5a264749642a5a2657652 box36647_14_gram1200_run0_eq (box36647_14_gram1200_run8_eq)

def box36647_14_gram1200 : Tree 11 := .close 12 0xa24121a4a4524251427642a521a5a264749642a5a2657652
private theorem box36647_14_gram1200_checked : box36647_14_gram1200.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1198_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1200_run (by decide +kernel)

def box36647_14_gram1198 : Tree 11 := .split 6 0x619491549541915495419564 5 6 (151352488492470) box36647_14_gram1199 box36647_14_gram1200
private theorem box36647_14_gram1198_checked : box36647_14_gram1198.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1190_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1198_run box36647_14_gram1198_left_eq box36647_14_gram1198_right_eq box36647_14_gram1199_checked box36647_14_gram1200_checked

def box36647_14_gram1190 : Tree 11 := .split 9 0x425121504051504140515041a45140515041 4 6 (-52726045636846) box36647_14_gram1191 box36647_14_gram1198
private theorem box36647_14_gram1190_checked : box36647_14_gram1190.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1176_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1190_run box36647_14_gram1190_left_eq box36647_14_gram1190_right_eq box36647_14_gram1191_checked box36647_14_gram1198_checked

def box36647_14_gram1176 : Tree 11 := .split 1 0x9276 4 5 (151352488492470) box36647_14_gram1177 box36647_14_gram1190
private theorem box36647_14_gram1176_checked : box36647_14_gram1176.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1160_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1176_run box36647_14_gram1176_left_eq box36647_14_gram1176_right_eq box36647_14_gram1177_checked box36647_14_gram1190_checked

def box36647_14_gram1160 : Tree 11 := .split 0 0x0 5 6 (102039267064658) box36647_14_gram1161 box36647_14_gram1176
theorem box36647_14_gram1160_checked : box36647_14_gram1160.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram922_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1160_run box36647_14_gram1160_left_eq box36647_14_gram1160_right_eq box36647_14_gram1161_checked box36647_14_gram1176_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
