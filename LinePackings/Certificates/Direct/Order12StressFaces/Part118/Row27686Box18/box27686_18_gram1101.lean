module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1100_left.bind (run row27686Orientation.signs 11 0x43714351a9419741954191735073a471547163717031))).map Grid.toRows)
private def box27686_18_gram1101_run0 : Option (Grid 12) := box27686_18_gram1101_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1101_run0_eq : (box27686_18_gram1100_left.bind (run row27686Orientation.signs 11 0x43714351a9419741954191735073a471547163717031)) = box27686_18_gram1101_run0 := by decide +kernel

private theorem box27686_18_gram1101_run : box27686_18_gram1100_left.bind (run row27686Orientation.signs 11 0x43714351a9419741954191735073a471547163717031) = box27686_18_gram1101_run0 :=
  box27686_18_gram1101_run0_eq

private def box27686_18_gram1101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1101_run0 0 0 1 10 (138304980232201) false).map Grid.toRows)
private def box27686_18_gram1101_left : Option (Grid 12) := box27686_18_gram1101_leftRows.map Grid.ofRows
private theorem box27686_18_gram1101_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1101_run0 0 0 1 10 (138304980232201) false = box27686_18_gram1101_left := by decide +kernel

private def box27686_18_gram1101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1101_run0 0 0 1 10 (138304980232201) true).map Grid.toRows)
private def box27686_18_gram1101_right : Option (Grid 12) := box27686_18_gram1101_rightRows.map Grid.ofRows
private theorem box27686_18_gram1101_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1101_run0 0 0 1 10 (138304980232201) true = box27686_18_gram1101_right := by decide +kernel

private def box27686_18_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1101_left.bind (run row27686Orientation.signs 4 0xa34175a1a471a051))).map Grid.toRows)
private def box27686_18_gram1102_run0 : Option (Grid 12) := box27686_18_gram1102_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1102_run0_eq : (box27686_18_gram1101_left.bind (run row27686Orientation.signs 4 0xa34175a1a471a051)) = box27686_18_gram1102_run0 := by decide +kernel

private theorem box27686_18_gram1102_run : box27686_18_gram1101_left.bind (run row27686Orientation.signs 4 0xa34175a1a471a051) = box27686_18_gram1102_run0 :=
  box27686_18_gram1102_run0_eq

private def box27686_18_gram1102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1102_run0 0 0 3 7 (52482361949914) false).map Grid.toRows)
private def box27686_18_gram1102_left : Option (Grid 12) := box27686_18_gram1102_leftRows.map Grid.ofRows
private theorem box27686_18_gram1102_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1102_run0 0 0 3 7 (52482361949914) false = box27686_18_gram1102_left := by decide +kernel

private def box27686_18_gram1102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1102_run0 0 0 3 7 (52482361949914) true).map Grid.toRows)
private def box27686_18_gram1102_right : Option (Grid 12) := box27686_18_gram1102_rightRows.map Grid.ofRows
private theorem box27686_18_gram1102_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1102_run0 0 0 3 7 (52482361949914) true = box27686_18_gram1102_right := by decide +kernel

private def box27686_18_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1102_left.bind (run row27686Orientation.signs 4 0x87a3a34140314371))).map Grid.toRows)
private def box27686_18_gram1103_run0 : Option (Grid 12) := box27686_18_gram1103_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1103_run0_eq : (box27686_18_gram1102_left.bind (run row27686Orientation.signs 4 0x87a3a34140314371)) = box27686_18_gram1103_run0 := by decide +kernel

private theorem box27686_18_gram1103_run : box27686_18_gram1102_left.bind (run row27686Orientation.signs 4 0x87a3a34140314371) = box27686_18_gram1103_run0 :=
  box27686_18_gram1103_run0_eq

private def box27686_18_gram1103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1103_run0 0 0 1 7 (-103808708221116) false).map Grid.toRows)
private def box27686_18_gram1103_left : Option (Grid 12) := box27686_18_gram1103_leftRows.map Grid.ofRows
private theorem box27686_18_gram1103_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1103_run0 0 0 1 7 (-103808708221116) false = box27686_18_gram1103_left := by decide +kernel

private def box27686_18_gram1103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1103_run0 0 0 1 7 (-103808708221116) true).map Grid.toRows)
private def box27686_18_gram1103_right : Option (Grid 12) := box27686_18_gram1103_rightRows.map Grid.ofRows
private theorem box27686_18_gram1103_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1103_run0 0 0 1 7 (-103808708221116) true = box27686_18_gram1103_right := by decide +kernel

private def box27686_18_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1103_left.bind (run row27686Orientation.signs 15 0xa094a983a34198a09870a940974087a3a983a0738073a471a37143717031))).map Grid.toRows)
private def box27686_18_gram1104_run0 : Option (Grid 12) := box27686_18_gram1104_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1104_run0_eq : (box27686_18_gram1103_left.bind (run row27686Orientation.signs 15 0xa094a983a34198a09870a940974087a3a983a0738073a471a37143717031)) = box27686_18_gram1104_run0 := by decide +kernel

private theorem box27686_18_gram1104_run : box27686_18_gram1103_left.bind (run row27686Orientation.signs 15 0xa094a983a34198a09870a940974087a3a983a0738073a471a37143717031) = box27686_18_gram1104_run0 :=
  box27686_18_gram1104_run0_eq

def box27686_18_gram1104 : Tree 12 := .close 15 0xa094a983a34198a09870a940974087a3a983a0738073a471a37143717031
private theorem box27686_18_gram1104_checked : box27686_18_gram1104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1103_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1104_run (by decide +kernel)

private def box27686_18_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1103_right.bind (run row27686Orientation.signs 23 0x913090a4a084917497a38493a98380739871a341403184a0a940974084a787a3a07380739143a471a37143717031))).map Grid.toRows)
private def box27686_18_gram1105_run0 : Option (Grid 12) := box27686_18_gram1105_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1105_run0_eq : (box27686_18_gram1103_right.bind (run row27686Orientation.signs 23 0x913090a4a084917497a38493a98380739871a341403184a0a940974084a787a3a07380739143a471a37143717031)) = box27686_18_gram1105_run0 := by decide +kernel

private theorem box27686_18_gram1105_run : box27686_18_gram1103_right.bind (run row27686Orientation.signs 23 0x913090a4a084917497a38493a98380739871a341403184a0a940974084a787a3a07380739143a471a37143717031) = box27686_18_gram1105_run0 :=
  box27686_18_gram1105_run0_eq

def box27686_18_gram1105 : Tree 12 := .close 23 0x913090a4a084917497a38493a98380739871a341403184a0a940974084a787a3a07380739143a471a37143717031
private theorem box27686_18_gram1105_checked : box27686_18_gram1105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1103_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1105_run (by decide +kernel)

def box27686_18_gram1103 : Tree 12 := .split 4 0x87a3a34140314371 1 7 (-103808708221116) box27686_18_gram1104 box27686_18_gram1105
private theorem box27686_18_gram1103_checked : box27686_18_gram1103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1102_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1103_run box27686_18_gram1103_left_eq box27686_18_gram1103_right_eq box27686_18_gram1104_checked box27686_18_gram1105_checked

private def box27686_18_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1102_right.bind (run row27686Orientation.signs 3 0x9173403187a3))).map Grid.toRows)
private def box27686_18_gram1106_run0 : Option (Grid 12) := box27686_18_gram1106_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1106_run0_eq : (box27686_18_gram1102_right.bind (run row27686Orientation.signs 3 0x9173403187a3)) = box27686_18_gram1106_run0 := by decide +kernel

private theorem box27686_18_gram1106_run : box27686_18_gram1102_right.bind (run row27686Orientation.signs 3 0x9173403187a3) = box27686_18_gram1106_run0 :=
  box27686_18_gram1106_run0_eq

private def box27686_18_gram1106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1106_run0 0 0 1 7 (-103808708221116) false).map Grid.toRows)
private def box27686_18_gram1106_left : Option (Grid 12) := box27686_18_gram1106_leftRows.map Grid.ofRows
private theorem box27686_18_gram1106_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1106_run0 0 0 1 7 (-103808708221116) false = box27686_18_gram1106_left := by decide +kernel

private def box27686_18_gram1106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1106_run0 0 0 1 7 (-103808708221116) true).map Grid.toRows)
private def box27686_18_gram1106_right : Option (Grid 12) := box27686_18_gram1106_rightRows.map Grid.ofRows
private theorem box27686_18_gram1106_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1106_run0 0 0 1 7 (-103808708221116) true = box27686_18_gram1106_right := by decide +kernel

private def box27686_18_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1106_left.bind (run row27686Orientation.signs 24 0xa094a9839841a341403184a084a7a37587a384939173a0738073985395439143a4715471a37153714371873175317031))).map Grid.toRows)
private def box27686_18_gram1107_run0 : Option (Grid 12) := box27686_18_gram1107_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1107_run0_eq : (box27686_18_gram1106_left.bind (run row27686Orientation.signs 24 0xa094a9839841a341403184a084a7a37587a384939173a0738073985395439143a4715471a37153714371873175317031)) = box27686_18_gram1107_run0 := by decide +kernel

private theorem box27686_18_gram1107_run : box27686_18_gram1106_left.bind (run row27686Orientation.signs 24 0xa094a9839841a341403184a084a7a37587a384939173a0738073985395439143a4715471a37153714371873175317031) = box27686_18_gram1107_run0 :=
  box27686_18_gram1107_run0_eq

def box27686_18_gram1107 : Tree 12 := .close 24 0xa094a9839841a341403184a084a7a37587a384939173a0738073985395439143a4715471a37153714371873175317031
private theorem box27686_18_gram1107_checked : box27686_18_gram1107.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1106_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1107_run (by decide +kernel)

private def box27686_18_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1106_right.bind (run row27686Orientation.signs 30 0xa1949174a9839783917387a1a341a490a940a39898a38193a983978398739073a9409840974084a787a380a38493a073a34140319143a47143717031))).map Grid.toRows)
private def box27686_18_gram1108_run0 : Option (Grid 12) := box27686_18_gram1108_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1108_run0_eq : (box27686_18_gram1106_right.bind (run row27686Orientation.signs 30 0xa1949174a9839783917387a1a341a490a940a39898a38193a983978398739073a9409840974084a787a380a38493a073a34140319143a47143717031)) = box27686_18_gram1108_run0 := by decide +kernel

private theorem box27686_18_gram1108_run : box27686_18_gram1106_right.bind (run row27686Orientation.signs 30 0xa1949174a9839783917387a1a341a490a940a39898a38193a983978398739073a9409840974084a787a380a38493a073a34140319143a47143717031) = box27686_18_gram1108_run0 :=
  box27686_18_gram1108_run0_eq

def box27686_18_gram1108 : Tree 12 := .close 30 0xa1949174a9839783917387a1a341a490a940a39898a38193a983978398739073a9409840974084a787a380a38493a073a34140319143a47143717031
private theorem box27686_18_gram1108_checked : box27686_18_gram1108.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1106_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1108_run (by decide +kernel)

def box27686_18_gram1106 : Tree 12 := .split 3 0x9173403187a3 1 7 (-103808708221116) box27686_18_gram1107 box27686_18_gram1108
private theorem box27686_18_gram1106_checked : box27686_18_gram1106.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1102_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1106_run box27686_18_gram1106_left_eq box27686_18_gram1106_right_eq box27686_18_gram1107_checked box27686_18_gram1108_checked

def box27686_18_gram1102 : Tree 12 := .split 4 0xa34175a1a471a051 3 7 (52482361949914) box27686_18_gram1103 box27686_18_gram1106
private theorem box27686_18_gram1102_checked : box27686_18_gram1102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1101_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1102_run box27686_18_gram1102_left_eq box27686_18_gram1102_right_eq box27686_18_gram1103_checked box27686_18_gram1106_checked

private def box27686_18_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1101_right.bind (run row27686Orientation.signs 4 0x75a1a471a051a341))).map Grid.toRows)
private def box27686_18_gram1109_run0 : Option (Grid 12) := box27686_18_gram1109_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1109_run0_eq : (box27686_18_gram1101_right.bind (run row27686Orientation.signs 4 0x75a1a471a051a341)) = box27686_18_gram1109_run0 := by decide +kernel

private theorem box27686_18_gram1109_run : box27686_18_gram1101_right.bind (run row27686Orientation.signs 4 0x75a1a471a051a341) = box27686_18_gram1109_run0 :=
  box27686_18_gram1109_run0_eq

private def box27686_18_gram1109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1109_run0 0 0 3 7 (52482361949914) false).map Grid.toRows)
private def box27686_18_gram1109_left : Option (Grid 12) := box27686_18_gram1109_leftRows.map Grid.ofRows
private theorem box27686_18_gram1109_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1109_run0 0 0 3 7 (52482361949914) false = box27686_18_gram1109_left := by decide +kernel

private def box27686_18_gram1109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1109_run0 0 0 3 7 (52482361949914) true).map Grid.toRows)
private def box27686_18_gram1109_right : Option (Grid 12) := box27686_18_gram1109_rightRows.map Grid.ofRows
private theorem box27686_18_gram1109_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1109_run0 0 0 3 7 (52482361949914) true = box27686_18_gram1109_right := by decide +kernel

private def box27686_18_gram1110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1109_left.bind (run row27686Orientation.signs 12 0x98a38073a341503140313270a94087a3a073537143717031))).map Grid.toRows)
private def box27686_18_gram1110_run0 : Option (Grid 12) := box27686_18_gram1110_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1110_run0_eq : (box27686_18_gram1109_left.bind (run row27686Orientation.signs 12 0x98a38073a341503140313270a94087a3a073537143717031)) = box27686_18_gram1110_run0 := by decide +kernel

private theorem box27686_18_gram1110_run : box27686_18_gram1109_left.bind (run row27686Orientation.signs 12 0x98a38073a341503140313270a94087a3a073537143717031) = box27686_18_gram1110_run0 :=
  box27686_18_gram1110_run0_eq

private def box27686_18_gram1110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1110_run0 0 0 1 10 (149803737569230) false).map Grid.toRows)
private def box27686_18_gram1110_left : Option (Grid 12) := box27686_18_gram1110_leftRows.map Grid.ofRows
private theorem box27686_18_gram1110_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1110_run0 0 0 1 10 (149803737569230) false = box27686_18_gram1110_left := by decide +kernel

private def box27686_18_gram1110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1110_run0 0 0 1 10 (149803737569230) true).map Grid.toRows)
private def box27686_18_gram1110_right : Option (Grid 12) := box27686_18_gram1110_rightRows.map Grid.ofRows
private theorem box27686_18_gram1110_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1110_run0 0 0 1 10 (149803737569230) true = box27686_18_gram1110_right := by decide +kernel

private def box27686_18_gram1111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1110_left.bind (run row27686Orientation.signs 18 0xa983984084a787a390a38493a983a0738073a341a940984084a787a38493a471a051a341))).map Grid.toRows)
private def box27686_18_gram1111_run0 : Option (Grid 12) := box27686_18_gram1111_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1111_run0_eq : (box27686_18_gram1110_left.bind (run row27686Orientation.signs 18 0xa983984084a787a390a38493a983a0738073a341a940984084a787a38493a471a051a341)) = box27686_18_gram1111_run0 := by decide +kernel

private theorem box27686_18_gram1111_run : box27686_18_gram1110_left.bind (run row27686Orientation.signs 18 0xa983984084a787a390a38493a983a0738073a341a940984084a787a38493a471a051a341) = box27686_18_gram1111_run0 :=
  box27686_18_gram1111_run0_eq

private def box27686_18_gram1111_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1111_run0 0 0 1 7 (-103808708221116) false).map Grid.toRows)
private def box27686_18_gram1111_left : Option (Grid 12) := box27686_18_gram1111_leftRows.map Grid.ofRows
private theorem box27686_18_gram1111_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1111_run0 0 0 1 7 (-103808708221116) false = box27686_18_gram1111_left := by decide +kernel

private def box27686_18_gram1111_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1111_run0 0 0 1 7 (-103808708221116) true).map Grid.toRows)
private def box27686_18_gram1111_right : Option (Grid 12) := box27686_18_gram1111_rightRows.map Grid.ofRows
private theorem box27686_18_gram1111_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1111_run0 0 0 1 7 (-103808708221116) true = box27686_18_gram1111_right := by decide +kernel

private def box27686_18_gram1112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1111_left.bind (run row27686Orientation.signs 14 0xa983a34198a0a490a94090a3a983a073a4714371a3417031a490a940))).map Grid.toRows)
private def box27686_18_gram1112_run0 : Option (Grid 12) := box27686_18_gram1112_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1112_run0_eq : (box27686_18_gram1111_left.bind (run row27686Orientation.signs 14 0xa983a34198a0a490a94090a3a983a073a4714371a3417031a490a940)) = box27686_18_gram1112_run0 := by decide +kernel

private theorem box27686_18_gram1112_run : box27686_18_gram1111_left.bind (run row27686Orientation.signs 14 0xa983a34198a0a490a94090a3a983a073a4714371a3417031a490a940) = box27686_18_gram1112_run0 :=
  box27686_18_gram1112_run0_eq

def box27686_18_gram1112 : Tree 12 := .close 14 0xa983a34198a0a490a94090a3a983a073a4714371a3417031a490a940
private theorem box27686_18_gram1112_checked : box27686_18_gram1112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1111_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1112_run (by decide +kernel)

private def box27686_18_gram1113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1111_right.bind (run row27686Orientation.signs 14 0x93a898a3a9839873a34198a0a940974087a3a4714371a3417031a490))).map Grid.toRows)
private def box27686_18_gram1113_run0 : Option (Grid 12) := box27686_18_gram1113_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1113_run0_eq : (box27686_18_gram1111_right.bind (run row27686Orientation.signs 14 0x93a898a3a9839873a34198a0a940974087a3a4714371a3417031a490)) = box27686_18_gram1113_run0 := by decide +kernel

private theorem box27686_18_gram1113_run : box27686_18_gram1111_right.bind (run row27686Orientation.signs 14 0x93a898a3a9839873a34198a0a940974087a3a4714371a3417031a490) = box27686_18_gram1113_run0 :=
  box27686_18_gram1113_run0_eq

def box27686_18_gram1113 : Tree 12 := .close 14 0x93a898a3a9839873a34198a0a940974087a3a4714371a3417031a490
private theorem box27686_18_gram1113_checked : box27686_18_gram1113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1111_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1113_run (by decide +kernel)

def box27686_18_gram1111 : Tree 12 := .split 18 0xa983984084a787a390a38493a983a0738073a341a940984084a787a38493a471a051a341 1 7 (-103808708221116) box27686_18_gram1112 box27686_18_gram1113
private theorem box27686_18_gram1111_checked : box27686_18_gram1111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1110_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1111_run box27686_18_gram1111_left_eq box27686_18_gram1111_right_eq box27686_18_gram1112_checked box27686_18_gram1113_checked

private def box27686_18_gram1114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1110_right.bind (run row27686Orientation.signs 32 0xa965a693a983632196b898b661a59673a62186217621632186b961a596a3a273827321739671a651a6217621632132a091a561a5a273a651a62161a5217376a2a62132a061a598739573a27321736372a62132a061a5a67575a38793a273217332a0a940984097408493a983a27380735371a341403132a0984084a743a787a375a380a370a3a273a073a471a051a341))).map Grid.toRows)
private def box27686_18_gram1114_run0 : Option (Grid 12) := box27686_18_gram1114_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1114_run0_eq : (box27686_18_gram1110_right.bind (run row27686Orientation.signs 32 0xa965a693a983632196b898b661a59673a62186217621632186b961a596a3a273827321739671a651a6217621632132a091a561a5a273a651a62161a5217376a2a62132a061a598739573a27321736372a62132a061a5a67575a38793a273217332a0a940984097408493a983a27380735371a341403132a0984084a743a787a375a380a370a3a273a073a471a051a341)) = box27686_18_gram1114_run0 := by decide +kernel

private def box27686_18_gram1114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1114_run0.bind (run row27686Orientation.signs 32 0xa965a693a983632196b898b661a59673a62186217621632186b961a596a3a273827321739671a651a6217621632132a091a561a5a273a651a62161a5217376a2a62132a061a598739573a27321736372))).map Grid.toRows)
private def box27686_18_gram1114_run32 : Option (Grid 12) := box27686_18_gram1114_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1114_run32_eq : (box27686_18_gram1114_run0.bind (run row27686Orientation.signs 32 0xa965a693a983632196b898b661a59673a62186217621632186b961a596a3a273827321739671a651a6217621632132a091a561a5a273a651a62161a5217376a2a62132a061a598739573a27321736372)) = box27686_18_gram1114_run32 := by decide +kernel

private def box27686_18_gram1114_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1114_run32.bind (run row27686Orientation.signs 8 0xa965a693a983632196b898b661a59673))).map Grid.toRows)
private def box27686_18_gram1114_run64 : Option (Grid 12) := box27686_18_gram1114_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1114_run64_eq : (box27686_18_gram1114_run32.bind (run row27686Orientation.signs 8 0xa965a693a983632196b898b661a59673)) = box27686_18_gram1114_run64 := by decide +kernel

private theorem box27686_18_gram1114_run : box27686_18_gram1110_right.bind (run row27686Orientation.signs 72 0xa965a693a983632196b898b661a59673a62186217621632186b961a596a3a273827321739671a651a6217621632132a091a561a5a273a651a62161a5217376a2a62132a061a598739573a27321736372a62132a061a5a67575a38793a273217332a0a940984097408493a983a27380735371a341403132a0984084a743a787a375a380a370a3a273a073a471a051a341) = box27686_18_gram1114_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0xa965a693a983632196b898b661a59673a62186217621632186b961a596a3a273827321739671a651a6217621632132a091a561a5a273a651a62161a5217376a2a62132a061a598739573a27321736372a62132a061a5a67575a38793a273217332a0a940984097408493a983a27380735371a341403132a0984084a743a787a375a380a370a3a273a073a471a051a341 box27686_18_gram1114_run0_eq (run_from_eq row27686Orientation.signs 32 8 0xa965a693a983632196b898b661a59673a62186217621632186b961a596a3a273827321739671a651a6217621632132a091a561a5a273a651a62161a5217376a2a62132a061a598739573a27321736372 box27686_18_gram1114_run32_eq (box27686_18_gram1114_run64_eq))

def box27686_18_gram1114 : Tree 12 := .close 72 0xa965a693a983632196b898b661a59673a62186217621632186b961a596a3a273827321739671a651a6217621632132a091a561a5a273a651a62161a5217376a2a62132a061a598739573a27321736372a62132a061a5a67575a38793a273217332a0a940984097408493a983a27380735371a341403132a0984084a743a787a375a380a370a3a273a073a471a051a341
private theorem box27686_18_gram1114_checked : box27686_18_gram1114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1110_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1114_run (by decide +kernel)

def box27686_18_gram1110 : Tree 12 := .split 12 0x98a38073a341503140313270a94087a3a073537143717031 1 10 (149803737569230) box27686_18_gram1111 box27686_18_gram1114
private theorem box27686_18_gram1110_checked : box27686_18_gram1110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1109_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1110_run box27686_18_gram1110_left_eq box27686_18_gram1110_right_eq box27686_18_gram1111_checked box27686_18_gram1114_checked

private def box27686_18_gram1115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1109_right.bind (run row27686Orientation.signs 25 0xa27332a0a27332a0a27332a0a273a34132a0a2738073435154315031321087a391732173a073547153714371327175317031))).map Grid.toRows)
private def box27686_18_gram1115_run0 : Option (Grid 12) := box27686_18_gram1115_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1115_run0_eq : (box27686_18_gram1109_right.bind (run row27686Orientation.signs 25 0xa27332a0a27332a0a27332a0a273a34132a0a2738073435154315031321087a391732173a073547153714371327175317031)) = box27686_18_gram1115_run0 := by decide +kernel

private theorem box27686_18_gram1115_run : box27686_18_gram1109_right.bind (run row27686Orientation.signs 25 0xa27332a0a27332a0a27332a0a273a34132a0a2738073435154315031321087a391732173a073547153714371327175317031) = box27686_18_gram1115_run0 :=
  box27686_18_gram1115_run0_eq

private def box27686_18_gram1115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1115_run0 0 0 1 10 (149803737569230) false).map Grid.toRows)
private def box27686_18_gram1115_left : Option (Grid 12) := box27686_18_gram1115_leftRows.map Grid.ofRows
private theorem box27686_18_gram1115_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1115_run0 0 0 1 10 (149803737569230) false = box27686_18_gram1115_left := by decide +kernel

private def box27686_18_gram1115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1115_run0 0 0 1 10 (149803737569230) true).map Grid.toRows)
private def box27686_18_gram1115_right : Option (Grid 12) := box27686_18_gram1115_rightRows.map Grid.ofRows
private theorem box27686_18_gram1115_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1115_run0 0 0 1 10 (149803737569230) true = box27686_18_gram1115_right := by decide +kernel

private def box27686_18_gram1116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1115_left.bind (run row27686Orientation.signs 32 0x826182a086b996b898b696a561a595a38193a983a2738073a341a621862198a082a032a0a490a94043a791a561a587a395a390a38193a9839873a27382732173a0738073a3414031a62132a0a490a94043a791a561a587a395a390a38793a983a2732173a073a341a62132a0a490a940974090a370a3a983a2732173a0736152a34132a0a490a94090a3a983a27352732173a34132a0a490a940954090a3a983a273a073a341403198a032a0a94098408493a9839573a273a07353714351a341403184a032a0984084a7a37543758493a27375a154a1a471a05132a0))).map Grid.toRows)
private def box27686_18_gram1116_run0 : Option (Grid 12) := box27686_18_gram1116_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1116_run0_eq : (box27686_18_gram1115_left.bind (run row27686Orientation.signs 32 0x826182a086b996b898b696a561a595a38193a983a2738073a341a621862198a082a032a0a490a94043a791a561a587a395a390a38193a9839873a27382732173a0738073a3414031a62132a0a490a94043a791a561a587a395a390a38793a983a2732173a073a341a62132a0a490a940974090a370a3a983a2732173a0736152a34132a0a490a94090a3a983a27352732173a34132a0a490a940954090a3a983a273a073a341403198a032a0a94098408493a9839573a273a07353714351a341403184a032a0984084a7a37543758493a27375a154a1a471a05132a0)) = box27686_18_gram1116_run0 := by decide +kernel

private def box27686_18_gram1116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1116_run0.bind (run row27686Orientation.signs 32 0x826182a086b996b898b696a561a595a38193a983a2738073a341a621862198a082a032a0a490a94043a791a561a587a395a390a38193a9839873a27382732173a0738073a3414031a62132a0a490a94043a791a561a587a395a390a38793a983a2732173a073a341a62132a0a490a940974090a370a3a983a2732173a0736152a34132a0a490a94090a3a983a27352732173a34132a0a490a9409540))).map Grid.toRows)
private def box27686_18_gram1116_run32 : Option (Grid 12) := box27686_18_gram1116_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1116_run32_eq : (box27686_18_gram1116_run0.bind (run row27686Orientation.signs 32 0x826182a086b996b898b696a561a595a38193a983a2738073a341a621862198a082a032a0a490a94043a791a561a587a395a390a38193a9839873a27382732173a0738073a3414031a62132a0a490a94043a791a561a587a395a390a38793a983a2732173a073a341a62132a0a490a940974090a370a3a983a2732173a0736152a34132a0a490a94090a3a983a27352732173a34132a0a490a9409540)) = box27686_18_gram1116_run32 := by decide +kernel

private def box27686_18_gram1116_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1116_run32.bind (run row27686Orientation.signs 32 0x826182a086b996b898b696a561a595a38193a983a2738073a341a621862198a082a032a0a490a94043a791a561a587a395a390a38193a9839873a27382732173a0738073a3414031a62132a0a490a94043a791a561a587a395a390a3))).map Grid.toRows)
private def box27686_18_gram1116_run64 : Option (Grid 12) := box27686_18_gram1116_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1116_run64_eq : (box27686_18_gram1116_run32.bind (run row27686Orientation.signs 32 0x826182a086b996b898b696a561a595a38193a983a2738073a341a621862198a082a032a0a490a94043a791a561a587a395a390a38193a9839873a27382732173a0738073a3414031a62132a0a490a94043a791a561a587a395a390a3)) = box27686_18_gram1116_run64 := by decide +kernel

private def box27686_18_gram1116_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1116_run64.bind (run row27686Orientation.signs 14 0x826182a086b996b898b696a561a595a38193a983a2738073a341a621))).map Grid.toRows)
private def box27686_18_gram1116_run96 : Option (Grid 12) := box27686_18_gram1116_run96Rows.map Grid.ofRows
private theorem box27686_18_gram1116_run96_eq : (box27686_18_gram1116_run64.bind (run row27686Orientation.signs 14 0x826182a086b996b898b696a561a595a38193a983a2738073a341a621)) = box27686_18_gram1116_run96 := by decide +kernel

private theorem box27686_18_gram1116_run : box27686_18_gram1115_left.bind (run row27686Orientation.signs 110 0x826182a086b996b898b696a561a595a38193a983a2738073a341a621862198a082a032a0a490a94043a791a561a587a395a390a38193a9839873a27382732173a0738073a3414031a62132a0a490a94043a791a561a587a395a390a38793a983a2732173a073a341a62132a0a490a940974090a370a3a983a2732173a0736152a34132a0a490a94090a3a983a27352732173a34132a0a490a940954090a3a983a273a073a341403198a032a0a94098408493a9839573a273a07353714351a341403184a032a0984084a7a37543758493a27375a154a1a471a05132a0) = box27686_18_gram1116_run96 :=
  run_from_eq row27686Orientation.signs 32 78 0x826182a086b996b898b696a561a595a38193a983a2738073a341a621862198a082a032a0a490a94043a791a561a587a395a390a38193a9839873a27382732173a0738073a3414031a62132a0a490a94043a791a561a587a395a390a38793a983a2732173a073a341a62132a0a490a940974090a370a3a983a2732173a0736152a34132a0a490a94090a3a983a27352732173a34132a0a490a940954090a3a983a273a073a341403198a032a0a94098408493a9839573a273a07353714351a341403184a032a0984084a7a37543758493a27375a154a1a471a05132a0 box27686_18_gram1116_run0_eq (run_from_eq row27686Orientation.signs 32 46 0x826182a086b996b898b696a561a595a38193a983a2738073a341a621862198a082a032a0a490a94043a791a561a587a395a390a38193a9839873a27382732173a0738073a3414031a62132a0a490a94043a791a561a587a395a390a38793a983a2732173a073a341a62132a0a490a940974090a370a3a983a2732173a0736152a34132a0a490a94090a3a983a27352732173a34132a0a490a9409540 box27686_18_gram1116_run32_eq (run_from_eq row27686Orientation.signs 32 14 0x826182a086b996b898b696a561a595a38193a983a2738073a341a621862198a082a032a0a490a94043a791a561a587a395a390a38193a9839873a27382732173a0738073a3414031a62132a0a490a94043a791a561a587a395a390a3 box27686_18_gram1116_run64_eq (box27686_18_gram1116_run96_eq)))

def box27686_18_gram1116 : Tree 12 := .close 110 0x826182a086b996b898b696a561a595a38193a983a2738073a341a621862198a082a032a0a490a94043a791a561a587a395a390a38193a9839873a27382732173a0738073a3414031a62132a0a490a94043a791a561a587a395a390a38793a983a2732173a073a341a62132a0a490a940974090a370a3a983a2732173a0736152a34132a0a490a94090a3a983a27352732173a34132a0a490a940954090a3a983a273a073a341403198a032a0a94098408493a9839573a273a07353714351a341403184a032a0984084a7a37543758493a27375a154a1a471a05132a0
private theorem box27686_18_gram1116_checked : box27686_18_gram1116.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1115_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1116_run (by decide +kernel)

private def box27686_18_gram1117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1115_right.bind (run row27686Orientation.signs 32 0x862186b996b896a561a5a67598a395a382a38193a98398739573a273827391732173a621862182a032a0a9409840974084a761a5a37587a375a390a380a3a2732173a0735371a3414031a62132a0a940a37575a3a27321734351a341403132a043a761a5a675a375437570a3a27375a154a182a1a471a451a051a341))).map Grid.toRows)
private def box27686_18_gram1117_run0 : Option (Grid 12) := box27686_18_gram1117_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1117_run0_eq : (box27686_18_gram1115_right.bind (run row27686Orientation.signs 32 0x862186b996b896a561a5a67598a395a382a38193a98398739573a273827391732173a621862182a032a0a9409840974084a761a5a37587a375a390a380a3a2732173a0735371a3414031a62132a0a940a37575a3a27321734351a341403132a043a761a5a675a375437570a3a27375a154a182a1a471a451a051a341)) = box27686_18_gram1117_run0 := by decide +kernel

private def box27686_18_gram1117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1117_run0.bind (run row27686Orientation.signs 30 0x862186b996b896a561a5a67598a395a382a38193a98398739573a273827391732173a621862182a032a0a9409840974084a761a5a37587a375a390a3))).map Grid.toRows)
private def box27686_18_gram1117_run32 : Option (Grid 12) := box27686_18_gram1117_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1117_run32_eq : (box27686_18_gram1117_run0.bind (run row27686Orientation.signs 30 0x862186b996b896a561a5a67598a395a382a38193a98398739573a273827391732173a621862182a032a0a9409840974084a761a5a37587a375a390a3)) = box27686_18_gram1117_run32 := by decide +kernel

private theorem box27686_18_gram1117_run : box27686_18_gram1115_right.bind (run row27686Orientation.signs 62 0x862186b996b896a561a5a67598a395a382a38193a98398739573a273827391732173a621862182a032a0a9409840974084a761a5a37587a375a390a380a3a2732173a0735371a3414031a62132a0a940a37575a3a27321734351a341403132a043a761a5a675a375437570a3a27375a154a182a1a471a451a051a341) = box27686_18_gram1117_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x862186b996b896a561a5a67598a395a382a38193a98398739573a273827391732173a621862182a032a0a9409840974084a761a5a37587a375a390a380a3a2732173a0735371a3414031a62132a0a940a37575a3a27321734351a341403132a043a761a5a675a375437570a3a27375a154a182a1a471a451a051a341 box27686_18_gram1117_run0_eq (box27686_18_gram1117_run32_eq)

def box27686_18_gram1117 : Tree 12 := .close 62 0x862186b996b896a561a5a67598a395a382a38193a98398739573a273827391732173a621862182a032a0a9409840974084a761a5a37587a375a390a380a3a2732173a0735371a3414031a62132a0a940a37575a3a27321734351a341403132a043a761a5a675a375437570a3a27375a154a182a1a471a451a051a341
private theorem box27686_18_gram1117_checked : box27686_18_gram1117.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1115_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1117_run (by decide +kernel)

def box27686_18_gram1115 : Tree 12 := .split 25 0xa27332a0a27332a0a27332a0a273a34132a0a2738073435154315031321087a391732173a073547153714371327175317031 1 10 (149803737569230) box27686_18_gram1116 box27686_18_gram1117
private theorem box27686_18_gram1115_checked : box27686_18_gram1115.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1109_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1115_run box27686_18_gram1115_left_eq box27686_18_gram1115_right_eq box27686_18_gram1116_checked box27686_18_gram1117_checked

def box27686_18_gram1109 : Tree 12 := .split 4 0x75a1a471a051a341 3 7 (52482361949914) box27686_18_gram1110 box27686_18_gram1115
private theorem box27686_18_gram1109_checked : box27686_18_gram1109.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1101_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1109_run box27686_18_gram1109_left_eq box27686_18_gram1109_right_eq box27686_18_gram1110_checked box27686_18_gram1115_checked

def box27686_18_gram1101 : Tree 12 := .split 11 0x43714351a9419741954191735073a471547163717031 1 10 (138304980232201) box27686_18_gram1102 box27686_18_gram1109
theorem box27686_18_gram1101_checked : box27686_18_gram1101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1100_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1101_run box27686_18_gram1101_left_eq box27686_18_gram1101_right_eq box27686_18_gram1102_checked box27686_18_gram1109_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
