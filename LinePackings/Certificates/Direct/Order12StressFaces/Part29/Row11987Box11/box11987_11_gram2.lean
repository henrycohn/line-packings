module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row11987Box11.Bounds

/-! # Gram checks for row 11987 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11987_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram1_left.bind (run row11987Orientation.signs 1 0x4071))).map Grid.toRows)
private def box11987_11_gram2_run0 : Option (Grid 12) := box11987_11_gram2_run0Rows.map Grid.ofRows
private theorem box11987_11_gram2_run0_eq : (box11987_11_gram1_left.bind (run row11987Orientation.signs 1 0x4071)) = box11987_11_gram2_run0 := by decide +kernel

private theorem box11987_11_gram2_run : box11987_11_gram1_left.bind (run row11987Orientation.signs 1 0x4071) = box11987_11_gram2_run0 :=
  box11987_11_gram2_run0_eq

private def box11987_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram2_run0 0 0 0 5 (69560036748830) false).map Grid.toRows)
private def box11987_11_gram2_left : Option (Grid 12) := box11987_11_gram2_leftRows.map Grid.ofRows
private theorem box11987_11_gram2_left_eq : splitChild? row11987Orientation.signs box11987_11_gram2_run0 0 0 0 5 (69560036748830) false = box11987_11_gram2_left := by decide +kernel

private def box11987_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram2_run0 0 0 0 5 (69560036748830) true).map Grid.toRows)
private def box11987_11_gram2_right : Option (Grid 12) := box11987_11_gram2_rightRows.map Grid.ofRows
private theorem box11987_11_gram2_right_eq : splitChild? row11987Orientation.signs box11987_11_gram2_run0 0 0 0 5 (69560036748830) true = box11987_11_gram2_right := by decide +kernel

private theorem box11987_11_gram3_run : box11987_11_gram2_left.bind (run row11987Orientation.signs 0 0x0) = box11987_11_gram2_left :=
  run_from_zero row11987Orientation.signs 0 box11987_11_gram2_left

private def box11987_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram2_left 0 0 0 7 (73605158016302) false).map Grid.toRows)
private def box11987_11_gram3_left : Option (Grid 12) := box11987_11_gram3_leftRows.map Grid.ofRows
private theorem box11987_11_gram3_left_eq : splitChild? row11987Orientation.signs box11987_11_gram2_left 0 0 0 7 (73605158016302) false = box11987_11_gram3_left := by decide +kernel

private def box11987_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram2_left 0 0 0 7 (73605158016302) true).map Grid.toRows)
private def box11987_11_gram3_right : Option (Grid 12) := box11987_11_gram3_rightRows.map Grid.ofRows
private theorem box11987_11_gram3_right_eq : splitChild? row11987Orientation.signs box11987_11_gram2_left 0 0 0 7 (73605158016302) true = box11987_11_gram3_right := by decide +kernel

private def box11987_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram3_left.bind (run row11987Orientation.signs 4 0x5480847054708750))).map Grid.toRows)
private def box11987_11_gram4_run0 : Option (Grid 12) := box11987_11_gram4_run0Rows.map Grid.ofRows
private theorem box11987_11_gram4_run0_eq : (box11987_11_gram3_left.bind (run row11987Orientation.signs 4 0x5480847054708750)) = box11987_11_gram4_run0 := by decide +kernel

private theorem box11987_11_gram4_run : box11987_11_gram3_left.bind (run row11987Orientation.signs 4 0x5480847054708750) = box11987_11_gram4_run0 :=
  box11987_11_gram4_run0_eq

def box11987_11_gram4 : Tree 12 := .close 4 0x5480847054708750
private theorem box11987_11_gram4_checked : box11987_11_gram4.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box11987_11_gram4_run (by decide +kernel)

private def box11987_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram3_right.bind (run row11987Orientation.signs 6 0x427142102130407132707130))).map Grid.toRows)
private def box11987_11_gram5_run0 : Option (Grid 12) := box11987_11_gram5_run0Rows.map Grid.ofRows
private theorem box11987_11_gram5_run0_eq : (box11987_11_gram3_right.bind (run row11987Orientation.signs 6 0x427142102130407132707130)) = box11987_11_gram5_run0 := by decide +kernel

private theorem box11987_11_gram5_run : box11987_11_gram3_right.bind (run row11987Orientation.signs 6 0x427142102130407132707130) = box11987_11_gram5_run0 :=
  box11987_11_gram5_run0_eq

private def box11987_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram5_run0 0 0 0 5 (47528003576964) false).map Grid.toRows)
private def box11987_11_gram5_left : Option (Grid 12) := box11987_11_gram5_leftRows.map Grid.ofRows
private theorem box11987_11_gram5_left_eq : splitChild? row11987Orientation.signs box11987_11_gram5_run0 0 0 0 5 (47528003576964) false = box11987_11_gram5_left := by decide +kernel

private def box11987_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram5_run0 0 0 0 5 (47528003576964) true).map Grid.toRows)
private def box11987_11_gram5_right : Option (Grid 12) := box11987_11_gram5_rightRows.map Grid.ofRows
private theorem box11987_11_gram5_right_eq : splitChild? row11987Orientation.signs box11987_11_gram5_run0 0 0 0 5 (47528003576964) true = box11987_11_gram5_right := by decide +kernel

private def box11987_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram5_left.bind (run row11987Orientation.signs 2 0x74505420))).map Grid.toRows)
private def box11987_11_gram6_run0 : Option (Grid 12) := box11987_11_gram6_run0Rows.map Grid.ofRows
private theorem box11987_11_gram6_run0_eq : (box11987_11_gram5_left.bind (run row11987Orientation.signs 2 0x74505420)) = box11987_11_gram6_run0 := by decide +kernel

private theorem box11987_11_gram6_run : box11987_11_gram5_left.bind (run row11987Orientation.signs 2 0x74505420) = box11987_11_gram6_run0 :=
  box11987_11_gram6_run0_eq

def box11987_11_gram6 : Tree 12 := .close 2 0x74505420
private theorem box11987_11_gram6_checked : box11987_11_gram6.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box11987_11_gram6_run (by decide +kernel)

private def box11987_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram5_right.bind (run row11987Orientation.signs 1 0xa085))).map Grid.toRows)
private def box11987_11_gram7_run0 : Option (Grid 12) := box11987_11_gram7_run0Rows.map Grid.ofRows
private theorem box11987_11_gram7_run0_eq : (box11987_11_gram5_right.bind (run row11987Orientation.signs 1 0xa085)) = box11987_11_gram7_run0 := by decide +kernel

private theorem box11987_11_gram7_run : box11987_11_gram5_right.bind (run row11987Orientation.signs 1 0xa085) = box11987_11_gram7_run0 :=
  box11987_11_gram7_run0_eq

private def box11987_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram7_run0 0 0 0 7 (95595692563072) false).map Grid.toRows)
private def box11987_11_gram7_left : Option (Grid 12) := box11987_11_gram7_leftRows.map Grid.ofRows
private theorem box11987_11_gram7_left_eq : splitChild? row11987Orientation.signs box11987_11_gram7_run0 0 0 0 7 (95595692563072) false = box11987_11_gram7_left := by decide +kernel

private def box11987_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram7_run0 0 0 0 7 (95595692563072) true).map Grid.toRows)
private def box11987_11_gram7_right : Option (Grid 12) := box11987_11_gram7_rightRows.map Grid.ofRows
private theorem box11987_11_gram7_right_eq : splitChild? row11987Orientation.signs box11987_11_gram7_run0 0 0 0 7 (95595692563072) true = box11987_11_gram7_right := by decide +kernel

private def box11987_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram7_left.bind (run row11987Orientation.signs 4 0x5480847054708750))).map Grid.toRows)
private def box11987_11_gram8_run0 : Option (Grid 12) := box11987_11_gram8_run0Rows.map Grid.ofRows
private theorem box11987_11_gram8_run0_eq : (box11987_11_gram7_left.bind (run row11987Orientation.signs 4 0x5480847054708750)) = box11987_11_gram8_run0 := by decide +kernel

private theorem box11987_11_gram8_run : box11987_11_gram7_left.bind (run row11987Orientation.signs 4 0x5480847054708750) = box11987_11_gram8_run0 :=
  box11987_11_gram8_run0_eq

def box11987_11_gram8 : Tree 12 := .close 4 0x5480847054708750
private theorem box11987_11_gram8_checked : box11987_11_gram8.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram7_left = true :=
  Tree.checkToFrom_close_eq box11987_11_gram8_run (by decide +kernel)

private def box11987_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram7_right.bind (run row11987Orientation.signs 10 0x541040755174507454a0a075a074407151707130))).map Grid.toRows)
private def box11987_11_gram9_run0 : Option (Grid 12) := box11987_11_gram9_run0Rows.map Grid.ofRows
private theorem box11987_11_gram9_run0_eq : (box11987_11_gram7_right.bind (run row11987Orientation.signs 10 0x541040755174507454a0a075a074407151707130)) = box11987_11_gram9_run0 := by decide +kernel

private theorem box11987_11_gram9_run : box11987_11_gram7_right.bind (run row11987Orientation.signs 10 0x541040755174507454a0a075a074407151707130) = box11987_11_gram9_run0 :=
  box11987_11_gram9_run0_eq

def box11987_11_gram9 : Tree 12 := .close 10 0x541040755174507454a0a075a074407151707130
private theorem box11987_11_gram9_checked : box11987_11_gram9.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box11987_11_gram9_run (by decide +kernel)

def box11987_11_gram7 : Tree 12 := .split 1 0xa085 0 7 (95595692563072) box11987_11_gram8 box11987_11_gram9
private theorem box11987_11_gram7_checked : box11987_11_gram7.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box11987_11_gram7_run box11987_11_gram7_left_eq box11987_11_gram7_right_eq box11987_11_gram8_checked box11987_11_gram9_checked

def box11987_11_gram5 : Tree 12 := .split 6 0x427142102130407132707130 0 5 (47528003576964) box11987_11_gram6 box11987_11_gram7
private theorem box11987_11_gram5_checked : box11987_11_gram5.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box11987_11_gram5_run box11987_11_gram5_left_eq box11987_11_gram5_right_eq box11987_11_gram6_checked box11987_11_gram7_checked

def box11987_11_gram3 : Tree 12 := .split 0 0x0 0 7 (73605158016302) box11987_11_gram4 box11987_11_gram5
private theorem box11987_11_gram3_checked : box11987_11_gram3.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box11987_11_gram3_run box11987_11_gram3_left_eq box11987_11_gram3_right_eq box11987_11_gram4_checked box11987_11_gram5_checked

private def box11987_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram2_right.bind (run row11987Orientation.signs 2 0xa085b075))).map Grid.toRows)
private def box11987_11_gram10_run0 : Option (Grid 12) := box11987_11_gram10_run0Rows.map Grid.ofRows
private theorem box11987_11_gram10_run0_eq : (box11987_11_gram2_right.bind (run row11987Orientation.signs 2 0xa085b075)) = box11987_11_gram10_run0 := by decide +kernel

private theorem box11987_11_gram10_run : box11987_11_gram2_right.bind (run row11987Orientation.signs 2 0xa085b075) = box11987_11_gram10_run0 :=
  box11987_11_gram10_run0_eq

private def box11987_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram10_run0 0 0 0 7 (73605158016302) false).map Grid.toRows)
private def box11987_11_gram10_left : Option (Grid 12) := box11987_11_gram10_leftRows.map Grid.ofRows
private theorem box11987_11_gram10_left_eq : splitChild? row11987Orientation.signs box11987_11_gram10_run0 0 0 0 7 (73605158016302) false = box11987_11_gram10_left := by decide +kernel

private def box11987_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram10_run0 0 0 0 7 (73605158016302) true).map Grid.toRows)
private def box11987_11_gram10_right : Option (Grid 12) := box11987_11_gram10_rightRows.map Grid.ofRows
private theorem box11987_11_gram10_right_eq : splitChild? row11987Orientation.signs box11987_11_gram10_run0 0 0 0 7 (73605158016302) true = box11987_11_gram10_right := by decide +kernel

private def box11987_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram10_left.bind (run row11987Orientation.signs 2 0x40718470))).map Grid.toRows)
private def box11987_11_gram11_run0 : Option (Grid 12) := box11987_11_gram11_run0Rows.map Grid.ofRows
private theorem box11987_11_gram11_run0_eq : (box11987_11_gram10_left.bind (run row11987Orientation.signs 2 0x40718470)) = box11987_11_gram11_run0 := by decide +kernel

private theorem box11987_11_gram11_run : box11987_11_gram10_left.bind (run row11987Orientation.signs 2 0x40718470) = box11987_11_gram11_run0 :=
  box11987_11_gram11_run0_eq

private def box11987_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram11_run0 0 0 0 5 (91592069920696) false).map Grid.toRows)
private def box11987_11_gram11_left : Option (Grid 12) := box11987_11_gram11_leftRows.map Grid.ofRows
private theorem box11987_11_gram11_left_eq : splitChild? row11987Orientation.signs box11987_11_gram11_run0 0 0 0 5 (91592069920696) false = box11987_11_gram11_left := by decide +kernel

private def box11987_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram11_run0 0 0 0 5 (91592069920696) true).map Grid.toRows)
private def box11987_11_gram11_right : Option (Grid 12) := box11987_11_gram11_rightRows.map Grid.ofRows
private theorem box11987_11_gram11_right_eq : splitChild? row11987Orientation.signs box11987_11_gram11_run0 0 0 0 5 (91592069920696) true = box11987_11_gram11_right := by decide +kernel

private def box11987_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram11_left.bind (run row11987Orientation.signs 4 0x5480847054708750))).map Grid.toRows)
private def box11987_11_gram12_run0 : Option (Grid 12) := box11987_11_gram12_run0Rows.map Grid.ofRows
private theorem box11987_11_gram12_run0_eq : (box11987_11_gram11_left.bind (run row11987Orientation.signs 4 0x5480847054708750)) = box11987_11_gram12_run0 := by decide +kernel

private theorem box11987_11_gram12_run : box11987_11_gram11_left.bind (run row11987Orientation.signs 4 0x5480847054708750) = box11987_11_gram12_run0 :=
  box11987_11_gram12_run0_eq

def box11987_11_gram12 : Tree 12 := .close 4 0x5480847054708750
private theorem box11987_11_gram12_checked : box11987_11_gram12.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box11987_11_gram12_run (by decide +kernel)

private def box11987_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram11_right.bind (run row11987Orientation.signs 12 0x70417130407570545470745054bab450b0a5a075a0855480))).map Grid.toRows)
private def box11987_11_gram13_run0 : Option (Grid 12) := box11987_11_gram13_run0Rows.map Grid.ofRows
private theorem box11987_11_gram13_run0_eq : (box11987_11_gram11_right.bind (run row11987Orientation.signs 12 0x70417130407570545470745054bab450b0a5a075a0855480)) = box11987_11_gram13_run0 := by decide +kernel

private theorem box11987_11_gram13_run : box11987_11_gram11_right.bind (run row11987Orientation.signs 12 0x70417130407570545470745054bab450b0a5a075a0855480) = box11987_11_gram13_run0 :=
  box11987_11_gram13_run0_eq

def box11987_11_gram13 : Tree 12 := .close 12 0x70417130407570545470745054bab450b0a5a075a0855480
private theorem box11987_11_gram13_checked : box11987_11_gram13.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box11987_11_gram13_run (by decide +kernel)

def box11987_11_gram11 : Tree 12 := .split 2 0x40718470 0 5 (91592069920696) box11987_11_gram12 box11987_11_gram13
private theorem box11987_11_gram11_checked : box11987_11_gram11.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram10_left = true :=
  Tree.checkToFrom_split_eq box11987_11_gram11_run box11987_11_gram11_left_eq box11987_11_gram11_right_eq box11987_11_gram12_checked box11987_11_gram13_checked

private def box11987_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram10_right.bind (run row11987Orientation.signs 3 0x421021303270))).map Grid.toRows)
private def box11987_11_gram14_run0 : Option (Grid 12) := box11987_11_gram14_run0Rows.map Grid.ofRows
private theorem box11987_11_gram14_run0_eq : (box11987_11_gram10_right.bind (run row11987Orientation.signs 3 0x421021303270)) = box11987_11_gram14_run0 := by decide +kernel

private theorem box11987_11_gram14_run : box11987_11_gram10_right.bind (run row11987Orientation.signs 3 0x421021303270) = box11987_11_gram14_run0 :=
  box11987_11_gram14_run0_eq

private def box11987_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram14_run0 0 0 0 5 (91592069920696) false).map Grid.toRows)
private def box11987_11_gram14_left : Option (Grid 12) := box11987_11_gram14_leftRows.map Grid.ofRows
private theorem box11987_11_gram14_left_eq : splitChild? row11987Orientation.signs box11987_11_gram14_run0 0 0 0 5 (91592069920696) false = box11987_11_gram14_left := by decide +kernel

private def box11987_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram14_run0 0 0 0 5 (91592069920696) true).map Grid.toRows)
private def box11987_11_gram14_right : Option (Grid 12) := box11987_11_gram14_rightRows.map Grid.ofRows
private theorem box11987_11_gram14_right_eq : splitChild? row11987Orientation.signs box11987_11_gram14_run0 0 0 0 5 (91592069920696) true = box11987_11_gram14_right := by decide +kernel

private theorem box11987_11_gram15_run : box11987_11_gram14_left.bind (run row11987Orientation.signs 0 0x0) = box11987_11_gram14_left :=
  run_from_zero row11987Orientation.signs 0 box11987_11_gram14_left

private def box11987_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram14_left 0 0 0 7 (95595692563072) false).map Grid.toRows)
private def box11987_11_gram15_left : Option (Grid 12) := box11987_11_gram15_leftRows.map Grid.ofRows
private theorem box11987_11_gram15_left_eq : splitChild? row11987Orientation.signs box11987_11_gram14_left 0 0 0 7 (95595692563072) false = box11987_11_gram15_left := by decide +kernel

private def box11987_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram14_left 0 0 0 7 (95595692563072) true).map Grid.toRows)
private def box11987_11_gram15_right : Option (Grid 12) := box11987_11_gram15_rightRows.map Grid.ofRows
private theorem box11987_11_gram15_right_eq : splitChild? row11987Orientation.signs box11987_11_gram14_left 0 0 0 7 (95595692563072) true = box11987_11_gram15_right := by decide +kernel

private def box11987_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram15_left.bind (run row11987Orientation.signs 7 0x7410407554a0a075a07440717130))).map Grid.toRows)
private def box11987_11_gram16_run0 : Option (Grid 12) := box11987_11_gram16_run0Rows.map Grid.ofRows
private theorem box11987_11_gram16_run0_eq : (box11987_11_gram15_left.bind (run row11987Orientation.signs 7 0x7410407554a0a075a07440717130)) = box11987_11_gram16_run0 := by decide +kernel

private theorem box11987_11_gram16_run : box11987_11_gram15_left.bind (run row11987Orientation.signs 7 0x7410407554a0a075a07440717130) = box11987_11_gram16_run0 :=
  box11987_11_gram16_run0_eq

def box11987_11_gram16 : Tree 12 := .close 7 0x7410407554a0a075a07440717130
private theorem box11987_11_gram16_checked : box11987_11_gram16.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box11987_11_gram16_run (by decide +kernel)

private def box11987_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram15_right.bind (run row11987Orientation.signs 7 0x517454a0a0744071517087507130))).map Grid.toRows)
private def box11987_11_gram17_run0 : Option (Grid 12) := box11987_11_gram17_run0Rows.map Grid.ofRows
private theorem box11987_11_gram17_run0_eq : (box11987_11_gram15_right.bind (run row11987Orientation.signs 7 0x517454a0a0744071517087507130)) = box11987_11_gram17_run0 := by decide +kernel

private theorem box11987_11_gram17_run : box11987_11_gram15_right.bind (run row11987Orientation.signs 7 0x517454a0a0744071517087507130) = box11987_11_gram17_run0 :=
  box11987_11_gram17_run0_eq

private def box11987_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram17_run0 0 0 0 5 (80576053334763) false).map Grid.toRows)
private def box11987_11_gram17_left : Option (Grid 12) := box11987_11_gram17_leftRows.map Grid.ofRows
private theorem box11987_11_gram17_left_eq : splitChild? row11987Orientation.signs box11987_11_gram17_run0 0 0 0 5 (80576053334763) false = box11987_11_gram17_left := by decide +kernel

private def box11987_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram17_run0 0 0 0 5 (80576053334763) true).map Grid.toRows)
private def box11987_11_gram17_right : Option (Grid 12) := box11987_11_gram17_rightRows.map Grid.ofRows
private theorem box11987_11_gram17_right_eq : splitChild? row11987Orientation.signs box11987_11_gram17_run0 0 0 0 5 (80576053334763) true = box11987_11_gram17_right := by decide +kernel

private def box11987_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram17_left.bind (run row11987Orientation.signs 32 0xb08660858694647286526052653276b165b14271b8615120321074ba63a86498a6b784967285a875a37586946174b154647263726172865276b165b1427184a082504250b1508150215021305120531032106174517480736472617276b1427187b5a0b572858475b154b054617276b1407154a0b850b45082504250b150215021305120321074baa0b572855174b154b0548073617276b1407154a0b4508250b150215021305120321074ba87b5a0b572855174b154b0548073617276b1407154a0b850b4508250b150215021305120321074ba87b5a0b572855174b154b05480736172407154a0b850b450825021502130642061205120321074ba87b5a0b572855174b054807376b260724271407154a0b850b450b250825021502130321074bab27687b5a0b55174b0548073407154a0b850b4507450215021303210a0b5b0755174b05482a354a0b450a250215021303210b0a5a075517454a02150))).map Grid.toRows)
private def box11987_11_gram18_run0 : Option (Grid 12) := box11987_11_gram18_run0Rows.map Grid.ofRows
private theorem box11987_11_gram18_run0_eq : (box11987_11_gram17_left.bind (run row11987Orientation.signs 32 0xb08660858694647286526052653276b165b14271b8615120321074ba63a86498a6b784967285a875a37586946174b154647263726172865276b165b1427184a082504250b1508150215021305120531032106174517480736472617276b1427187b5a0b572858475b154b054617276b1407154a0b850b45082504250b150215021305120321074baa0b572855174b154b0548073617276b1407154a0b4508250b150215021305120321074ba87b5a0b572855174b154b0548073617276b1407154a0b850b4508250b150215021305120321074ba87b5a0b572855174b154b05480736172407154a0b850b450825021502130642061205120321074ba87b5a0b572855174b054807376b260724271407154a0b850b450b250825021502130321074bab27687b5a0b55174b0548073407154a0b850b4507450215021303210a0b5b0755174b05482a354a0b450a250215021303210b0a5a075517454a02150)) = box11987_11_gram18_run0 := by decide +kernel

private def box11987_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram18_run0.bind (run row11987Orientation.signs 32 0xb08660858694647286526052653276b165b14271b8615120321074ba63a86498a6b784967285a875a37586946174b154647263726172865276b165b1427184a082504250b1508150215021305120531032106174517480736472617276b1427187b5a0b572858475b154b054617276b1407154a0b850b45082504250b150215021305120321074baa0b572855174b154b0548073617276b1407154a0b4508250b150215021305120321074ba87b5a0b572855174b154b0548073617276b1407154a0b850b4508250b150215021305120321074ba87b5a0b572855174b154b05480736172407154a0b850b450825021502130642061205120321074ba87b5a0b572855174b054807376b260724271407154a0b850b450b250825021502130))).map Grid.toRows)
private def box11987_11_gram18_run32 : Option (Grid 12) := box11987_11_gram18_run32Rows.map Grid.ofRows
private theorem box11987_11_gram18_run32_eq : (box11987_11_gram18_run0.bind (run row11987Orientation.signs 32 0xb08660858694647286526052653276b165b14271b8615120321074ba63a86498a6b784967285a875a37586946174b154647263726172865276b165b1427184a082504250b1508150215021305120531032106174517480736472617276b1427187b5a0b572858475b154b054617276b1407154a0b850b45082504250b150215021305120321074baa0b572855174b154b0548073617276b1407154a0b4508250b150215021305120321074ba87b5a0b572855174b154b0548073617276b1407154a0b850b4508250b150215021305120321074ba87b5a0b572855174b154b05480736172407154a0b850b450825021502130642061205120321074ba87b5a0b572855174b054807376b260724271407154a0b850b450b250825021502130)) = box11987_11_gram18_run32 := by decide +kernel

private def box11987_11_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram18_run32.bind (run row11987Orientation.signs 32 0xb08660858694647286526052653276b165b14271b8615120321074ba63a86498a6b784967285a875a37586946174b154647263726172865276b165b1427184a082504250b1508150215021305120531032106174517480736472617276b1427187b5a0b572858475b154b054617276b1407154a0b850b45082504250b150215021305120321074baa0b572855174b154b0548073617276b1407154a0b4508250b150215021305120321074ba87b5a0b572855174b154b0548073617276b1407154a0b850b4508250b150215021305120321074ba87b5a0b572855174b154))).map Grid.toRows)
private def box11987_11_gram18_run64 : Option (Grid 12) := box11987_11_gram18_run64Rows.map Grid.ofRows
private theorem box11987_11_gram18_run64_eq : (box11987_11_gram18_run32.bind (run row11987Orientation.signs 32 0xb08660858694647286526052653276b165b14271b8615120321074ba63a86498a6b784967285a875a37586946174b154647263726172865276b165b1427184a082504250b1508150215021305120531032106174517480736472617276b1427187b5a0b572858475b154b054617276b1407154a0b850b45082504250b150215021305120321074baa0b572855174b154b0548073617276b1407154a0b4508250b150215021305120321074ba87b5a0b572855174b154b0548073617276b1407154a0b850b4508250b150215021305120321074ba87b5a0b572855174b154)) = box11987_11_gram18_run64 := by decide +kernel

private def box11987_11_gram18_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram18_run64.bind (run row11987Orientation.signs 32 0xb08660858694647286526052653276b165b14271b8615120321074ba63a86498a6b784967285a875a37586946174b154647263726172865276b165b1427184a082504250b1508150215021305120531032106174517480736472617276b1427187b5a0b572858475b154b054617276b1407154a0b850b45082504250b150215021305120321074baa0b572855174b154b0548073617276b1407154a0b450))).map Grid.toRows)
private def box11987_11_gram18_run96 : Option (Grid 12) := box11987_11_gram18_run96Rows.map Grid.ofRows
private theorem box11987_11_gram18_run96_eq : (box11987_11_gram18_run64.bind (run row11987Orientation.signs 32 0xb08660858694647286526052653276b165b14271b8615120321074ba63a86498a6b784967285a875a37586946174b154647263726172865276b165b1427184a082504250b1508150215021305120531032106174517480736472617276b1427187b5a0b572858475b154b054617276b1407154a0b850b45082504250b150215021305120321074baa0b572855174b154b0548073617276b1407154a0b450)) = box11987_11_gram18_run96 := by decide +kernel

private def box11987_11_gram18_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram18_run96.bind (run row11987Orientation.signs 32 0xb08660858694647286526052653276b165b14271b8615120321074ba63a86498a6b784967285a875a37586946174b154647263726172865276b165b1427184a082504250b1508150215021305120531032106174517480736472617276b1))).map Grid.toRows)
private def box11987_11_gram18_run128 : Option (Grid 12) := box11987_11_gram18_run128Rows.map Grid.ofRows
private theorem box11987_11_gram18_run128_eq : (box11987_11_gram18_run96.bind (run row11987Orientation.signs 32 0xb08660858694647286526052653276b165b14271b8615120321074ba63a86498a6b784967285a875a37586946174b154647263726172865276b165b1427184a082504250b1508150215021305120531032106174517480736472617276b1)) = box11987_11_gram18_run128 := by decide +kernel

private def box11987_11_gram18_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram18_run128.bind (run row11987Orientation.signs 15 0xb08660858694647286526052653276b165b14271b8615120321074ba63a8))).map Grid.toRows)
private def box11987_11_gram18_run160 : Option (Grid 12) := box11987_11_gram18_run160Rows.map Grid.ofRows
private theorem box11987_11_gram18_run160_eq : (box11987_11_gram18_run128.bind (run row11987Orientation.signs 15 0xb08660858694647286526052653276b165b14271b8615120321074ba63a8)) = box11987_11_gram18_run160 := by decide +kernel

private theorem box11987_11_gram18_run : box11987_11_gram17_left.bind (run row11987Orientation.signs 175 0xb08660858694647286526052653276b165b14271b8615120321074ba63a86498a6b784967285a875a37586946174b154647263726172865276b165b1427184a082504250b1508150215021305120531032106174517480736472617276b1427187b5a0b572858475b154b054617276b1407154a0b850b45082504250b150215021305120321074baa0b572855174b154b0548073617276b1407154a0b4508250b150215021305120321074ba87b5a0b572855174b154b0548073617276b1407154a0b850b4508250b150215021305120321074ba87b5a0b572855174b154b05480736172407154a0b850b450825021502130642061205120321074ba87b5a0b572855174b054807376b260724271407154a0b850b450b250825021502130321074bab27687b5a0b55174b0548073407154a0b850b4507450215021303210a0b5b0755174b05482a354a0b450a250215021303210b0a5a075517454a02150) = box11987_11_gram18_run160 :=
  run_from_eq row11987Orientation.signs 32 143 0xb08660858694647286526052653276b165b14271b8615120321074ba63a86498a6b784967285a875a37586946174b154647263726172865276b165b1427184a082504250b1508150215021305120531032106174517480736472617276b1427187b5a0b572858475b154b054617276b1407154a0b850b45082504250b150215021305120321074baa0b572855174b154b0548073617276b1407154a0b4508250b150215021305120321074ba87b5a0b572855174b154b0548073617276b1407154a0b850b4508250b150215021305120321074ba87b5a0b572855174b154b05480736172407154a0b850b450825021502130642061205120321074ba87b5a0b572855174b054807376b260724271407154a0b850b450b250825021502130321074bab27687b5a0b55174b0548073407154a0b850b4507450215021303210a0b5b0755174b05482a354a0b450a250215021303210b0a5a075517454a02150 box11987_11_gram18_run0_eq (run_from_eq row11987Orientation.signs 32 111 0xb08660858694647286526052653276b165b14271b8615120321074ba63a86498a6b784967285a875a37586946174b154647263726172865276b165b1427184a082504250b1508150215021305120531032106174517480736472617276b1427187b5a0b572858475b154b054617276b1407154a0b850b45082504250b150215021305120321074baa0b572855174b154b0548073617276b1407154a0b4508250b150215021305120321074ba87b5a0b572855174b154b0548073617276b1407154a0b850b4508250b150215021305120321074ba87b5a0b572855174b154b05480736172407154a0b850b450825021502130642061205120321074ba87b5a0b572855174b054807376b260724271407154a0b850b450b250825021502130 box11987_11_gram18_run32_eq (run_from_eq row11987Orientation.signs 32 79 0xb08660858694647286526052653276b165b14271b8615120321074ba63a86498a6b784967285a875a37586946174b154647263726172865276b165b1427184a082504250b1508150215021305120531032106174517480736472617276b1427187b5a0b572858475b154b054617276b1407154a0b850b45082504250b150215021305120321074baa0b572855174b154b0548073617276b1407154a0b4508250b150215021305120321074ba87b5a0b572855174b154b0548073617276b1407154a0b850b4508250b150215021305120321074ba87b5a0b572855174b154 box11987_11_gram18_run64_eq (run_from_eq row11987Orientation.signs 32 47 0xb08660858694647286526052653276b165b14271b8615120321074ba63a86498a6b784967285a875a37586946174b154647263726172865276b165b1427184a082504250b1508150215021305120531032106174517480736472617276b1427187b5a0b572858475b154b054617276b1407154a0b850b45082504250b150215021305120321074baa0b572855174b154b0548073617276b1407154a0b450 box11987_11_gram18_run96_eq (run_from_eq row11987Orientation.signs 32 15 0xb08660858694647286526052653276b165b14271b8615120321074ba63a86498a6b784967285a875a37586946174b154647263726172865276b165b1427184a082504250b1508150215021305120531032106174517480736472617276b1 box11987_11_gram18_run128_eq (box11987_11_gram18_run160_eq)))))

def box11987_11_gram18 : Tree 12 := .close 175 0xb08660858694647286526052653276b165b14271b8615120321074ba63a86498a6b784967285a875a37586946174b154647263726172865276b165b1427184a082504250b1508150215021305120531032106174517480736472617276b1427187b5a0b572858475b154b054617276b1407154a0b850b45082504250b150215021305120321074baa0b572855174b154b0548073617276b1407154a0b4508250b150215021305120321074ba87b5a0b572855174b154b0548073617276b1407154a0b850b4508250b150215021305120321074ba87b5a0b572855174b154b05480736172407154a0b850b450825021502130642061205120321074ba87b5a0b572855174b054807376b260724271407154a0b850b450b250825021502130321074bab27687b5a0b55174b0548073407154a0b850b4507450215021303210a0b5b0755174b05482a354a0b450a250215021303210b0a5a075517454a02150
private theorem box11987_11_gram18_checked : box11987_11_gram18.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box11987_11_gram18_run (by decide +kernel)

private def box11987_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram17_right.bind (run row11987Orientation.signs 9 0xb2857285825082a5b875b07580738750a250))).map Grid.toRows)
private def box11987_11_gram19_run0 : Option (Grid 12) := box11987_11_gram19_run0Rows.map Grid.ofRows
private theorem box11987_11_gram19_run0_eq : (box11987_11_gram17_right.bind (run row11987Orientation.signs 9 0xb2857285825082a5b875b07580738750a250)) = box11987_11_gram19_run0 := by decide +kernel

private theorem box11987_11_gram19_run : box11987_11_gram17_right.bind (run row11987Orientation.signs 9 0xb2857285825082a5b875b07580738750a250) = box11987_11_gram19_run0 :=
  box11987_11_gram19_run0_eq

private def box11987_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram19_run0 0 0 0 7 (106590959836457) false).map Grid.toRows)
private def box11987_11_gram19_left : Option (Grid 12) := box11987_11_gram19_leftRows.map Grid.ofRows
private theorem box11987_11_gram19_left_eq : splitChild? row11987Orientation.signs box11987_11_gram19_run0 0 0 0 7 (106590959836457) false = box11987_11_gram19_left := by decide +kernel

private def box11987_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram19_run0 0 0 0 7 (106590959836457) true).map Grid.toRows)
private def box11987_11_gram19_right : Option (Grid 12) := box11987_11_gram19_rightRows.map Grid.ofRows
private theorem box11987_11_gram19_right_eq : splitChild? row11987Orientation.signs box11987_11_gram19_run0 0 0 0 7 (106590959836457) true = box11987_11_gram19_right := by decide +kernel

private def box11987_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram19_left.bind (run row11987Orientation.signs 32 0x90849064807364729062605276b165b14271407184a061708450215074ba60b8a0b742b6b27687b58694617451746074b154b0548073924360b2647276b1407184a054a061705170b850b4508450b250321074ba51b7a0b742b6b27687b593846074b154b05460b26472617276b1407184a054a04370b170b850b45084507450b2502150642061204310a0b7b276b07590a45174b154b05476b26172407174a054a0b45042505120b276b0a5b175a075a07476b2607242714071217072507130))).map Grid.toRows)
private def box11987_11_gram20_run0 : Option (Grid 12) := box11987_11_gram20_run0Rows.map Grid.ofRows
private theorem box11987_11_gram20_run0_eq : (box11987_11_gram19_left.bind (run row11987Orientation.signs 32 0x90849064807364729062605276b165b14271407184a061708450215074ba60b8a0b742b6b27687b58694617451746074b154b0548073924360b2647276b1407184a054a061705170b850b4508450b250321074ba51b7a0b742b6b27687b593846074b154b05460b26472617276b1407184a054a04370b170b850b45084507450b2502150642061204310a0b7b276b07590a45174b154b05476b26172407174a054a0b45042505120b276b0a5b175a075a07476b2607242714071217072507130)) = box11987_11_gram20_run0 := by decide +kernel

private def box11987_11_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram20_run0.bind (run row11987Orientation.signs 32 0x90849064807364729062605276b165b14271407184a061708450215074ba60b8a0b742b6b27687b58694617451746074b154b0548073924360b2647276b1407184a054a061705170b850b4508450b250321074ba51b7a0b742b6b27687b593846074b154b05460b26472617276b1407184a054a04370b170b850b45084507450))).map Grid.toRows)
private def box11987_11_gram20_run32 : Option (Grid 12) := box11987_11_gram20_run32Rows.map Grid.ofRows
private theorem box11987_11_gram20_run32_eq : (box11987_11_gram20_run0.bind (run row11987Orientation.signs 32 0x90849064807364729062605276b165b14271407184a061708450215074ba60b8a0b742b6b27687b58694617451746074b154b0548073924360b2647276b1407184a054a061705170b850b4508450b250321074ba51b7a0b742b6b27687b593846074b154b05460b26472617276b1407184a054a04370b170b850b45084507450)) = box11987_11_gram20_run32 := by decide +kernel

private def box11987_11_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram20_run32.bind (run row11987Orientation.signs 32 0x90849064807364729062605276b165b14271407184a061708450215074ba60b8a0b742b6b27687b58694617451746074b154b0548073924360b2647276b14071))).map Grid.toRows)
private def box11987_11_gram20_run64 : Option (Grid 12) := box11987_11_gram20_run64Rows.map Grid.ofRows
private theorem box11987_11_gram20_run64_eq : (box11987_11_gram20_run32.bind (run row11987Orientation.signs 32 0x90849064807364729062605276b165b14271407184a061708450215074ba60b8a0b742b6b27687b58694617451746074b154b0548073924360b2647276b14071)) = box11987_11_gram20_run64 := by decide +kernel

private theorem box11987_11_gram20_run : box11987_11_gram19_left.bind (run row11987Orientation.signs 96 0x90849064807364729062605276b165b14271407184a061708450215074ba60b8a0b742b6b27687b58694617451746074b154b0548073924360b2647276b1407184a054a061705170b850b4508450b250321074ba51b7a0b742b6b27687b593846074b154b05460b26472617276b1407184a054a04370b170b850b45084507450b2502150642061204310a0b7b276b07590a45174b154b05476b26172407174a054a0b45042505120b276b0a5b175a075a07476b2607242714071217072507130) = box11987_11_gram20_run64 :=
  run_from_eq row11987Orientation.signs 32 64 0x90849064807364729062605276b165b14271407184a061708450215074ba60b8a0b742b6b27687b58694617451746074b154b0548073924360b2647276b1407184a054a061705170b850b4508450b250321074ba51b7a0b742b6b27687b593846074b154b05460b26472617276b1407184a054a04370b170b850b45084507450b2502150642061204310a0b7b276b07590a45174b154b05476b26172407174a054a0b45042505120b276b0a5b175a075a07476b2607242714071217072507130 box11987_11_gram20_run0_eq (run_from_eq row11987Orientation.signs 32 32 0x90849064807364729062605276b165b14271407184a061708450215074ba60b8a0b742b6b27687b58694617451746074b154b0548073924360b2647276b1407184a054a061705170b850b4508450b250321074ba51b7a0b742b6b27687b593846074b154b05460b26472617276b1407184a054a04370b170b850b45084507450 box11987_11_gram20_run32_eq (box11987_11_gram20_run64_eq))

def box11987_11_gram20 : Tree 12 := .close 96 0x90849064807364729062605276b165b14271407184a061708450215074ba60b8a0b742b6b27687b58694617451746074b154b0548073924360b2647276b1407184a054a061705170b850b4508450b250321074ba51b7a0b742b6b27687b593846074b154b05460b26472617276b1407184a054a04370b170b850b45084507450b2502150642061204310a0b7b276b07590a45174b154b05476b26172407174a054a0b45042505120b276b0a5b175a075a07476b2607242714071217072507130
private theorem box11987_11_gram20_checked : box11987_11_gram20.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box11987_11_gram20_run (by decide +kernel)

private def box11987_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram19_right.bind (run row11987Orientation.signs 32 0x429892b6b9859243427195802130938490849041403184a04370845042504310b2859184403184a04370817084508250431095a8a0b7b875a875b07580734071327087507130))).map Grid.toRows)
private def box11987_11_gram21_run0 : Option (Grid 12) := box11987_11_gram21_run0Rows.map Grid.ofRows
private theorem box11987_11_gram21_run0_eq : (box11987_11_gram19_right.bind (run row11987Orientation.signs 32 0x429892b6b9859243427195802130938490849041403184a04370845042504310b2859184403184a04370817084508250431095a8a0b7b875a875b07580734071327087507130)) = box11987_11_gram21_run0 := by decide +kernel

private def box11987_11_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram21_run0.bind (run row11987Orientation.signs 3 0x429892b6b985))).map Grid.toRows)
private def box11987_11_gram21_run32 : Option (Grid 12) := box11987_11_gram21_run32Rows.map Grid.ofRows
private theorem box11987_11_gram21_run32_eq : (box11987_11_gram21_run0.bind (run row11987Orientation.signs 3 0x429892b6b985)) = box11987_11_gram21_run32 := by decide +kernel

private theorem box11987_11_gram21_run : box11987_11_gram19_right.bind (run row11987Orientation.signs 35 0x429892b6b9859243427195802130938490849041403184a04370845042504310b2859184403184a04370817084508250431095a8a0b7b875a875b07580734071327087507130) = box11987_11_gram21_run32 :=
  run_from_eq row11987Orientation.signs 32 3 0x429892b6b9859243427195802130938490849041403184a04370845042504310b2859184403184a04370817084508250431095a8a0b7b875a875b07580734071327087507130 box11987_11_gram21_run0_eq (box11987_11_gram21_run32_eq)

def box11987_11_gram21 : Tree 12 := .close 35 0x429892b6b9859243427195802130938490849041403184a04370845042504310b2859184403184a04370817084508250431095a8a0b7b875a875b07580734071327087507130
private theorem box11987_11_gram21_checked : box11987_11_gram21.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box11987_11_gram21_run (by decide +kernel)

def box11987_11_gram19 : Tree 12 := .split 9 0xb2857285825082a5b875b07580738750a250 0 7 (106590959836457) box11987_11_gram20 box11987_11_gram21
private theorem box11987_11_gram19_checked : box11987_11_gram19.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box11987_11_gram19_run box11987_11_gram19_left_eq box11987_11_gram19_right_eq box11987_11_gram20_checked box11987_11_gram21_checked

def box11987_11_gram17 : Tree 12 := .split 7 0x517454a0a0744071517087507130 0 5 (80576053334763) box11987_11_gram18 box11987_11_gram19
private theorem box11987_11_gram17_checked : box11987_11_gram17.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box11987_11_gram17_run box11987_11_gram17_left_eq box11987_11_gram17_right_eq box11987_11_gram18_checked box11987_11_gram19_checked

def box11987_11_gram15 : Tree 12 := .split 0 0x0 0 7 (95595692563072) box11987_11_gram16 box11987_11_gram17
private theorem box11987_11_gram15_checked : box11987_11_gram15.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box11987_11_gram15_run box11987_11_gram15_left_eq box11987_11_gram15_right_eq box11987_11_gram16_checked box11987_11_gram17_checked

private def box11987_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram14_right.bind (run row11987Orientation.signs 3 0xb085a0858750))).map Grid.toRows)
private def box11987_11_gram22_run0 : Option (Grid 12) := box11987_11_gram22_run0Rows.map Grid.ofRows
private theorem box11987_11_gram22_run0_eq : (box11987_11_gram14_right.bind (run row11987Orientation.signs 3 0xb085a0858750)) = box11987_11_gram22_run0 := by decide +kernel

private theorem box11987_11_gram22_run : box11987_11_gram14_right.bind (run row11987Orientation.signs 3 0xb085a0858750) = box11987_11_gram22_run0 :=
  box11987_11_gram22_run0_eq

private def box11987_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram22_run0 0 0 0 7 (95595692563072) false).map Grid.toRows)
private def box11987_11_gram22_left : Option (Grid 12) := box11987_11_gram22_leftRows.map Grid.ofRows
private theorem box11987_11_gram22_left_eq : splitChild? row11987Orientation.signs box11987_11_gram22_run0 0 0 0 7 (95595692563072) false = box11987_11_gram22_left := by decide +kernel

private def box11987_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram22_run0 0 0 0 7 (95595692563072) true).map Grid.toRows)
private def box11987_11_gram22_right : Option (Grid 12) := box11987_11_gram22_rightRows.map Grid.ofRows
private theorem box11987_11_gram22_right_eq : splitChild? row11987Orientation.signs box11987_11_gram22_run0 0 0 0 7 (95595692563072) true = box11987_11_gram22_right := by decide +kernel

private def box11987_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram22_left.bind (run row11987Orientation.signs 6 0x8470431090a4a07440717130))).map Grid.toRows)
private def box11987_11_gram23_run0 : Option (Grid 12) := box11987_11_gram23_run0Rows.map Grid.ofRows
private theorem box11987_11_gram23_run0_eq : (box11987_11_gram22_left.bind (run row11987Orientation.signs 6 0x8470431090a4a07440717130)) = box11987_11_gram23_run0 := by decide +kernel

private theorem box11987_11_gram23_run : box11987_11_gram22_left.bind (run row11987Orientation.signs 6 0x8470431090a4a07440717130) = box11987_11_gram23_run0 :=
  box11987_11_gram23_run0_eq

private def box11987_11_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram23_run0 0 0 0 5 (102608086506629) false).map Grid.toRows)
private def box11987_11_gram23_left : Option (Grid 12) := box11987_11_gram23_leftRows.map Grid.ofRows
private theorem box11987_11_gram23_left_eq : splitChild? row11987Orientation.signs box11987_11_gram23_run0 0 0 0 5 (102608086506629) false = box11987_11_gram23_left := by decide +kernel

private def box11987_11_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram23_run0 0 0 0 5 (102608086506629) true).map Grid.toRows)
private def box11987_11_gram23_right : Option (Grid 12) := box11987_11_gram23_rightRows.map Grid.ofRows
private theorem box11987_11_gram23_right_eq : splitChild? row11987Orientation.signs box11987_11_gram23_run0 0 0 0 5 (102608086506629) true = box11987_11_gram23_right := by decide +kernel

private def box11987_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram23_left.bind (run row11987Orientation.signs 32 0x407174ba87b5807376b260b26172b850b450b25021506120b27690a45174b154b05476b260724071a9805470217074ba51b7b27687b5a0b572854071b170b850b4507450b250825082a5a875b07590a4b154b05454a0b450a250a0b5b0a5a075b05454a0b4505120))).map Grid.toRows)
private def box11987_11_gram24_run0 : Option (Grid 12) := box11987_11_gram24_run0Rows.map Grid.ofRows
private theorem box11987_11_gram24_run0_eq : (box11987_11_gram23_left.bind (run row11987Orientation.signs 32 0x407174ba87b5807376b260b26172b850b450b25021506120b27690a45174b154b05476b260724071a9805470217074ba51b7b27687b5a0b572854071b170b850b4507450b250825082a5a875b07590a4b154b05454a0b450a250a0b5b0a5a075b05454a0b4505120)) = box11987_11_gram24_run0 := by decide +kernel

private def box11987_11_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram24_run0.bind (run row11987Orientation.signs 20 0x407174ba87b5807376b260b26172b850b450b25021506120b27690a45174b154b05476b260724071))).map Grid.toRows)
private def box11987_11_gram24_run32 : Option (Grid 12) := box11987_11_gram24_run32Rows.map Grid.ofRows
private theorem box11987_11_gram24_run32_eq : (box11987_11_gram24_run0.bind (run row11987Orientation.signs 20 0x407174ba87b5807376b260b26172b850b450b25021506120b27690a45174b154b05476b260724071)) = box11987_11_gram24_run32 := by decide +kernel

private theorem box11987_11_gram24_run : box11987_11_gram23_left.bind (run row11987Orientation.signs 52 0x407174ba87b5807376b260b26172b850b450b25021506120b27690a45174b154b05476b260724071a9805470217074ba51b7b27687b5a0b572854071b170b850b4507450b250825082a5a875b07590a4b154b05454a0b450a250a0b5b0a5a075b05454a0b4505120) = box11987_11_gram24_run32 :=
  run_from_eq row11987Orientation.signs 32 20 0x407174ba87b5807376b260b26172b850b450b25021506120b27690a45174b154b05476b260724071a9805470217074ba51b7b27687b5a0b572854071b170b850b4507450b250825082a5a875b07590a4b154b05454a0b450a250a0b5b0a5a075b05454a0b4505120 box11987_11_gram24_run0_eq (box11987_11_gram24_run32_eq)

private def box11987_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram24_run32 0 0 0 7 (84600425289687) false).map Grid.toRows)
private def box11987_11_gram24_left : Option (Grid 12) := box11987_11_gram24_leftRows.map Grid.ofRows
private theorem box11987_11_gram24_left_eq : splitChild? row11987Orientation.signs box11987_11_gram24_run32 0 0 0 7 (84600425289687) false = box11987_11_gram24_left := by decide +kernel

private def box11987_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram24_run32 0 0 0 7 (84600425289687) true).map Grid.toRows)
private def box11987_11_gram24_right : Option (Grid 12) := box11987_11_gram24_rightRows.map Grid.ofRows
private theorem box11987_11_gram24_right_eq : splitChild? row11987Orientation.signs box11987_11_gram24_run32 0 0 0 7 (84600425289687) true = box11987_11_gram24_right := by decide +kernel

private def box11987_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram24_left.bind (run row11987Orientation.signs 5 0x70544051547051707130))).map Grid.toRows)
private def box11987_11_gram25_run0 : Option (Grid 12) := box11987_11_gram25_run0Rows.map Grid.ofRows
private theorem box11987_11_gram25_run0_eq : (box11987_11_gram24_left.bind (run row11987Orientation.signs 5 0x70544051547051707130)) = box11987_11_gram25_run0 := by decide +kernel

private theorem box11987_11_gram25_run : box11987_11_gram24_left.bind (run row11987Orientation.signs 5 0x70544051547051707130) = box11987_11_gram25_run0 :=
  box11987_11_gram25_run0_eq

def box11987_11_gram25 : Tree 12 := .close 5 0x70544051547051707130
private theorem box11987_11_gram25_checked : box11987_11_gram25.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box11987_11_gram25_run (by decide +kernel)

private def box11987_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram24_right.bind (run row11987Orientation.signs 32 0x42909240429892b690b6b98590846074b05480738753924360b2647276b14071958084705470537043706170b850b45084507450b250825061506520531095a851b742b6b276a8759384908451746074b054807376b14271407184706470547043703270b17061702170845072507130))).map Grid.toRows)
private def box11987_11_gram26_run0 : Option (Grid 12) := box11987_11_gram26_run0Rows.map Grid.ofRows
private theorem box11987_11_gram26_run0_eq : (box11987_11_gram24_right.bind (run row11987Orientation.signs 32 0x42909240429892b690b6b98590846074b05480738753924360b2647276b14071958084705470537043706170b850b45084507450b250825061506520531095a851b742b6b276a8759384908451746074b054807376b14271407184706470547043703270b17061702170845072507130)) = box11987_11_gram26_run0 := by decide +kernel

private def box11987_11_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram26_run0.bind (run row11987Orientation.signs 24 0x42909240429892b690b6b98590846074b05480738753924360b2647276b14071958084705470537043706170b850b450))).map Grid.toRows)
private def box11987_11_gram26_run32 : Option (Grid 12) := box11987_11_gram26_run32Rows.map Grid.ofRows
private theorem box11987_11_gram26_run32_eq : (box11987_11_gram26_run0.bind (run row11987Orientation.signs 24 0x42909240429892b690b6b98590846074b05480738753924360b2647276b14071958084705470537043706170b850b450)) = box11987_11_gram26_run32 := by decide +kernel

private theorem box11987_11_gram26_run : box11987_11_gram24_right.bind (run row11987Orientation.signs 56 0x42909240429892b690b6b98590846074b05480738753924360b2647276b14071958084705470537043706170b850b45084507450b250825061506520531095a851b742b6b276a8759384908451746074b054807376b14271407184706470547043703270b17061702170845072507130) = box11987_11_gram26_run32 :=
  run_from_eq row11987Orientation.signs 32 24 0x42909240429892b690b6b98590846074b05480738753924360b2647276b14071958084705470537043706170b850b45084507450b250825061506520531095a851b742b6b276a8759384908451746074b054807376b14271407184706470547043703270b17061702170845072507130 box11987_11_gram26_run0_eq (box11987_11_gram26_run32_eq)

def box11987_11_gram26 : Tree 12 := .close 56 0x42909240429892b690b6b98590846074b05480738753924360b2647276b14071958084705470537043706170b850b45084507450b250825061506520531095a851b742b6b276a8759384908451746074b054807376b14271407184706470547043703270b17061702170845072507130
private theorem box11987_11_gram26_checked : box11987_11_gram26.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box11987_11_gram26_run (by decide +kernel)

def box11987_11_gram24 : Tree 12 := .split 52 0x407174ba87b5807376b260b26172b850b450b25021506120b27690a45174b154b05476b260724071a9805470217074ba51b7b27687b5a0b572854071b170b850b4507450b250825082a5a875b07590a4b154b05454a0b450a250a0b5b0a5a075b05454a0b4505120 0 7 (84600425289687) box11987_11_gram25 box11987_11_gram26
private theorem box11987_11_gram24_checked : box11987_11_gram24.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram23_left = true :=
  Tree.checkToFrom_split_eq box11987_11_gram24_run box11987_11_gram24_left_eq box11987_11_gram24_right_eq box11987_11_gram25_checked box11987_11_gram26_checked

private def box11987_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram23_right.bind (run row11987Orientation.signs 24 0x92b6b2a7b985978592859580908490a4a980728590a4a9808450a250825095a882a5a085b875a875a07580738750a250))).map Grid.toRows)
private def box11987_11_gram27_run0 : Option (Grid 12) := box11987_11_gram27_run0Rows.map Grid.ofRows
private theorem box11987_11_gram27_run0_eq : (box11987_11_gram23_right.bind (run row11987Orientation.signs 24 0x92b6b2a7b985978592859580908490a4a980728590a4a9808450a250825095a882a5a085b875a875a07580738750a250)) = box11987_11_gram27_run0 := by decide +kernel

private theorem box11987_11_gram27_run : box11987_11_gram23_right.bind (run row11987Orientation.signs 24 0x92b6b2a7b985978592859580908490a4a980728590a4a9808450a250825095a882a5a085b875a875a07580738750a250) = box11987_11_gram27_run0 :=
  box11987_11_gram27_run0_eq

private def box11987_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram27_run0 0 0 0 7 (84600425289687) false).map Grid.toRows)
private def box11987_11_gram27_left : Option (Grid 12) := box11987_11_gram27_leftRows.map Grid.ofRows
private theorem box11987_11_gram27_left_eq : splitChild? row11987Orientation.signs box11987_11_gram27_run0 0 0 0 7 (84600425289687) false = box11987_11_gram27_left := by decide +kernel

private def box11987_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram27_run0 0 0 0 7 (84600425289687) true).map Grid.toRows)
private def box11987_11_gram27_right : Option (Grid 12) := box11987_11_gram27_rightRows.map Grid.ofRows
private theorem box11987_11_gram27_right_eq : splitChild? row11987Orientation.signs box11987_11_gram27_run0 0 0 0 7 (84600425289687) true = box11987_11_gram27_right := by decide +kernel

private def box11987_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram27_left.bind (run row11987Orientation.signs 22 0xb296b28592858294927497839243934297419580425043109384908491724271407184704370327021707130))).map Grid.toRows)
private def box11987_11_gram28_run0 : Option (Grid 12) := box11987_11_gram28_run0Rows.map Grid.ofRows
private theorem box11987_11_gram28_run0_eq : (box11987_11_gram27_left.bind (run row11987Orientation.signs 22 0xb296b28592858294927497839243934297419580425043109384908491724271407184704370327021707130)) = box11987_11_gram28_run0 := by decide +kernel

private theorem box11987_11_gram28_run : box11987_11_gram27_left.bind (run row11987Orientation.signs 22 0xb296b28592858294927497839243934297419580425043109384908491724271407184704370327021707130) = box11987_11_gram28_run0 :=
  box11987_11_gram28_run0_eq

def box11987_11_gram28 : Tree 12 := .close 22 0xb296b28592858294927497839243934297419580425043109384908491724271407184704370327021707130
private theorem box11987_11_gram28_checked : box11987_11_gram28.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram27_left = true :=
  Tree.checkToFrom_close_eq box11987_11_gram28_run (by decide +kernel)

private def box11987_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram27_right.bind (run row11987Orientation.signs 24 0x907497839072905297429342958095a8429892b6b985b285b875a8759384908442714071847043703270217087507130))).map Grid.toRows)
private def box11987_11_gram29_run0 : Option (Grid 12) := box11987_11_gram29_run0Rows.map Grid.ofRows
private theorem box11987_11_gram29_run0_eq : (box11987_11_gram27_right.bind (run row11987Orientation.signs 24 0x907497839072905297429342958095a8429892b6b985b285b875a8759384908442714071847043703270217087507130)) = box11987_11_gram29_run0 := by decide +kernel

private theorem box11987_11_gram29_run : box11987_11_gram27_right.bind (run row11987Orientation.signs 24 0x907497839072905297429342958095a8429892b6b985b285b875a8759384908442714071847043703270217087507130) = box11987_11_gram29_run0 :=
  box11987_11_gram29_run0_eq

def box11987_11_gram29 : Tree 12 := .close 24 0x907497839072905297429342958095a8429892b6b985b285b875a8759384908442714071847043703270217087507130
private theorem box11987_11_gram29_checked : box11987_11_gram29.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram27_right = true :=
  Tree.checkToFrom_close_eq box11987_11_gram29_run (by decide +kernel)

def box11987_11_gram27 : Tree 12 := .split 24 0x92b6b2a7b985978592859580908490a4a980728590a4a9808450a250825095a882a5a085b875a875a07580738750a250 0 7 (84600425289687) box11987_11_gram28 box11987_11_gram29
private theorem box11987_11_gram27_checked : box11987_11_gram27.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram23_right = true :=
  Tree.checkToFrom_split_eq box11987_11_gram27_run box11987_11_gram27_left_eq box11987_11_gram27_right_eq box11987_11_gram28_checked box11987_11_gram29_checked

def box11987_11_gram23 : Tree 12 := .split 6 0x8470431090a4a07440717130 0 5 (102608086506629) box11987_11_gram24 box11987_11_gram27
private theorem box11987_11_gram23_checked : box11987_11_gram23.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram22_left = true :=
  Tree.checkToFrom_split_eq box11987_11_gram23_run box11987_11_gram23_left_eq box11987_11_gram23_right_eq box11987_11_gram24_checked box11987_11_gram27_checked

private def box11987_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram22_right.bind (run row11987Orientation.signs 19 0x84a054a053a8a0b7b875b07590a4a07482738073617260724271407132705170217087507130))).map Grid.toRows)
private def box11987_11_gram30_run0 : Option (Grid 12) := box11987_11_gram30_run0Rows.map Grid.ofRows
private theorem box11987_11_gram30_run0_eq : (box11987_11_gram22_right.bind (run row11987Orientation.signs 19 0x84a054a053a8a0b7b875b07590a4a07482738073617260724271407132705170217087507130)) = box11987_11_gram30_run0 := by decide +kernel

private theorem box11987_11_gram30_run : box11987_11_gram22_right.bind (run row11987Orientation.signs 19 0x84a054a053a8a0b7b875b07590a4a07482738073617260724271407132705170217087507130) = box11987_11_gram30_run0 :=
  box11987_11_gram30_run0_eq

private def box11987_11_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram30_run0 0 0 0 5 (102608086506629) false).map Grid.toRows)
private def box11987_11_gram30_left : Option (Grid 12) := box11987_11_gram30_leftRows.map Grid.ofRows
private theorem box11987_11_gram30_left_eq : splitChild? row11987Orientation.signs box11987_11_gram30_run0 0 0 0 5 (102608086506629) false = box11987_11_gram30_left := by decide +kernel

private def box11987_11_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram30_run0 0 0 0 5 (102608086506629) true).map Grid.toRows)
private def box11987_11_gram30_right : Option (Grid 12) := box11987_11_gram30_rightRows.map Grid.ofRows
private theorem box11987_11_gram30_right_eq : splitChild? row11987Orientation.signs box11987_11_gram30_run0 0 0 0 5 (102608086506629) true = box11987_11_gram30_right := by decide +kernel

private def box11987_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram30_left.bind (run row11987Orientation.signs 14 0x76b2b276b15476b26120b27676b284a0b2857285a075b45084508250))).map Grid.toRows)
private def box11987_11_gram31_run0 : Option (Grid 12) := box11987_11_gram31_run0Rows.map Grid.ofRows
private theorem box11987_11_gram31_run0_eq : (box11987_11_gram30_left.bind (run row11987Orientation.signs 14 0x76b2b276b15476b26120b27676b284a0b2857285a075b45084508250)) = box11987_11_gram31_run0 := by decide +kernel

private theorem box11987_11_gram31_run : box11987_11_gram30_left.bind (run row11987Orientation.signs 14 0x76b2b276b15476b26120b27676b284a0b2857285a075b45084508250) = box11987_11_gram31_run0 :=
  box11987_11_gram31_run0_eq

private def box11987_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram31_run0 0 0 0 7 (106590959836457) false).map Grid.toRows)
private def box11987_11_gram31_left : Option (Grid 12) := box11987_11_gram31_leftRows.map Grid.ofRows
private theorem box11987_11_gram31_left_eq : splitChild? row11987Orientation.signs box11987_11_gram31_run0 0 0 0 7 (106590959836457) false = box11987_11_gram31_left := by decide +kernel

private def box11987_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11987Orientation.signs box11987_11_gram31_run0 0 0 0 7 (106590959836457) true).map Grid.toRows)
private def box11987_11_gram31_right : Option (Grid 12) := box11987_11_gram31_rightRows.map Grid.ofRows
private theorem box11987_11_gram31_right_eq : splitChild? row11987Orientation.signs box11987_11_gram31_run0 0 0 0 7 (106590959836457) true = box11987_11_gram31_right := by decide +kernel

private def box11987_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram31_left.bind (run row11987Orientation.signs 10 0x429892b6b9859285958090844271407121707130))).map Grid.toRows)
private def box11987_11_gram32_run0 : Option (Grid 12) := box11987_11_gram32_run0Rows.map Grid.ofRows
private theorem box11987_11_gram32_run0_eq : (box11987_11_gram31_left.bind (run row11987Orientation.signs 10 0x429892b6b9859285958090844271407121707130)) = box11987_11_gram32_run0 := by decide +kernel

private theorem box11987_11_gram32_run : box11987_11_gram31_left.bind (run row11987Orientation.signs 10 0x429892b6b9859285958090844271407121707130) = box11987_11_gram32_run0 :=
  box11987_11_gram32_run0_eq

def box11987_11_gram32 : Tree 12 := .close 10 0x429892b6b9859285958090844271407121707130
private theorem box11987_11_gram32_checked : box11987_11_gram32.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box11987_11_gram32_run (by decide +kernel)

private def box11987_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram31_right.bind (run row11987Orientation.signs 32 0x80949062605265b192716071403197a084a097804370b1702130431051b7b075a075918490846174807376b2647261724271407164703270b17081702170875072307130))).map Grid.toRows)
private def box11987_11_gram33_run0 : Option (Grid 12) := box11987_11_gram33_run0Rows.map Grid.ofRows
private theorem box11987_11_gram33_run0_eq : (box11987_11_gram31_right.bind (run row11987Orientation.signs 32 0x80949062605265b192716071403197a084a097804370b1702130431051b7b075a075918490846174807376b2647261724271407164703270b17081702170875072307130)) = box11987_11_gram33_run0 := by decide +kernel

private def box11987_11_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram33_run0.bind (run row11987Orientation.signs 2 0x80949062))).map Grid.toRows)
private def box11987_11_gram33_run32 : Option (Grid 12) := box11987_11_gram33_run32Rows.map Grid.ofRows
private theorem box11987_11_gram33_run32_eq : (box11987_11_gram33_run0.bind (run row11987Orientation.signs 2 0x80949062)) = box11987_11_gram33_run32 := by decide +kernel

private theorem box11987_11_gram33_run : box11987_11_gram31_right.bind (run row11987Orientation.signs 34 0x80949062605265b192716071403197a084a097804370b1702130431051b7b075a075918490846174807376b2647261724271407164703270b17081702170875072307130) = box11987_11_gram33_run32 :=
  run_from_eq row11987Orientation.signs 32 2 0x80949062605265b192716071403197a084a097804370b1702130431051b7b075a075918490846174807376b2647261724271407164703270b17081702170875072307130 box11987_11_gram33_run0_eq (box11987_11_gram33_run32_eq)

def box11987_11_gram33 : Tree 12 := .close 34 0x80949062605265b192716071403197a084a097804370b1702130431051b7b075a075918490846174807376b2647261724271407164703270b17081702170875072307130
private theorem box11987_11_gram33_checked : box11987_11_gram33.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box11987_11_gram33_run (by decide +kernel)

def box11987_11_gram31 : Tree 12 := .split 14 0x76b2b276b15476b26120b27676b284a0b2857285a075b45084508250 0 7 (106590959836457) box11987_11_gram32 box11987_11_gram33
private theorem box11987_11_gram31_checked : box11987_11_gram31.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram30_left = true :=
  Tree.checkToFrom_split_eq box11987_11_gram31_run box11987_11_gram31_left_eq box11987_11_gram31_right_eq box11987_11_gram32_checked box11987_11_gram33_checked

private def box11987_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram30_right.bind (run row11987Orientation.signs 32 0x9086869460949084807386b264b290b260b26472b962905276b1b98192714271407186b076b097a084a074a082a097809580b480b17081702170a250b13071306420612084ba95a8b3a890a892b672b670a5b285b085a085b875a875b075a07591849084807360528170875084508250425021505130))).map Grid.toRows)
private def box11987_11_gram34_run0 : Option (Grid 12) := box11987_11_gram34_run0Rows.map Grid.ofRows
private theorem box11987_11_gram34_run0_eq : (box11987_11_gram30_right.bind (run row11987Orientation.signs 32 0x9086869460949084807386b264b290b260b26472b962905276b1b98192714271407186b076b097a084a074a082a097809580b480b17081702170a250b13071306420612084ba95a8b3a890a892b672b670a5b285b085a085b875a875b075a07591849084807360528170875084508250425021505130)) = box11987_11_gram34_run0 := by decide +kernel

private def box11987_11_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11987_11_gram34_run0.bind (run row11987Orientation.signs 27 0x9086869460949084807386b264b290b260b26472b962905276b1b98192714271407186b076b097a084a074a082a097809580b480b170))).map Grid.toRows)
private def box11987_11_gram34_run32 : Option (Grid 12) := box11987_11_gram34_run32Rows.map Grid.ofRows
private theorem box11987_11_gram34_run32_eq : (box11987_11_gram34_run0.bind (run row11987Orientation.signs 27 0x9086869460949084807386b264b290b260b26472b962905276b1b98192714271407186b076b097a084a074a082a097809580b480b170)) = box11987_11_gram34_run32 := by decide +kernel

private theorem box11987_11_gram34_run : box11987_11_gram30_right.bind (run row11987Orientation.signs 59 0x9086869460949084807386b264b290b260b26472b962905276b1b98192714271407186b076b097a084a074a082a097809580b480b17081702170a250b13071306420612084ba95a8b3a890a892b672b670a5b285b085a085b875a875b075a07591849084807360528170875084508250425021505130) = box11987_11_gram34_run32 :=
  run_from_eq row11987Orientation.signs 32 27 0x9086869460949084807386b264b290b260b26472b962905276b1b98192714271407186b076b097a084a074a082a097809580b480b17081702170a250b13071306420612084ba95a8b3a890a892b672b670a5b285b085a085b875a875b075a07591849084807360528170875084508250425021505130 box11987_11_gram34_run0_eq (box11987_11_gram34_run32_eq)

def box11987_11_gram34 : Tree 12 := .close 59 0x9086869460949084807386b264b290b260b26472b962905276b1b98192714271407186b076b097a084a074a082a097809580b480b17081702170a250b13071306420612084ba95a8b3a890a892b672b670a5b285b085a085b875a875b075a07591849084807360528170875084508250425021505130
private theorem box11987_11_gram34_checked : box11987_11_gram34.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram30_right = true :=
  Tree.checkToFrom_close_eq box11987_11_gram34_run (by decide +kernel)

def box11987_11_gram30 : Tree 12 := .split 19 0x84a054a053a8a0b7b875b07590a4a07482738073617260724271407132705170217087507130 0 5 (102608086506629) box11987_11_gram31 box11987_11_gram34
private theorem box11987_11_gram30_checked : box11987_11_gram30.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box11987_11_gram30_run box11987_11_gram30_left_eq box11987_11_gram30_right_eq box11987_11_gram31_checked box11987_11_gram34_checked

def box11987_11_gram22 : Tree 12 := .split 3 0xb085a0858750 0 7 (95595692563072) box11987_11_gram23 box11987_11_gram30
private theorem box11987_11_gram22_checked : box11987_11_gram22.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box11987_11_gram22_run box11987_11_gram22_left_eq box11987_11_gram22_right_eq box11987_11_gram23_checked box11987_11_gram30_checked

def box11987_11_gram14 : Tree 12 := .split 3 0x421021303270 0 5 (91592069920696) box11987_11_gram15 box11987_11_gram22
private theorem box11987_11_gram14_checked : box11987_11_gram14.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box11987_11_gram14_run box11987_11_gram14_left_eq box11987_11_gram14_right_eq box11987_11_gram15_checked box11987_11_gram22_checked

def box11987_11_gram10 : Tree 12 := .split 2 0xa085b075 0 7 (73605158016302) box11987_11_gram11 box11987_11_gram14
private theorem box11987_11_gram10_checked : box11987_11_gram10.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box11987_11_gram10_run box11987_11_gram10_left_eq box11987_11_gram10_right_eq box11987_11_gram11_checked box11987_11_gram14_checked

def box11987_11_gram2 : Tree 12 := .split 1 0x4071 0 5 (69560036748830) box11987_11_gram3 box11987_11_gram10
theorem box11987_11_gram2_checked : box11987_11_gram2.checkToFrom row11987Orientation.signs (fun _ => false) box11987_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box11987_11_gram2_run box11987_11_gram2_left_eq box11987_11_gram2_right_eq box11987_11_gram3_checked box11987_11_gram10_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
