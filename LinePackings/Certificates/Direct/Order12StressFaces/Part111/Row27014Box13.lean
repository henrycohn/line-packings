module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part111.Row27014Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27014 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27014_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27014Pattern row27014Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27014_13_start : Option (Grid 12) := box27014_13_startRows.map Grid.ofRows
private theorem box27014_13_start_eq : (some (angleStart row27014Pattern row27014Cuts (208590549928640, 208959985835573))) = box27014_13_start := by decide +kernel

private def box27014_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_start.bind (run row27014Orientation.signs 5 0x215092b7b28761526052))).map Grid.toRows)
private def box27014_13_gram0_run0 : Option (Grid 12) := box27014_13_gram0_run0Rows.map Grid.ofRows
private theorem box27014_13_gram0_run0_eq : (box27014_13_start.bind (run row27014Orientation.signs 5 0x215092b7b28761526052)) = box27014_13_gram0_run0 := by decide +kernel

private theorem box27014_13_gram0_run : box27014_13_start.bind (run row27014Orientation.signs 5 0x215092b7b28761526052) = box27014_13_gram0_run0 :=
  box27014_13_gram0_run0_eq

private def box27014_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram0_run0 0 0 4 6 (-118321138968951) false).map Grid.toRows)
private def box27014_13_gram0_left : Option (Grid 12) := box27014_13_gram0_leftRows.map Grid.ofRows
private theorem box27014_13_gram0_left_eq : splitChild? row27014Orientation.signs box27014_13_gram0_run0 0 0 4 6 (-118321138968951) false = box27014_13_gram0_left := by decide +kernel

private def box27014_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram0_run0 0 0 4 6 (-118321138968951) true).map Grid.toRows)
private def box27014_13_gram0_right : Option (Grid 12) := box27014_13_gram0_rightRows.map Grid.ofRows
private theorem box27014_13_gram0_right_eq : splitChild? row27014Orientation.signs box27014_13_gram0_run0 0 0 4 6 (-118321138968951) true = box27014_13_gram0_right := by decide +kernel

private theorem box27014_13_gram1_run : box27014_13_gram0_left.bind (run row27014Orientation.signs 0 0x0) = box27014_13_gram0_left :=
  run_from_zero row27014Orientation.signs 0 box27014_13_gram0_left

private def box27014_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram0_left 0 0 0 6 (119297969891180) false).map Grid.toRows)
private def box27014_13_gram1_left : Option (Grid 12) := box27014_13_gram1_leftRows.map Grid.ofRows
private theorem box27014_13_gram1_left_eq : splitChild? row27014Orientation.signs box27014_13_gram0_left 0 0 0 6 (119297969891180) false = box27014_13_gram1_left := by decide +kernel

private def box27014_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram0_left 0 0 0 6 (119297969891180) true).map Grid.toRows)
private def box27014_13_gram1_right : Option (Grid 12) := box27014_13_gram1_rightRows.map Grid.ofRows
private theorem box27014_13_gram1_right_eq : splitChild? row27014Orientation.signs box27014_13_gram0_left 0 0 0 6 (119297969891180) true = box27014_13_gram1_right := by decide +kernel

private theorem box27014_13_gram2_run : box27014_13_gram1_left.bind (run row27014Orientation.signs 0 0x0) = box27014_13_gram1_left :=
  run_from_zero row27014Orientation.signs 0 box27014_13_gram1_left

private def box27014_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram1_left 0 0 4 6 (-163640562402262) false).map Grid.toRows)
private def box27014_13_gram2_left : Option (Grid 12) := box27014_13_gram2_leftRows.map Grid.ofRows
private theorem box27014_13_gram2_left_eq : splitChild? row27014Orientation.signs box27014_13_gram1_left 0 0 4 6 (-163640562402262) false = box27014_13_gram2_left := by decide +kernel

private def box27014_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram1_left 0 0 4 6 (-163640562402262) true).map Grid.toRows)
private def box27014_13_gram2_right : Option (Grid 12) := box27014_13_gram2_rightRows.map Grid.ofRows
private theorem box27014_13_gram2_right_eq : splitChild? row27014Orientation.signs box27014_13_gram1_left 0 0 4 6 (-163640562402262) true = box27014_13_gram2_right := by decide +kernel

private def box27014_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram2_left.bind (run row27014Orientation.signs 1 0x6394))).map Grid.toRows)
private def box27014_13_gram3_run0 : Option (Grid 12) := box27014_13_gram3_run0Rows.map Grid.ofRows
private theorem box27014_13_gram3_run0_eq : (box27014_13_gram2_left.bind (run row27014Orientation.signs 1 0x6394)) = box27014_13_gram3_run0 := by decide +kernel

private theorem box27014_13_gram3_run : box27014_13_gram2_left.bind (run row27014Orientation.signs 1 0x6394) = box27014_13_gram3_run0 :=
  box27014_13_gram3_run0_eq

private def box27014_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram3_run0 0 0 0 6 (78980153378886) false).map Grid.toRows)
private def box27014_13_gram3_left : Option (Grid 12) := box27014_13_gram3_leftRows.map Grid.ofRows
private theorem box27014_13_gram3_left_eq : splitChild? row27014Orientation.signs box27014_13_gram3_run0 0 0 0 6 (78980153378886) false = box27014_13_gram3_left := by decide +kernel

private def box27014_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram3_run0 0 0 0 6 (78980153378886) true).map Grid.toRows)
private def box27014_13_gram3_right : Option (Grid 12) := box27014_13_gram3_rightRows.map Grid.ofRows
private theorem box27014_13_gram3_right_eq : splitChild? row27014Orientation.signs box27014_13_gram3_run0 0 0 0 6 (78980153378886) true = box27014_13_gram3_right := by decide +kernel

private def box27014_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram3_left.bind (run row27014Orientation.signs 2 0x63106140))).map Grid.toRows)
private def box27014_13_gram4_run0 : Option (Grid 12) := box27014_13_gram4_run0Rows.map Grid.ofRows
private theorem box27014_13_gram4_run0_eq : (box27014_13_gram3_left.bind (run row27014Orientation.signs 2 0x63106140)) = box27014_13_gram4_run0 := by decide +kernel

private theorem box27014_13_gram4_run : box27014_13_gram3_left.bind (run row27014Orientation.signs 2 0x63106140) = box27014_13_gram4_run0 :=
  box27014_13_gram4_run0_eq

private def box27014_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram4_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27014_13_gram4_left : Option (Grid 12) := box27014_13_gram4_leftRows.map Grid.ofRows
private theorem box27014_13_gram4_left_eq : splitChild? row27014Orientation.signs box27014_13_gram4_run0 0 0 4 6 (-186300274118918) false = box27014_13_gram4_left := by decide +kernel

private def box27014_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram4_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27014_13_gram4_right : Option (Grid 12) := box27014_13_gram4_rightRows.map Grid.ofRows
private theorem box27014_13_gram4_right_eq : splitChild? row27014Orientation.signs box27014_13_gram4_run0 0 0 4 6 (-186300274118918) true = box27014_13_gram4_right := by decide +kernel

private def box27014_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram4_left.bind (run row27014Orientation.signs 7 0x6094906490439062936463406394))).map Grid.toRows)
private def box27014_13_gram5_run0 : Option (Grid 12) := box27014_13_gram5_run0Rows.map Grid.ofRows
private theorem box27014_13_gram5_run0_eq : (box27014_13_gram4_left.bind (run row27014Orientation.signs 7 0x6094906490439062936463406394)) = box27014_13_gram5_run0 := by decide +kernel

private theorem box27014_13_gram5_run : box27014_13_gram4_left.bind (run row27014Orientation.signs 7 0x6094906490439062936463406394) = box27014_13_gram5_run0 :=
  box27014_13_gram5_run0_eq

def box27014_13_gram5 : Tree 12 := .close 7 0x6094906490439062936463406394
private theorem box27014_13_gram5_checked : box27014_13_gram5.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram4_left = true :=
  Tree.checkToFrom_close_eq box27014_13_gram5_run (by decide +kernel)

private def box27014_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram4_right.bind (run row27014Orientation.signs 6 0x609490649043906293646340))).map Grid.toRows)
private def box27014_13_gram6_run0 : Option (Grid 12) := box27014_13_gram6_run0Rows.map Grid.ofRows
private theorem box27014_13_gram6_run0_eq : (box27014_13_gram4_right.bind (run row27014Orientation.signs 6 0x609490649043906293646340)) = box27014_13_gram6_run0 := by decide +kernel

private theorem box27014_13_gram6_run : box27014_13_gram4_right.bind (run row27014Orientation.signs 6 0x609490649043906293646340) = box27014_13_gram6_run0 :=
  box27014_13_gram6_run0_eq

def box27014_13_gram6 : Tree 12 := .close 6 0x609490649043906293646340
private theorem box27014_13_gram6_checked : box27014_13_gram6.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box27014_13_gram6_run (by decide +kernel)

def box27014_13_gram4 : Tree 12 := .split 2 0x63106140 4 6 (-186300274118918) box27014_13_gram5 box27014_13_gram6
private theorem box27014_13_gram4_checked : box27014_13_gram4.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram3_left = true :=
  Tree.checkToFrom_split_eq box27014_13_gram4_run box27014_13_gram4_left_eq box27014_13_gram4_right_eq box27014_13_gram5_checked box27014_13_gram6_checked

private def box27014_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram3_right.bind (run row27014Orientation.signs 3 0x328080616140))).map Grid.toRows)
private def box27014_13_gram7_run0 : Option (Grid 12) := box27014_13_gram7_run0Rows.map Grid.ofRows
private theorem box27014_13_gram7_run0_eq : (box27014_13_gram3_right.bind (run row27014Orientation.signs 3 0x328080616140)) = box27014_13_gram7_run0 := by decide +kernel

private theorem box27014_13_gram7_run : box27014_13_gram3_right.bind (run row27014Orientation.signs 3 0x328080616140) = box27014_13_gram7_run0 :=
  box27014_13_gram7_run0_eq

private def box27014_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram7_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27014_13_gram7_left : Option (Grid 12) := box27014_13_gram7_leftRows.map Grid.ofRows
private theorem box27014_13_gram7_left_eq : splitChild? row27014Orientation.signs box27014_13_gram7_run0 0 0 4 6 (-186300274118918) false = box27014_13_gram7_left := by decide +kernel

private def box27014_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram7_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27014_13_gram7_right : Option (Grid 12) := box27014_13_gram7_rightRows.map Grid.ofRows
private theorem box27014_13_gram7_right_eq : splitChild? row27014Orientation.signs box27014_13_gram7_run0 0 0 4 6 (-186300274118918) true = box27014_13_gram7_right := by decide +kernel

private def box27014_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram7_left.bind (run row27014Orientation.signs 32 0x20969086609490629281904191809840804390629281849021606094986480439031849091309062903192539143904332809864936480438496639463406140))).map Grid.toRows)
private def box27014_13_gram8_run0 : Option (Grid 12) := box27014_13_gram8_run0Rows.map Grid.ofRows
private theorem box27014_13_gram8_run0_eq : (box27014_13_gram7_left.bind (run row27014Orientation.signs 32 0x20969086609490629281904191809840804390629281849021606094986480439031849091309062903192539143904332809864936480438496639463406140)) = box27014_13_gram8_run0 := by decide +kernel

private theorem box27014_13_gram8_run : box27014_13_gram7_left.bind (run row27014Orientation.signs 32 0x20969086609490629281904191809840804390629281849021606094986480439031849091309062903192539143904332809864936480438496639463406140) = box27014_13_gram8_run0 :=
  box27014_13_gram8_run0_eq

def box27014_13_gram8 : Tree 12 := .close 32 0x20969086609490629281904191809840804390629281849021606094986480439031849091309062903192539143904332809864936480438496639463406140
private theorem box27014_13_gram8_checked : box27014_13_gram8.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram7_left = true :=
  Tree.checkToFrom_close_eq box27014_13_gram8_run (by decide +kernel)

private def box27014_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram7_right.bind (run row27014Orientation.signs 18 0x906490629281903121404296986492539143904342312160614084964296936461436340))).map Grid.toRows)
private def box27014_13_gram9_run0 : Option (Grid 12) := box27014_13_gram9_run0Rows.map Grid.ofRows
private theorem box27014_13_gram9_run0_eq : (box27014_13_gram7_right.bind (run row27014Orientation.signs 18 0x906490629281903121404296986492539143904342312160614084964296936461436340)) = box27014_13_gram9_run0 := by decide +kernel

private theorem box27014_13_gram9_run : box27014_13_gram7_right.bind (run row27014Orientation.signs 18 0x906490629281903121404296986492539143904342312160614084964296936461436340) = box27014_13_gram9_run0 :=
  box27014_13_gram9_run0_eq

def box27014_13_gram9 : Tree 12 := .close 18 0x906490629281903121404296986492539143904342312160614084964296936461436340
private theorem box27014_13_gram9_checked : box27014_13_gram9.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram7_right = true :=
  Tree.checkToFrom_close_eq box27014_13_gram9_run (by decide +kernel)

def box27014_13_gram7 : Tree 12 := .split 3 0x328080616140 4 6 (-186300274118918) box27014_13_gram8 box27014_13_gram9
private theorem box27014_13_gram7_checked : box27014_13_gram7.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box27014_13_gram7_run box27014_13_gram7_left_eq box27014_13_gram7_right_eq box27014_13_gram8_checked box27014_13_gram9_checked

def box27014_13_gram3 : Tree 12 := .split 1 0x6394 0 6 (78980153378886) box27014_13_gram4 box27014_13_gram7
private theorem box27014_13_gram3_checked : box27014_13_gram3.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram2_left = true :=
  Tree.checkToFrom_split_eq box27014_13_gram3_run box27014_13_gram3_left_eq box27014_13_gram3_right_eq box27014_13_gram4_checked box27014_13_gram7_checked

private theorem box27014_13_gram10_run : box27014_13_gram2_right.bind (run row27014Orientation.signs 0 0x0) = box27014_13_gram2_right :=
  run_from_zero row27014Orientation.signs 0 box27014_13_gram2_right

private def box27014_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram2_right 0 0 0 6 (78980153378886) false).map Grid.toRows)
private def box27014_13_gram10_left : Option (Grid 12) := box27014_13_gram10_leftRows.map Grid.ofRows
private theorem box27014_13_gram10_left_eq : splitChild? row27014Orientation.signs box27014_13_gram2_right 0 0 0 6 (78980153378886) false = box27014_13_gram10_left := by decide +kernel

private def box27014_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram2_right 0 0 0 6 (78980153378886) true).map Grid.toRows)
private def box27014_13_gram10_right : Option (Grid 12) := box27014_13_gram10_rightRows.map Grid.ofRows
private theorem box27014_13_gram10_right_eq : splitChild? row27014Orientation.signs box27014_13_gram2_right 0 0 0 6 (78980153378886) true = box27014_13_gram10_right := by decide +kernel

private def box27014_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram10_left.bind (run row27014Orientation.signs 14 0x4231546032502150652092b7b2873265506287614260634061406520))).map Grid.toRows)
private def box27014_13_gram11_run0 : Option (Grid 12) := box27014_13_gram11_run0Rows.map Grid.ofRows
private theorem box27014_13_gram11_run0_eq : (box27014_13_gram10_left.bind (run row27014Orientation.signs 14 0x4231546032502150652092b7b2873265506287614260634061406520)) = box27014_13_gram11_run0 := by decide +kernel

private theorem box27014_13_gram11_run : box27014_13_gram10_left.bind (run row27014Orientation.signs 14 0x4231546032502150652092b7b2873265506287614260634061406520) = box27014_13_gram11_run0 :=
  box27014_13_gram11_run0_eq

private def box27014_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram11_run0 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box27014_13_gram11_left : Option (Grid 12) := box27014_13_gram11_leftRows.map Grid.ofRows
private theorem box27014_13_gram11_left_eq : splitChild? row27014Orientation.signs box27014_13_gram11_run0 0 0 4 6 (-140980850685607) false = box27014_13_gram11_left := by decide +kernel

private def box27014_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram11_run0 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box27014_13_gram11_right : Option (Grid 12) := box27014_13_gram11_rightRows.map Grid.ofRows
private theorem box27014_13_gram11_right_eq : splitChild? row27014Orientation.signs box27014_13_gram11_run0 0 0 4 6 (-140980850685607) true = box27014_13_gram11_right := by decide +kernel

private def box27014_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram11_left.bind (run row27014Orientation.signs 12 0x609490649053904390625042504142313240542042969364))).map Grid.toRows)
private def box27014_13_gram12_run0 : Option (Grid 12) := box27014_13_gram12_run0Rows.map Grid.ofRows
private theorem box27014_13_gram12_run0_eq : (box27014_13_gram11_left.bind (run row27014Orientation.signs 12 0x609490649053904390625042504142313240542042969364)) = box27014_13_gram12_run0 := by decide +kernel

private theorem box27014_13_gram12_run : box27014_13_gram11_left.bind (run row27014Orientation.signs 12 0x609490649053904390625042504142313240542042969364) = box27014_13_gram12_run0 :=
  box27014_13_gram12_run0_eq

def box27014_13_gram12 : Tree 12 := .close 12 0x609490649053904390625042504142313240542042969364
private theorem box27014_13_gram12_checked : box27014_13_gram12.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box27014_13_gram12_run (by decide +kernel)

private def box27014_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram11_right.bind (run row27014Orientation.signs 18 0x906490539043906260525042504142313240542042969364504142315460216063406140))).map Grid.toRows)
private def box27014_13_gram13_run0 : Option (Grid 12) := box27014_13_gram13_run0Rows.map Grid.ofRows
private theorem box27014_13_gram13_run0_eq : (box27014_13_gram11_right.bind (run row27014Orientation.signs 18 0x906490539043906260525042504142313240542042969364504142315460216063406140)) = box27014_13_gram13_run0 := by decide +kernel

private theorem box27014_13_gram13_run : box27014_13_gram11_right.bind (run row27014Orientation.signs 18 0x906490539043906260525042504142313240542042969364504142315460216063406140) = box27014_13_gram13_run0 :=
  box27014_13_gram13_run0_eq

def box27014_13_gram13 : Tree 12 := .close 18 0x906490539043906260525042504142313240542042969364504142315460216063406140
private theorem box27014_13_gram13_checked : box27014_13_gram13.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram11_right = true :=
  Tree.checkToFrom_close_eq box27014_13_gram13_run (by decide +kernel)

def box27014_13_gram11 : Tree 12 := .split 14 0x4231546032502150652092b7b2873265506287614260634061406520 4 6 (-140980850685607) box27014_13_gram12 box27014_13_gram13
private theorem box27014_13_gram11_checked : box27014_13_gram11.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram10_left = true :=
  Tree.checkToFrom_split_eq box27014_13_gram11_run box27014_13_gram11_left_eq box27014_13_gram11_right_eq box27014_13_gram12_checked box27014_13_gram13_checked

private def box27014_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram10_right.bind (run row27014Orientation.signs 10 0x906292b7b2879143904387616140936461436340))).map Grid.toRows)
private def box27014_13_gram14_run0 : Option (Grid 12) := box27014_13_gram14_run0Rows.map Grid.ofRows
private theorem box27014_13_gram14_run0_eq : (box27014_13_gram10_right.bind (run row27014Orientation.signs 10 0x906292b7b2879143904387616140936461436340)) = box27014_13_gram14_run0 := by decide +kernel

private theorem box27014_13_gram14_run : box27014_13_gram10_right.bind (run row27014Orientation.signs 10 0x906292b7b2879143904387616140936461436340) = box27014_13_gram14_run0 :=
  box27014_13_gram14_run0_eq

private def box27014_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram14_run0 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box27014_13_gram14_left : Option (Grid 12) := box27014_13_gram14_leftRows.map Grid.ofRows
private theorem box27014_13_gram14_left_eq : splitChild? row27014Orientation.signs box27014_13_gram14_run0 0 0 4 6 (-140980850685607) false = box27014_13_gram14_left := by decide +kernel

private def box27014_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram14_run0 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box27014_13_gram14_right : Option (Grid 12) := box27014_13_gram14_rightRows.map Grid.ofRows
private theorem box27014_13_gram14_right_eq : splitChild? row27014Orientation.signs box27014_13_gram14_run0 0 0 4 6 (-140980850685607) true = box27014_13_gram14_right := by decide +kernel

private def box27014_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram14_left.bind (run row27014Orientation.signs 4 0x9430931093649064))).map Grid.toRows)
private def box27014_13_gram15_run0 : Option (Grid 12) := box27014_13_gram15_run0Rows.map Grid.ofRows
private theorem box27014_13_gram15_run0_eq : (box27014_13_gram14_left.bind (run row27014Orientation.signs 4 0x9430931093649064)) = box27014_13_gram15_run0 := by decide +kernel

private theorem box27014_13_gram15_run : box27014_13_gram14_left.bind (run row27014Orientation.signs 4 0x9430931093649064) = box27014_13_gram15_run0 :=
  box27014_13_gram15_run0_eq

def box27014_13_gram15 : Tree 12 := .close 4 0x9430931093649064
private theorem box27014_13_gram15_checked : box27014_13_gram15.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box27014_13_gram15_run (by decide +kernel)

private def box27014_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram14_right.bind (run row27014Orientation.signs 4 0x9430931093649064))).map Grid.toRows)
private def box27014_13_gram16_run0 : Option (Grid 12) := box27014_13_gram16_run0Rows.map Grid.ofRows
private theorem box27014_13_gram16_run0_eq : (box27014_13_gram14_right.bind (run row27014Orientation.signs 4 0x9430931093649064)) = box27014_13_gram16_run0 := by decide +kernel

private theorem box27014_13_gram16_run : box27014_13_gram14_right.bind (run row27014Orientation.signs 4 0x9430931093649064) = box27014_13_gram16_run0 :=
  box27014_13_gram16_run0_eq

def box27014_13_gram16 : Tree 12 := .close 4 0x9430931093649064
private theorem box27014_13_gram16_checked : box27014_13_gram16.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box27014_13_gram16_run (by decide +kernel)

def box27014_13_gram14 : Tree 12 := .split 10 0x906292b7b2879143904387616140936461436340 4 6 (-140980850685607) box27014_13_gram15 box27014_13_gram16
private theorem box27014_13_gram14_checked : box27014_13_gram14.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram10_right = true :=
  Tree.checkToFrom_split_eq box27014_13_gram14_run box27014_13_gram14_left_eq box27014_13_gram14_right_eq box27014_13_gram15_checked box27014_13_gram16_checked

def box27014_13_gram10 : Tree 12 := .split 0 0x0 0 6 (78980153378886) box27014_13_gram11 box27014_13_gram14
private theorem box27014_13_gram10_checked : box27014_13_gram10.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27014_13_gram10_run box27014_13_gram10_left_eq box27014_13_gram10_right_eq box27014_13_gram11_checked box27014_13_gram14_checked

def box27014_13_gram2 : Tree 12 := .split 0 0x0 4 6 (-163640562402262) box27014_13_gram3 box27014_13_gram10
private theorem box27014_13_gram2_checked : box27014_13_gram2.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27014_13_gram2_run box27014_13_gram2_left_eq box27014_13_gram2_right_eq box27014_13_gram3_checked box27014_13_gram10_checked

private def box27014_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram1_right.bind (run row27014Orientation.signs 2 0x32808062))).map Grid.toRows)
private def box27014_13_gram17_run0 : Option (Grid 12) := box27014_13_gram17_run0Rows.map Grid.ofRows
private theorem box27014_13_gram17_run0_eq : (box27014_13_gram1_right.bind (run row27014Orientation.signs 2 0x32808062)) = box27014_13_gram17_run0 := by decide +kernel

private theorem box27014_13_gram17_run : box27014_13_gram1_right.bind (run row27014Orientation.signs 2 0x32808062) = box27014_13_gram17_run0 :=
  box27014_13_gram17_run0_eq

private def box27014_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram17_run0 0 0 4 6 (-163640562402262) false).map Grid.toRows)
private def box27014_13_gram17_left : Option (Grid 12) := box27014_13_gram17_leftRows.map Grid.ofRows
private theorem box27014_13_gram17_left_eq : splitChild? row27014Orientation.signs box27014_13_gram17_run0 0 0 4 6 (-163640562402262) false = box27014_13_gram17_left := by decide +kernel

private def box27014_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram17_run0 0 0 4 6 (-163640562402262) true).map Grid.toRows)
private def box27014_13_gram17_right : Option (Grid 12) := box27014_13_gram17_rightRows.map Grid.ofRows
private theorem box27014_13_gram17_right_eq : splitChild? row27014Orientation.signs box27014_13_gram17_run0 0 0 4 6 (-163640562402262) true = box27014_13_gram17_right := by decide +kernel

private def box27014_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram17_left.bind (run row27014Orientation.signs 6 0x428042312180429680438460))).map Grid.toRows)
private def box27014_13_gram18_run0 : Option (Grid 12) := box27014_13_gram18_run0Rows.map Grid.ofRows
private theorem box27014_13_gram18_run0_eq : (box27014_13_gram17_left.bind (run row27014Orientation.signs 6 0x428042312180429680438460)) = box27014_13_gram18_run0 := by decide +kernel

private theorem box27014_13_gram18_run : box27014_13_gram17_left.bind (run row27014Orientation.signs 6 0x428042312180429680438460) = box27014_13_gram18_run0 :=
  box27014_13_gram18_run0_eq

private def box27014_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram18_run0 0 0 0 6 (159615786403474) false).map Grid.toRows)
private def box27014_13_gram18_left : Option (Grid 12) := box27014_13_gram18_leftRows.map Grid.ofRows
private theorem box27014_13_gram18_left_eq : splitChild? row27014Orientation.signs box27014_13_gram18_run0 0 0 0 6 (159615786403474) false = box27014_13_gram18_left := by decide +kernel

private def box27014_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram18_run0 0 0 0 6 (159615786403474) true).map Grid.toRows)
private def box27014_13_gram18_right : Option (Grid 12) := box27014_13_gram18_rightRows.map Grid.ofRows
private theorem box27014_13_gram18_right_eq : splitChild? row27014Orientation.signs box27014_13_gram18_run0 0 0 0 6 (159615786403474) true = box27014_13_gram18_right := by decide +kernel

private def box27014_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram18_left.bind (run row27014Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27014_13_gram19_run0 : Option (Grid 12) := box27014_13_gram19_run0Rows.map Grid.ofRows
private theorem box27014_13_gram19_run0_eq : (box27014_13_gram18_left.bind (run row27014Orientation.signs 1 0x9062)) = box27014_13_gram19_run0 := by decide +kernel

private theorem box27014_13_gram19_run : box27014_13_gram18_left.bind (run row27014Orientation.signs 1 0x9062) = box27014_13_gram19_run0 :=
  box27014_13_gram19_run0_eq

private def box27014_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram19_run0 0 0 4 6 (-186300274118918) false).map Grid.toRows)
private def box27014_13_gram19_left : Option (Grid 12) := box27014_13_gram19_leftRows.map Grid.ofRows
private theorem box27014_13_gram19_left_eq : splitChild? row27014Orientation.signs box27014_13_gram19_run0 0 0 4 6 (-186300274118918) false = box27014_13_gram19_left := by decide +kernel

private def box27014_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram19_run0 0 0 4 6 (-186300274118918) true).map Grid.toRows)
private def box27014_13_gram19_right : Option (Grid 12) := box27014_13_gram19_rightRows.map Grid.ofRows
private theorem box27014_13_gram19_right_eq : splitChild? row27014Orientation.signs box27014_13_gram19_run0 0 0 4 6 (-186300274118918) true = box27014_13_gram19_right := by decide +kernel

private def box27014_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram19_left.bind (run row27014Orientation.signs 8 0x82404296928042809086986480438460))).map Grid.toRows)
private def box27014_13_gram20_run0 : Option (Grid 12) := box27014_13_gram20_run0Rows.map Grid.ofRows
private theorem box27014_13_gram20_run0_eq : (box27014_13_gram19_left.bind (run row27014Orientation.signs 8 0x82404296928042809086986480438460)) = box27014_13_gram20_run0 := by decide +kernel

private theorem box27014_13_gram20_run : box27014_13_gram19_left.bind (run row27014Orientation.signs 8 0x82404296928042809086986480438460) = box27014_13_gram20_run0 :=
  box27014_13_gram20_run0_eq

def box27014_13_gram20 : Tree 12 := .close 8 0x82404296928042809086986480438460
private theorem box27014_13_gram20_checked : box27014_13_gram20.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box27014_13_gram20_run (by decide +kernel)

private def box27014_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram19_right.bind (run row27014Orientation.signs 15 0x843084204296925380438042428032808240842042968096986493646340))).map Grid.toRows)
private def box27014_13_gram21_run0 : Option (Grid 12) := box27014_13_gram21_run0Rows.map Grid.ofRows
private theorem box27014_13_gram21_run0_eq : (box27014_13_gram19_right.bind (run row27014Orientation.signs 15 0x843084204296925380438042428032808240842042968096986493646340)) = box27014_13_gram21_run0 := by decide +kernel

private theorem box27014_13_gram21_run : box27014_13_gram19_right.bind (run row27014Orientation.signs 15 0x843084204296925380438042428032808240842042968096986493646340) = box27014_13_gram21_run0 :=
  box27014_13_gram21_run0_eq

def box27014_13_gram21 : Tree 12 := .close 15 0x843084204296925380438042428032808240842042968096986493646340
private theorem box27014_13_gram21_checked : box27014_13_gram21.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box27014_13_gram21_run (by decide +kernel)

def box27014_13_gram19 : Tree 12 := .split 1 0x9062 4 6 (-186300274118918) box27014_13_gram20 box27014_13_gram21
private theorem box27014_13_gram19_checked : box27014_13_gram19.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box27014_13_gram19_run box27014_13_gram19_left_eq box27014_13_gram19_right_eq box27014_13_gram20_checked box27014_13_gram21_checked

private def box27014_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram18_right.bind (run row27014Orientation.signs 1 0x8460))).map Grid.toRows)
private def box27014_13_gram22_run0 : Option (Grid 12) := box27014_13_gram22_run0Rows.map Grid.ofRows
private theorem box27014_13_gram22_run0_eq : (box27014_13_gram18_right.bind (run row27014Orientation.signs 1 0x8460)) = box27014_13_gram22_run0 := by decide +kernel

private theorem box27014_13_gram22_run : box27014_13_gram18_right.bind (run row27014Orientation.signs 1 0x8460) = box27014_13_gram22_run0 :=
  box27014_13_gram22_run0_eq

def box27014_13_gram22 : Tree 12 := .close 1 0x8460
private theorem box27014_13_gram22_checked : box27014_13_gram22.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box27014_13_gram22_run (by decide +kernel)

def box27014_13_gram18 : Tree 12 := .split 6 0x428042312180429680438460 0 6 (159615786403474) box27014_13_gram19 box27014_13_gram22
private theorem box27014_13_gram18_checked : box27014_13_gram18.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box27014_13_gram18_run box27014_13_gram18_left_eq box27014_13_gram18_right_eq box27014_13_gram19_checked box27014_13_gram22_checked

private def box27014_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram17_right.bind (run row27014Orientation.signs 1 0x4296))).map Grid.toRows)
private def box27014_13_gram23_run0 : Option (Grid 12) := box27014_13_gram23_run0Rows.map Grid.ofRows
private theorem box27014_13_gram23_run0_eq : (box27014_13_gram17_right.bind (run row27014Orientation.signs 1 0x4296)) = box27014_13_gram23_run0 := by decide +kernel

private theorem box27014_13_gram23_run : box27014_13_gram17_right.bind (run row27014Orientation.signs 1 0x4296) = box27014_13_gram23_run0 :=
  box27014_13_gram23_run0_eq

private def box27014_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram23_run0 0 0 0 6 (159615786403474) false).map Grid.toRows)
private def box27014_13_gram23_left : Option (Grid 12) := box27014_13_gram23_leftRows.map Grid.ofRows
private theorem box27014_13_gram23_left_eq : splitChild? row27014Orientation.signs box27014_13_gram23_run0 0 0 0 6 (159615786403474) false = box27014_13_gram23_left := by decide +kernel

private def box27014_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram23_run0 0 0 0 6 (159615786403474) true).map Grid.toRows)
private def box27014_13_gram23_right : Option (Grid 12) := box27014_13_gram23_rightRows.map Grid.ofRows
private theorem box27014_13_gram23_right_eq : splitChild? row27014Orientation.signs box27014_13_gram23_run0 0 0 0 6 (159615786403474) true = box27014_13_gram23_right := by decide +kernel

private def box27014_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram23_left.bind (run row27014Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27014_13_gram24_run0 : Option (Grid 12) := box27014_13_gram24_run0Rows.map Grid.ofRows
private theorem box27014_13_gram24_run0_eq : (box27014_13_gram23_left.bind (run row27014Orientation.signs 1 0x9062)) = box27014_13_gram24_run0 := by decide +kernel

private theorem box27014_13_gram24_run : box27014_13_gram23_left.bind (run row27014Orientation.signs 1 0x9062) = box27014_13_gram24_run0 :=
  box27014_13_gram24_run0_eq

private def box27014_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram24_run0 0 0 4 6 (-140980850685607) false).map Grid.toRows)
private def box27014_13_gram24_left : Option (Grid 12) := box27014_13_gram24_leftRows.map Grid.ofRows
private theorem box27014_13_gram24_left_eq : splitChild? row27014Orientation.signs box27014_13_gram24_run0 0 0 4 6 (-140980850685607) false = box27014_13_gram24_left := by decide +kernel

private def box27014_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram24_run0 0 0 4 6 (-140980850685607) true).map Grid.toRows)
private def box27014_13_gram24_right : Option (Grid 12) := box27014_13_gram24_rightRows.map Grid.ofRows
private theorem box27014_13_gram24_right_eq : splitChild? row27014Orientation.signs box27014_13_gram24_run0 0 0 4 6 (-140980850685607) true = box27014_13_gram24_right := by decide +kernel

private def box27014_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram24_left.bind (run row27014Orientation.signs 19 0x4032324142313240214042969253423132802160429680969086986493648463614363406140))).map Grid.toRows)
private def box27014_13_gram25_run0 : Option (Grid 12) := box27014_13_gram25_run0Rows.map Grid.ofRows
private theorem box27014_13_gram25_run0_eq : (box27014_13_gram24_left.bind (run row27014Orientation.signs 19 0x4032324142313240214042969253423132802160429680969086986493648463614363406140)) = box27014_13_gram25_run0 := by decide +kernel

private theorem box27014_13_gram25_run : box27014_13_gram24_left.bind (run row27014Orientation.signs 19 0x4032324142313240214042969253423132802160429680969086986493648463614363406140) = box27014_13_gram25_run0 :=
  box27014_13_gram25_run0_eq

def box27014_13_gram25 : Tree 12 := .close 19 0x4032324142313240214042969253423132802160429680969086986493648463614363406140
private theorem box27014_13_gram25_checked : box27014_13_gram25.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box27014_13_gram25_run (by decide +kernel)

private def box27014_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram24_right.bind (run row27014Orientation.signs 12 0x406260424231324042969253426121606140936461436340))).map Grid.toRows)
private def box27014_13_gram26_run0 : Option (Grid 12) := box27014_13_gram26_run0Rows.map Grid.ofRows
private theorem box27014_13_gram26_run0_eq : (box27014_13_gram24_right.bind (run row27014Orientation.signs 12 0x406260424231324042969253426121606140936461436340)) = box27014_13_gram26_run0 := by decide +kernel

private theorem box27014_13_gram26_run : box27014_13_gram24_right.bind (run row27014Orientation.signs 12 0x406260424231324042969253426121606140936461436340) = box27014_13_gram26_run0 :=
  box27014_13_gram26_run0_eq

def box27014_13_gram26 : Tree 12 := .close 12 0x406260424231324042969253426121606140936461436340
private theorem box27014_13_gram26_checked : box27014_13_gram26.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box27014_13_gram26_run (by decide +kernel)

def box27014_13_gram24 : Tree 12 := .split 1 0x9062 4 6 (-140980850685607) box27014_13_gram25 box27014_13_gram26
private theorem box27014_13_gram24_checked : box27014_13_gram24.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram23_left = true :=
  Tree.checkToFrom_split_eq box27014_13_gram24_run box27014_13_gram24_left_eq box27014_13_gram24_right_eq box27014_13_gram25_checked box27014_13_gram26_checked

private def box27014_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram23_right.bind (run row27014Orientation.signs 7 0x8042423132802180814380438460))).map Grid.toRows)
private def box27014_13_gram27_run0 : Option (Grid 12) := box27014_13_gram27_run0Rows.map Grid.ofRows
private theorem box27014_13_gram27_run0_eq : (box27014_13_gram23_right.bind (run row27014Orientation.signs 7 0x8042423132802180814380438460)) = box27014_13_gram27_run0 := by decide +kernel

private theorem box27014_13_gram27_run : box27014_13_gram23_right.bind (run row27014Orientation.signs 7 0x8042423132802180814380438460) = box27014_13_gram27_run0 :=
  box27014_13_gram27_run0_eq

def box27014_13_gram27 : Tree 12 := .close 7 0x8042423132802180814380438460
private theorem box27014_13_gram27_checked : box27014_13_gram27.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box27014_13_gram27_run (by decide +kernel)

def box27014_13_gram23 : Tree 12 := .split 1 0x4296 0 6 (159615786403474) box27014_13_gram24 box27014_13_gram27
private theorem box27014_13_gram23_checked : box27014_13_gram23.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box27014_13_gram23_run box27014_13_gram23_left_eq box27014_13_gram23_right_eq box27014_13_gram24_checked box27014_13_gram27_checked

def box27014_13_gram17 : Tree 12 := .split 2 0x32808062 4 6 (-163640562402262) box27014_13_gram18 box27014_13_gram23
private theorem box27014_13_gram17_checked : box27014_13_gram17.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box27014_13_gram17_run box27014_13_gram17_left_eq box27014_13_gram17_right_eq box27014_13_gram18_checked box27014_13_gram23_checked

def box27014_13_gram1 : Tree 12 := .split 0 0x0 0 6 (119297969891180) box27014_13_gram2 box27014_13_gram17
private theorem box27014_13_gram1_checked : box27014_13_gram1.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27014_13_gram1_run box27014_13_gram1_left_eq box27014_13_gram1_right_eq box27014_13_gram2_checked box27014_13_gram17_checked

private theorem box27014_13_gram28_run : box27014_13_gram0_right.bind (run row27014Orientation.signs 0 0x0) = box27014_13_gram0_right :=
  run_from_zero row27014Orientation.signs 0 box27014_13_gram0_right

private def box27014_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram0_right 0 0 0 6 (113962555242305) false).map Grid.toRows)
private def box27014_13_gram28_left : Option (Grid 12) := box27014_13_gram28_leftRows.map Grid.ofRows
private theorem box27014_13_gram28_left_eq : splitChild? row27014Orientation.signs box27014_13_gram0_right 0 0 0 6 (113962555242305) false = box27014_13_gram28_left := by decide +kernel

private def box27014_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram0_right 0 0 0 6 (113962555242305) true).map Grid.toRows)
private def box27014_13_gram28_right : Option (Grid 12) := box27014_13_gram28_rightRows.map Grid.ofRows
private theorem box27014_13_gram28_right_eq : splitChild? row27014Orientation.signs box27014_13_gram0_right 0 0 0 6 (113962555242305) true = box27014_13_gram28_right := by decide +kernel

private theorem box27014_13_gram29_run : box27014_13_gram28_left.bind (run row27014Orientation.signs 0 0x0) = box27014_13_gram28_left :=
  run_from_zero row27014Orientation.signs 0 box27014_13_gram28_left

private def box27014_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram28_left 0 0 4 6 (-73001715535640) false).map Grid.toRows)
private def box27014_13_gram29_left : Option (Grid 12) := box27014_13_gram29_leftRows.map Grid.ofRows
private theorem box27014_13_gram29_left_eq : splitChild? row27014Orientation.signs box27014_13_gram28_left 0 0 4 6 (-73001715535640) false = box27014_13_gram29_left := by decide +kernel

private def box27014_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram28_left 0 0 4 6 (-73001715535640) true).map Grid.toRows)
private def box27014_13_gram29_right : Option (Grid 12) := box27014_13_gram29_rightRows.map Grid.ofRows
private theorem box27014_13_gram29_right_eq : splitChild? row27014Orientation.signs box27014_13_gram28_left 0 0 4 6 (-73001715535640) true = box27014_13_gram29_right := by decide +kernel

private def box27014_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram29_left.bind (run row27014Orientation.signs 3 0x429661436340))).map Grid.toRows)
private def box27014_13_gram30_run0 : Option (Grid 12) := box27014_13_gram30_run0Rows.map Grid.ofRows
private theorem box27014_13_gram30_run0_eq : (box27014_13_gram29_left.bind (run row27014Orientation.signs 3 0x429661436340)) = box27014_13_gram30_run0 := by decide +kernel

private theorem box27014_13_gram30_run : box27014_13_gram29_left.bind (run row27014Orientation.signs 3 0x429661436340) = box27014_13_gram30_run0 :=
  box27014_13_gram30_run0_eq

private def box27014_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram30_run0 0 0 0 6 (76312446054449) false).map Grid.toRows)
private def box27014_13_gram30_left : Option (Grid 12) := box27014_13_gram30_leftRows.map Grid.ofRows
private theorem box27014_13_gram30_left_eq : splitChild? row27014Orientation.signs box27014_13_gram30_run0 0 0 0 6 (76312446054449) false = box27014_13_gram30_left := by decide +kernel

private def box27014_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram30_run0 0 0 0 6 (76312446054449) true).map Grid.toRows)
private def box27014_13_gram30_right : Option (Grid 12) := box27014_13_gram30_rightRows.map Grid.ofRows
private theorem box27014_13_gram30_right_eq : splitChild? row27014Orientation.signs box27014_13_gram30_run0 0 0 0 6 (76312446054449) true = box27014_13_gram30_right := by decide +kernel

private def box27014_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram30_left.bind (run row27014Orientation.signs 15 0x542054105210504250414231546021306520321050614260216061406520))).map Grid.toRows)
private def box27014_13_gram31_run0 : Option (Grid 12) := box27014_13_gram31_run0Rows.map Grid.ofRows
private theorem box27014_13_gram31_run0_eq : (box27014_13_gram30_left.bind (run row27014Orientation.signs 15 0x542054105210504250414231546021306520321050614260216061406520)) = box27014_13_gram31_run0 := by decide +kernel

private theorem box27014_13_gram31_run : box27014_13_gram30_left.bind (run row27014Orientation.signs 15 0x542054105210504250414231546021306520321050614260216061406520) = box27014_13_gram31_run0 :=
  box27014_13_gram31_run0_eq

def box27014_13_gram31 : Tree 12 := .close 15 0x542054105210504250414231546021306520321050614260216061406520
private theorem box27014_13_gram31_checked : box27014_13_gram31.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box27014_13_gram31_run (by decide +kernel)

private def box27014_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram30_right.bind (run row27014Orientation.signs 1 0x9062))).map Grid.toRows)
private def box27014_13_gram32_run0 : Option (Grid 12) := box27014_13_gram32_run0Rows.map Grid.ofRows
private theorem box27014_13_gram32_run0_eq : (box27014_13_gram30_right.bind (run row27014Orientation.signs 1 0x9062)) = box27014_13_gram32_run0 := by decide +kernel

private theorem box27014_13_gram32_run : box27014_13_gram30_right.bind (run row27014Orientation.signs 1 0x9062) = box27014_13_gram32_run0 :=
  box27014_13_gram32_run0_eq

private def box27014_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram32_run0 0 0 4 6 (-95661427252296) false).map Grid.toRows)
private def box27014_13_gram32_left : Option (Grid 12) := box27014_13_gram32_leftRows.map Grid.ofRows
private theorem box27014_13_gram32_left_eq : splitChild? row27014Orientation.signs box27014_13_gram32_run0 0 0 4 6 (-95661427252296) false = box27014_13_gram32_left := by decide +kernel

private def box27014_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram32_run0 0 0 4 6 (-95661427252296) true).map Grid.toRows)
private def box27014_13_gram32_right : Option (Grid 12) := box27014_13_gram32_rightRows.map Grid.ofRows
private theorem box27014_13_gram32_right_eq : splitChild? row27014Orientation.signs box27014_13_gram32_run0 0 0 4 6 (-95661427252296) true = box27014_13_gram32_right := by decide +kernel

private def box27014_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram32_left.bind (run row27014Orientation.signs 6 0x903191309364916490646140))).map Grid.toRows)
private def box27014_13_gram33_run0 : Option (Grid 12) := box27014_13_gram33_run0Rows.map Grid.ofRows
private theorem box27014_13_gram33_run0_eq : (box27014_13_gram32_left.bind (run row27014Orientation.signs 6 0x903191309364916490646140)) = box27014_13_gram33_run0 := by decide +kernel

private theorem box27014_13_gram33_run : box27014_13_gram32_left.bind (run row27014Orientation.signs 6 0x903191309364916490646140) = box27014_13_gram33_run0 :=
  box27014_13_gram33_run0_eq

def box27014_13_gram33 : Tree 12 := .close 6 0x903191309364916490646140
private theorem box27014_13_gram33_checked : box27014_13_gram33.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box27014_13_gram33_run (by decide +kernel)

private def box27014_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram32_right.bind (run row27014Orientation.signs 11 0x60424231215042303210429692767681502121606140))).map Grid.toRows)
private def box27014_13_gram34_run0 : Option (Grid 12) := box27014_13_gram34_run0Rows.map Grid.ofRows
private theorem box27014_13_gram34_run0_eq : (box27014_13_gram32_right.bind (run row27014Orientation.signs 11 0x60424231215042303210429692767681502121606140)) = box27014_13_gram34_run0 := by decide +kernel

private theorem box27014_13_gram34_run : box27014_13_gram32_right.bind (run row27014Orientation.signs 11 0x60424231215042303210429692767681502121606140) = box27014_13_gram34_run0 :=
  box27014_13_gram34_run0_eq

def box27014_13_gram34 : Tree 12 := .close 11 0x60424231215042303210429692767681502121606140
private theorem box27014_13_gram34_checked : box27014_13_gram34.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box27014_13_gram34_run (by decide +kernel)

def box27014_13_gram32 : Tree 12 := .split 1 0x9062 4 6 (-95661427252296) box27014_13_gram33 box27014_13_gram34
private theorem box27014_13_gram32_checked : box27014_13_gram32.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box27014_13_gram32_run box27014_13_gram32_left_eq box27014_13_gram32_right_eq box27014_13_gram33_checked box27014_13_gram34_checked

def box27014_13_gram30 : Tree 12 := .split 3 0x429661436340 0 6 (76312446054449) box27014_13_gram31 box27014_13_gram32
private theorem box27014_13_gram30_checked : box27014_13_gram30.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box27014_13_gram30_run box27014_13_gram30_left_eq box27014_13_gram30_right_eq box27014_13_gram31_checked box27014_13_gram32_checked

private def box27014_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram29_right.bind (run row27014Orientation.signs 32 0x85a69143934150415460215065406520a8b99143605293415041546065406520914360529861934150415460216065406140652092659143605293415041546065406520914360529341504154606540652091436052934150415460654065209143605293415041546065406520605250415460654065209143605293415041546065406520914350626052546065406520506260525460654065209364614350626340))).map Grid.toRows)
private def box27014_13_gram35_run0 : Option (Grid 12) := box27014_13_gram35_run0Rows.map Grid.ofRows
private theorem box27014_13_gram35_run0_eq : (box27014_13_gram29_right.bind (run row27014Orientation.signs 32 0x85a69143934150415460215065406520a8b99143605293415041546065406520914360529861934150415460216065406140652092659143605293415041546065406520914360529341504154606540652091436052934150415460654065209143605293415041546065406520605250415460654065209143605293415041546065406520914350626052546065406520506260525460654065209364614350626340)) = box27014_13_gram35_run0 := by decide +kernel

private def box27014_13_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram35_run0.bind (run row27014Orientation.signs 32 0x85a69143934150415460215065406520a8b991436052934150415460654065209143605298619341504154602160654061406520926591436052934150415460654065209143605293415041546065406520914360529341504154606540652091436052))).map Grid.toRows)
private def box27014_13_gram35_run32 : Option (Grid 12) := box27014_13_gram35_run32Rows.map Grid.ofRows
private theorem box27014_13_gram35_run32_eq : (box27014_13_gram35_run0.bind (run row27014Orientation.signs 32 0x85a69143934150415460215065406520a8b991436052934150415460654065209143605298619341504154602160654061406520926591436052934150415460654065209143605293415041546065406520914360529341504154606540652091436052)) = box27014_13_gram35_run32 := by decide +kernel

private def box27014_13_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram35_run32.bind (run row27014Orientation.signs 18 0x85a69143934150415460215065406520a8b9914360529341504154606540652091436052))).map Grid.toRows)
private def box27014_13_gram35_run64 : Option (Grid 12) := box27014_13_gram35_run64Rows.map Grid.ofRows
private theorem box27014_13_gram35_run64_eq : (box27014_13_gram35_run32.bind (run row27014Orientation.signs 18 0x85a69143934150415460215065406520a8b9914360529341504154606540652091436052)) = box27014_13_gram35_run64 := by decide +kernel

private theorem box27014_13_gram35_run : box27014_13_gram29_right.bind (run row27014Orientation.signs 82 0x85a69143934150415460215065406520a8b99143605293415041546065406520914360529861934150415460216065406140652092659143605293415041546065406520914360529341504154606540652091436052934150415460654065209143605293415041546065406520605250415460654065209143605293415041546065406520914350626052546065406520506260525460654065209364614350626340) = box27014_13_gram35_run64 :=
  run_from_eq row27014Orientation.signs 32 50 0x85a69143934150415460215065406520a8b99143605293415041546065406520914360529861934150415460216065406140652092659143605293415041546065406520914360529341504154606540652091436052934150415460654065209143605293415041546065406520605250415460654065209143605293415041546065406520914350626052546065406520506260525460654065209364614350626340 box27014_13_gram35_run0_eq (run_from_eq row27014Orientation.signs 32 18 0x85a69143934150415460215065406520a8b991436052934150415460654065209143605298619341504154602160654061406520926591436052934150415460654065209143605293415041546065406520914360529341504154606540652091436052 box27014_13_gram35_run32_eq (box27014_13_gram35_run64_eq))

private def box27014_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram35_run64 0 0 0 6 (87623611375104) false).map Grid.toRows)
private def box27014_13_gram35_left : Option (Grid 12) := box27014_13_gram35_leftRows.map Grid.ofRows
private theorem box27014_13_gram35_left_eq : splitChild? row27014Orientation.signs box27014_13_gram35_run64 0 0 0 6 (87623611375104) false = box27014_13_gram35_left := by decide +kernel

private def box27014_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram35_run64 0 0 0 6 (87623611375104) true).map Grid.toRows)
private def box27014_13_gram35_right : Option (Grid 12) := box27014_13_gram35_rightRows.map Grid.ofRows
private theorem box27014_13_gram35_right_eq : splitChild? row27014Orientation.signs box27014_13_gram35_run64 0 0 0 6 (87623611375104) true = box27014_13_gram35_right := by decide +kernel

private def box27014_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram35_left.bind (run row27014Orientation.signs 30 0x8463845363528532549153415460845063503250954065409140652085a6905380539562856290625062605280325341904154605260654065203210))).map Grid.toRows)
private def box27014_13_gram36_run0 : Option (Grid 12) := box27014_13_gram36_run0Rows.map Grid.ofRows
private theorem box27014_13_gram36_run0_eq : (box27014_13_gram35_left.bind (run row27014Orientation.signs 30 0x8463845363528532549153415460845063503250954065409140652085a6905380539562856290625062605280325341904154605260654065203210)) = box27014_13_gram36_run0 := by decide +kernel

private theorem box27014_13_gram36_run : box27014_13_gram35_left.bind (run row27014Orientation.signs 30 0x8463845363528532549153415460845063503250954065409140652085a6905380539562856290625062605280325341904154605260654065203210) = box27014_13_gram36_run0 :=
  box27014_13_gram36_run0_eq

def box27014_13_gram36 : Tree 12 := .close 30 0x8463845363528532549153415460845063503250954065409140652085a6905380539562856290625062605280325341904154605260654065203210
private theorem box27014_13_gram36_checked : box27014_13_gram36.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram35_left = true :=
  Tree.checkToFrom_close_eq box27014_13_gram36_run (by decide +kernel)

private def box27014_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram35_right.bind (run row27014Orientation.signs 30 0x319493509540958690539562936290628532934153415041546065406520321052a69276914385627681934150415460216021506540634061406520))).map Grid.toRows)
private def box27014_13_gram37_run0 : Option (Grid 12) := box27014_13_gram37_run0Rows.map Grid.ofRows
private theorem box27014_13_gram37_run0_eq : (box27014_13_gram35_right.bind (run row27014Orientation.signs 30 0x319493509540958690539562936290628532934153415041546065406520321052a69276914385627681934150415460216021506540634061406520)) = box27014_13_gram37_run0 := by decide +kernel

private theorem box27014_13_gram37_run : box27014_13_gram35_right.bind (run row27014Orientation.signs 30 0x319493509540958690539562936290628532934153415041546065406520321052a69276914385627681934150415460216021506540634061406520) = box27014_13_gram37_run0 :=
  box27014_13_gram37_run0_eq

def box27014_13_gram37 : Tree 12 := .close 30 0x319493509540958690539562936290628532934153415041546065406520321052a69276914385627681934150415460216021506540634061406520
private theorem box27014_13_gram37_checked : box27014_13_gram37.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram35_right = true :=
  Tree.checkToFrom_close_eq box27014_13_gram37_run (by decide +kernel)

def box27014_13_gram35 : Tree 12 := .split 82 0x85a69143934150415460215065406520a8b99143605293415041546065406520914360529861934150415460216065406140652092659143605293415041546065406520914360529341504154606540652091436052934150415460654065209143605293415041546065406520605250415460654065209143605293415041546065406520914350626052546065406520506260525460654065209364614350626340 0 6 (87623611375104) box27014_13_gram36 box27014_13_gram37
private theorem box27014_13_gram35_checked : box27014_13_gram35.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box27014_13_gram35_run box27014_13_gram35_left_eq box27014_13_gram35_right_eq box27014_13_gram36_checked box27014_13_gram37_checked

def box27014_13_gram29 : Tree 12 := .split 0 0x0 4 6 (-73001715535640) box27014_13_gram30 box27014_13_gram35
private theorem box27014_13_gram29_checked : box27014_13_gram29.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box27014_13_gram29_run box27014_13_gram29_left_eq box27014_13_gram29_right_eq box27014_13_gram30_checked box27014_13_gram35_checked

private theorem box27014_13_gram38_run : box27014_13_gram28_right.bind (run row27014Orientation.signs 0 0x0) = box27014_13_gram28_right :=
  run_from_zero row27014Orientation.signs 0 box27014_13_gram28_right

private def box27014_13_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram28_right 0 0 4 6 (-73001715535640) false).map Grid.toRows)
private def box27014_13_gram38_left : Option (Grid 12) := box27014_13_gram38_leftRows.map Grid.ofRows
private theorem box27014_13_gram38_left_eq : splitChild? row27014Orientation.signs box27014_13_gram28_right 0 0 4 6 (-73001715535640) false = box27014_13_gram38_left := by decide +kernel

private def box27014_13_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram28_right 0 0 4 6 (-73001715535640) true).map Grid.toRows)
private def box27014_13_gram38_right : Option (Grid 12) := box27014_13_gram38_rightRows.map Grid.ofRows
private theorem box27014_13_gram38_right_eq : splitChild? row27014Orientation.signs box27014_13_gram28_right 0 0 4 6 (-73001715535640) true = box27014_13_gram38_right := by decide +kernel

private def box27014_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram38_left.bind (run row27014Orientation.signs 4 0x6143634042966043))).map Grid.toRows)
private def box27014_13_gram39_run0 : Option (Grid 12) := box27014_13_gram39_run0Rows.map Grid.ofRows
private theorem box27014_13_gram39_run0_eq : (box27014_13_gram38_left.bind (run row27014Orientation.signs 4 0x6143634042966043)) = box27014_13_gram39_run0 := by decide +kernel

private theorem box27014_13_gram39_run : box27014_13_gram38_left.bind (run row27014Orientation.signs 4 0x6143634042966043) = box27014_13_gram39_run0 :=
  box27014_13_gram39_run0_eq

private def box27014_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram39_run0 0 0 0 6 (149447676743058) false).map Grid.toRows)
private def box27014_13_gram39_left : Option (Grid 12) := box27014_13_gram39_leftRows.map Grid.ofRows
private theorem box27014_13_gram39_left_eq : splitChild? row27014Orientation.signs box27014_13_gram39_run0 0 0 0 6 (149447676743058) false = box27014_13_gram39_left := by decide +kernel

private def box27014_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram39_run0 0 0 0 6 (149447676743058) true).map Grid.toRows)
private def box27014_13_gram39_right : Option (Grid 12) := box27014_13_gram39_rightRows.map Grid.ofRows
private theorem box27014_13_gram39_right_eq : splitChild? row27014Orientation.signs box27014_13_gram39_run0 0 0 0 6 (149447676743058) true = box27014_13_gram39_right := by decide +kernel

private def box27014_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram39_left.bind (run row27014Orientation.signs 11 0x42606420604242313280421042969276768121606140))).map Grid.toRows)
private def box27014_13_gram40_run0 : Option (Grid 12) := box27014_13_gram40_run0Rows.map Grid.ofRows
private theorem box27014_13_gram40_run0_eq : (box27014_13_gram39_left.bind (run row27014Orientation.signs 11 0x42606420604242313280421042969276768121606140)) = box27014_13_gram40_run0 := by decide +kernel

private theorem box27014_13_gram40_run : box27014_13_gram39_left.bind (run row27014Orientation.signs 11 0x42606420604242313280421042969276768121606140) = box27014_13_gram40_run0 :=
  box27014_13_gram40_run0_eq

def box27014_13_gram40 : Tree 12 := .close 11 0x42606420604242313280421042969276768121606140
private theorem box27014_13_gram40_checked : box27014_13_gram40.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box27014_13_gram40_run (by decide +kernel)

private def box27014_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram39_right.bind (run row27014Orientation.signs 16 0x6042426064204296927660427681423132802180614042106143806221606340))).map Grid.toRows)
private def box27014_13_gram41_run0 : Option (Grid 12) := box27014_13_gram41_run0Rows.map Grid.ofRows
private theorem box27014_13_gram41_run0_eq : (box27014_13_gram39_right.bind (run row27014Orientation.signs 16 0x6042426064204296927660427681423132802180614042106143806221606340)) = box27014_13_gram41_run0 := by decide +kernel

private theorem box27014_13_gram41_run : box27014_13_gram39_right.bind (run row27014Orientation.signs 16 0x6042426064204296927660427681423132802180614042106143806221606340) = box27014_13_gram41_run0 :=
  box27014_13_gram41_run0_eq

def box27014_13_gram41 : Tree 12 := .close 16 0x6042426064204296927660427681423132802180614042106143806221606340
private theorem box27014_13_gram41_checked : box27014_13_gram41.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box27014_13_gram41_run (by decide +kernel)

def box27014_13_gram39 : Tree 12 := .split 4 0x6143634042966043 0 6 (149447676743058) box27014_13_gram40 box27014_13_gram41
private theorem box27014_13_gram39_checked : box27014_13_gram39.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram38_left = true :=
  Tree.checkToFrom_split_eq box27014_13_gram39_run box27014_13_gram39_left_eq box27014_13_gram39_right_eq box27014_13_gram40_checked box27014_13_gram41_checked

private def box27014_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram38_right.bind (run row27014Orientation.signs 19 0x9143934191439341914393419143934191439341906292769143768161409364614360436340))).map Grid.toRows)
private def box27014_13_gram42_run0 : Option (Grid 12) := box27014_13_gram42_run0Rows.map Grid.ofRows
private theorem box27014_13_gram42_run0_eq : (box27014_13_gram38_right.bind (run row27014Orientation.signs 19 0x9143934191439341914393419143934191439341906292769143768161409364614360436340)) = box27014_13_gram42_run0 := by decide +kernel

private theorem box27014_13_gram42_run : box27014_13_gram38_right.bind (run row27014Orientation.signs 19 0x9143934191439341914393419143934191439341906292769143768161409364614360436340) = box27014_13_gram42_run0 :=
  box27014_13_gram42_run0_eq

private def box27014_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram42_run0 0 0 0 6 (137002411736039) false).map Grid.toRows)
private def box27014_13_gram42_left : Option (Grid 12) := box27014_13_gram42_leftRows.map Grid.ofRows
private theorem box27014_13_gram42_left_eq : splitChild? row27014Orientation.signs box27014_13_gram42_run0 0 0 0 6 (137002411736039) false = box27014_13_gram42_left := by decide +kernel

private def box27014_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27014Orientation.signs box27014_13_gram42_run0 0 0 0 6 (137002411736039) true).map Grid.toRows)
private def box27014_13_gram42_right : Option (Grid 12) := box27014_13_gram42_rightRows.map Grid.ofRows
private theorem box27014_13_gram42_right_eq : splitChild? row27014Orientation.signs box27014_13_gram42_run0 0 0 0 6 (137002411736039) true = box27014_13_gram42_right := by decide +kernel

private def box27014_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram42_left.bind (run row27014Orientation.signs 24 0x934193409140904390319140931091439341903191409310934190319140934190319140934190319140906293419031))).map Grid.toRows)
private def box27014_13_gram43_run0 : Option (Grid 12) := box27014_13_gram43_run0Rows.map Grid.ofRows
private theorem box27014_13_gram43_run0_eq : (box27014_13_gram42_left.bind (run row27014Orientation.signs 24 0x934193409140904390319140931091439341903191409310934190319140934190319140934190319140906293419031)) = box27014_13_gram43_run0 := by decide +kernel

private theorem box27014_13_gram43_run : box27014_13_gram42_left.bind (run row27014Orientation.signs 24 0x934193409140904390319140931091439341903191409310934190319140934190319140934190319140906293419031) = box27014_13_gram43_run0 :=
  box27014_13_gram43_run0_eq

def box27014_13_gram43 : Tree 12 := .close 24 0x934193409140904390319140931091439341903191409310934190319140934190319140934190319140906293419031
private theorem box27014_13_gram43_checked : box27014_13_gram43.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram42_left = true :=
  Tree.checkToFrom_close_eq box27014_13_gram43_run (by decide +kernel)

private def box27014_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27014_13_gram42_right.bind (run row27014Orientation.signs 9 0x604242604230321042962186216061406430))).map Grid.toRows)
private def box27014_13_gram44_run0 : Option (Grid 12) := box27014_13_gram44_run0Rows.map Grid.ofRows
private theorem box27014_13_gram44_run0_eq : (box27014_13_gram42_right.bind (run row27014Orientation.signs 9 0x604242604230321042962186216061406430)) = box27014_13_gram44_run0 := by decide +kernel

private theorem box27014_13_gram44_run : box27014_13_gram42_right.bind (run row27014Orientation.signs 9 0x604242604230321042962186216061406430) = box27014_13_gram44_run0 :=
  box27014_13_gram44_run0_eq

def box27014_13_gram44 : Tree 12 := .close 9 0x604242604230321042962186216061406430
private theorem box27014_13_gram44_checked : box27014_13_gram44.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram42_right = true :=
  Tree.checkToFrom_close_eq box27014_13_gram44_run (by decide +kernel)

def box27014_13_gram42 : Tree 12 := .split 19 0x9143934191439341914393419143934191439341906292769143768161409364614360436340 0 6 (137002411736039) box27014_13_gram43 box27014_13_gram44
private theorem box27014_13_gram42_checked : box27014_13_gram42.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram38_right = true :=
  Tree.checkToFrom_split_eq box27014_13_gram42_run box27014_13_gram42_left_eq box27014_13_gram42_right_eq box27014_13_gram43_checked box27014_13_gram44_checked

def box27014_13_gram38 : Tree 12 := .split 0 0x0 4 6 (-73001715535640) box27014_13_gram39 box27014_13_gram42
private theorem box27014_13_gram38_checked : box27014_13_gram38.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box27014_13_gram38_run box27014_13_gram38_left_eq box27014_13_gram38_right_eq box27014_13_gram39_checked box27014_13_gram42_checked

def box27014_13_gram28 : Tree 12 := .split 0 0x0 0 6 (113962555242305) box27014_13_gram29 box27014_13_gram38
private theorem box27014_13_gram28_checked : box27014_13_gram28.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27014_13_gram28_run box27014_13_gram28_left_eq box27014_13_gram28_right_eq box27014_13_gram29_checked box27014_13_gram38_checked

def box27014_13_gram0 : Tree 12 := .split 5 0x215092b7b28761526052 4 6 (-118321138968951) box27014_13_gram1 box27014_13_gram28
private theorem box27014_13_gram0_checked : box27014_13_gram0.checkToFrom row27014Orientation.signs (fun _ => false) box27014_13_start = true :=
  Tree.checkToFrom_split_eq box27014_13_gram0_run box27014_13_gram0_left_eq box27014_13_gram0_right_eq box27014_13_gram1_checked box27014_13_gram28_checked

def box27014_13 : CoherenceTree 12 := .box box27014_13_gram0

theorem box27014_13_checked : box27014_13.withAngles row27014Pattern row27014Orientation.signs row27014Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27014Pattern) (s := row27014Orientation.signs) (cuts := row27014Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27014_13_gram0)
    box27014_13_start_eq box27014_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
