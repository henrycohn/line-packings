module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part113.Row27121Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27121 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27121_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27121Pattern row27121Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box27121_13_start : Option (Grid 12) := box27121_13_startRows.map Grid.ofRows
private theorem box27121_13_start_eq : (some (angleStart row27121Pattern row27121Cuts (208590549928640, 208959985835573))) = box27121_13_start := by decide +kernel

private def box27121_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_start.bind (run row27121Orientation.signs 14 0xb7a2a2b742b674959275a9b4b16484a354a3b043a043908190418230))).map Grid.toRows)
private def box27121_13_gram0_run0 : Option (Grid 12) := box27121_13_gram0_run0Rows.map Grid.ofRows
private theorem box27121_13_gram0_run0_eq : (box27121_13_start.bind (run row27121Orientation.signs 14 0xb7a2a2b742b674959275a9b4b16484a354a3b043a043908190418230)) = box27121_13_gram0_run0 := by decide +kernel

private theorem box27121_13_gram0_run : box27121_13_start.bind (run row27121Orientation.signs 14 0xb7a2a2b742b674959275a9b4b16484a354a3b043a043908190418230) = box27121_13_gram0_run0 :=
  box27121_13_gram0_run0_eq

private def box27121_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_13_gram0_run0 0 0 0 7 (118321138968950) false).map Grid.toRows)
private def box27121_13_gram0_left : Option (Grid 12) := box27121_13_gram0_leftRows.map Grid.ofRows
private theorem box27121_13_gram0_left_eq : splitChild? row27121Orientation.signs box27121_13_gram0_run0 0 0 0 7 (118321138968950) false = box27121_13_gram0_left := by decide +kernel

private def box27121_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_13_gram0_run0 0 0 0 7 (118321138968950) true).map Grid.toRows)
private def box27121_13_gram0_right : Option (Grid 12) := box27121_13_gram0_rightRows.map Grid.ofRows
private theorem box27121_13_gram0_right_eq : splitChild? row27121Orientation.signs box27121_13_gram0_run0 0 0 0 7 (118321138968950) true = box27121_13_gram0_right := by decide +kernel

private def box27121_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_gram0_left.bind (run row27121Orientation.signs 1 0xb072))).map Grid.toRows)
private def box27121_13_gram1_run0 : Option (Grid 12) := box27121_13_gram1_run0Rows.map Grid.ofRows
private theorem box27121_13_gram1_run0_eq : (box27121_13_gram0_left.bind (run row27121Orientation.signs 1 0xb072)) = box27121_13_gram1_run0 := by decide +kernel

private theorem box27121_13_gram1_run : box27121_13_gram0_left.bind (run row27121Orientation.signs 1 0xb072) = box27121_13_gram1_run0 :=
  box27121_13_gram1_run0_eq

private def box27121_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_13_gram1_run0 0 0 4 7 (-131144320349063) false).map Grid.toRows)
private def box27121_13_gram1_left : Option (Grid 12) := box27121_13_gram1_leftRows.map Grid.ofRows
private theorem box27121_13_gram1_left_eq : splitChild? row27121Orientation.signs box27121_13_gram1_run0 0 0 4 7 (-131144320349063) false = box27121_13_gram1_left := by decide +kernel

private def box27121_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_13_gram1_run0 0 0 4 7 (-131144320349063) true).map Grid.toRows)
private def box27121_13_gram1_right : Option (Grid 12) := box27121_13_gram1_rightRows.map Grid.ofRows
private theorem box27121_13_gram1_right_eq : splitChild? row27121Orientation.signs box27121_13_gram1_run0 0 0 4 7 (-131144320349063) true = box27121_13_gram1_right := by decide +kernel

private theorem box27121_13_gram2_run : box27121_13_gram1_left.bind (run row27121Orientation.signs 0 0x0) = box27121_13_gram1_left :=
  run_from_zero row27121Orientation.signs 0 box27121_13_gram1_left

private def box27121_13_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_13_gram1_left 0 0 0 7 (73001715535639) false).map Grid.toRows)
private def box27121_13_gram2_left : Option (Grid 12) := box27121_13_gram2_leftRows.map Grid.ofRows
private theorem box27121_13_gram2_left_eq : splitChild? row27121Orientation.signs box27121_13_gram1_left 0 0 0 7 (73001715535639) false = box27121_13_gram2_left := by decide +kernel

private def box27121_13_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_13_gram1_left 0 0 0 7 (73001715535639) true).map Grid.toRows)
private def box27121_13_gram2_right : Option (Grid 12) := box27121_13_gram2_rightRows.map Grid.ofRows
private theorem box27121_13_gram2_right_eq : splitChild? row27121Orientation.signs box27121_13_gram1_left 0 0 0 7 (73001715535639) true = box27121_13_gram2_right := by decide +kernel

private def box27121_13_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_gram2_left.bind (run row27121Orientation.signs 5 0x70bab0a7a0b4b072b740))).map Grid.toRows)
private def box27121_13_gram3_run0 : Option (Grid 12) := box27121_13_gram3_run0Rows.map Grid.ofRows
private theorem box27121_13_gram3_run0_eq : (box27121_13_gram2_left.bind (run row27121Orientation.signs 5 0x70bab0a7a0b4b072b740)) = box27121_13_gram3_run0 := by decide +kernel

private theorem box27121_13_gram3_run : box27121_13_gram2_left.bind (run row27121Orientation.signs 5 0x70bab0a7a0b4b072b740) = box27121_13_gram3_run0 :=
  box27121_13_gram3_run0_eq

def box27121_13_gram3 : Tree 12 := .close 5 0x70bab0a7a0b4b072b740
private theorem box27121_13_gram3_checked : box27121_13_gram3.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_gram2_left = true :=
  Tree.checkToFrom_close_eq box27121_13_gram3_run (by decide +kernel)

private theorem box27121_13_gram4_run : box27121_13_gram2_right.bind (run row27121Orientation.signs 0 0x0) = box27121_13_gram2_right :=
  run_from_zero row27121Orientation.signs 0 box27121_13_gram2_right

private def box27121_13_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_13_gram2_right 0 0 4 7 (-170052153092318) false).map Grid.toRows)
private def box27121_13_gram4_left : Option (Grid 12) := box27121_13_gram4_leftRows.map Grid.ofRows
private theorem box27121_13_gram4_left_eq : splitChild? row27121Orientation.signs box27121_13_gram2_right 0 0 4 7 (-170052153092318) false = box27121_13_gram4_left := by decide +kernel

private def box27121_13_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_13_gram2_right 0 0 4 7 (-170052153092318) true).map Grid.toRows)
private def box27121_13_gram4_right : Option (Grid 12) := box27121_13_gram4_rightRows.map Grid.ofRows
private theorem box27121_13_gram4_right_eq : splitChild? row27121Orientation.signs box27121_13_gram2_right 0 0 4 7 (-170052153092318) true = box27121_13_gram4_right := by decide +kernel

private def box27121_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_gram4_left.bind (run row27121Orientation.signs 1 0x8591))).map Grid.toRows)
private def box27121_13_gram5_run0 : Option (Grid 12) := box27121_13_gram5_run0Rows.map Grid.ofRows
private theorem box27121_13_gram5_run0_eq : (box27121_13_gram4_left.bind (run row27121Orientation.signs 1 0x8591)) = box27121_13_gram5_run0 := by decide +kernel

private theorem box27121_13_gram5_run : box27121_13_gram4_left.bind (run row27121Orientation.signs 1 0x8591) = box27121_13_gram5_run0 :=
  box27121_13_gram5_run0_eq

private def box27121_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_13_gram5_run0 0 0 0 7 (95661427252294) false).map Grid.toRows)
private def box27121_13_gram5_left : Option (Grid 12) := box27121_13_gram5_leftRows.map Grid.ofRows
private theorem box27121_13_gram5_left_eq : splitChild? row27121Orientation.signs box27121_13_gram5_run0 0 0 0 7 (95661427252294) false = box27121_13_gram5_left := by decide +kernel

private def box27121_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_13_gram5_run0 0 0 0 7 (95661427252294) true).map Grid.toRows)
private def box27121_13_gram5_right : Option (Grid 12) := box27121_13_gram5_rightRows.map Grid.ofRows
private theorem box27121_13_gram5_right_eq : splitChild? row27121Orientation.signs box27121_13_gram5_run0 0 0 0 7 (95661427252294) true = box27121_13_gram5_right := by decide +kernel

private def box27121_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_gram5_left.bind (run row27121Orientation.signs 1 0x9072))).map Grid.toRows)
private def box27121_13_gram6_run0 : Option (Grid 12) := box27121_13_gram6_run0Rows.map Grid.ofRows
private theorem box27121_13_gram6_run0_eq : (box27121_13_gram5_left.bind (run row27121Orientation.signs 1 0x9072)) = box27121_13_gram6_run0 := by decide +kernel

private theorem box27121_13_gram6_run : box27121_13_gram5_left.bind (run row27121Orientation.signs 1 0x9072) = box27121_13_gram6_run0 :=
  box27121_13_gram6_run0_eq

private def box27121_13_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_13_gram6_run0 0 0 4 7 (-189506069463946) false).map Grid.toRows)
private def box27121_13_gram6_left : Option (Grid 12) := box27121_13_gram6_leftRows.map Grid.ofRows
private theorem box27121_13_gram6_left_eq : splitChild? row27121Orientation.signs box27121_13_gram6_run0 0 0 4 7 (-189506069463946) false = box27121_13_gram6_left := by decide +kernel

private def box27121_13_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_13_gram6_run0 0 0 4 7 (-189506069463946) true).map Grid.toRows)
private def box27121_13_gram6_right : Option (Grid 12) := box27121_13_gram6_rightRows.map Grid.ofRows
private theorem box27121_13_gram6_right_eq : splitChild? row27121Orientation.signs box27121_13_gram6_run0 0 0 4 7 (-189506069463946) true = box27121_13_gram6_right := by decide +kernel

private def box27121_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_gram6_left.bind (run row27121Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box27121_13_gram7_run0 : Option (Grid 12) := box27121_13_gram7_run0Rows.map Grid.ofRows
private theorem box27121_13_gram7_run0_eq : (box27121_13_gram6_left.bind (run row27121Orientation.signs 2 0x70949074)) = box27121_13_gram7_run0 := by decide +kernel

private theorem box27121_13_gram7_run : box27121_13_gram6_left.bind (run row27121Orientation.signs 2 0x70949074) = box27121_13_gram7_run0 :=
  box27121_13_gram7_run0_eq

def box27121_13_gram7 : Tree 12 := .close 2 0x70949074
private theorem box27121_13_gram7_checked : box27121_13_gram7.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_gram6_left = true :=
  Tree.checkToFrom_close_eq box27121_13_gram7_run (by decide +kernel)

private def box27121_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_gram6_right.bind (run row27121Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box27121_13_gram8_run0 : Option (Grid 12) := box27121_13_gram8_run0Rows.map Grid.ofRows
private theorem box27121_13_gram8_run0_eq : (box27121_13_gram6_right.bind (run row27121Orientation.signs 2 0x70949074)) = box27121_13_gram8_run0 := by decide +kernel

private theorem box27121_13_gram8_run : box27121_13_gram6_right.bind (run row27121Orientation.signs 2 0x70949074) = box27121_13_gram8_run0 :=
  box27121_13_gram8_run0_eq

def box27121_13_gram8 : Tree 12 := .close 2 0x70949074
private theorem box27121_13_gram8_checked : box27121_13_gram8.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_gram6_right = true :=
  Tree.checkToFrom_close_eq box27121_13_gram8_run (by decide +kernel)

def box27121_13_gram6 : Tree 12 := .split 1 0x9072 4 7 (-189506069463946) box27121_13_gram7 box27121_13_gram8
private theorem box27121_13_gram6_checked : box27121_13_gram6.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_gram5_left = true :=
  Tree.checkToFrom_split_eq box27121_13_gram6_run box27121_13_gram6_left_eq box27121_13_gram6_right_eq box27121_13_gram7_checked box27121_13_gram8_checked

private def box27121_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_gram5_right.bind (run row27121Orientation.signs 2 0x90727320))).map Grid.toRows)
private def box27121_13_gram9_run0 : Option (Grid 12) := box27121_13_gram9_run0Rows.map Grid.ofRows
private theorem box27121_13_gram9_run0_eq : (box27121_13_gram5_right.bind (run row27121Orientation.signs 2 0x90727320)) = box27121_13_gram9_run0 := by decide +kernel

private theorem box27121_13_gram9_run : box27121_13_gram5_right.bind (run row27121Orientation.signs 2 0x90727320) = box27121_13_gram9_run0 :=
  box27121_13_gram9_run0_eq

private def box27121_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_13_gram9_run0 0 0 4 7 (-189506069463946) false).map Grid.toRows)
private def box27121_13_gram9_left : Option (Grid 12) := box27121_13_gram9_leftRows.map Grid.ofRows
private theorem box27121_13_gram9_left_eq : splitChild? row27121Orientation.signs box27121_13_gram9_run0 0 0 4 7 (-189506069463946) false = box27121_13_gram9_left := by decide +kernel

private def box27121_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_13_gram9_run0 0 0 4 7 (-189506069463946) true).map Grid.toRows)
private def box27121_13_gram9_right : Option (Grid 12) := box27121_13_gram9_rightRows.map Grid.ofRows
private theorem box27121_13_gram9_right_eq : splitChild? row27121Orientation.signs box27121_13_gram9_run0 0 0 4 7 (-189506069463946) true = box27121_13_gram9_right := by decide +kernel

private def box27121_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_gram9_left.bind (run row27121Orientation.signs 13 0x85b68695b532857171302130b3a871a4a194a974a87332707340))).map Grid.toRows)
private def box27121_13_gram10_run0 : Option (Grid 12) := box27121_13_gram10_run0Rows.map Grid.ofRows
private theorem box27121_13_gram10_run0_eq : (box27121_13_gram9_left.bind (run row27121Orientation.signs 13 0x85b68695b532857171302130b3a871a4a194a974a87332707340)) = box27121_13_gram10_run0 := by decide +kernel

private theorem box27121_13_gram10_run : box27121_13_gram9_left.bind (run row27121Orientation.signs 13 0x85b68695b532857171302130b3a871a4a194a974a87332707340) = box27121_13_gram10_run0 :=
  box27121_13_gram10_run0_eq

private def box27121_13_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_13_gram10_run0 0 0 0 7 (106991283110622) false).map Grid.toRows)
private def box27121_13_gram10_left : Option (Grid 12) := box27121_13_gram10_leftRows.map Grid.ofRows
private theorem box27121_13_gram10_left_eq : splitChild? row27121Orientation.signs box27121_13_gram10_run0 0 0 0 7 (106991283110622) false = box27121_13_gram10_left := by decide +kernel

private def box27121_13_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_13_gram10_run0 0 0 0 7 (106991283110622) true).map Grid.toRows)
private def box27121_13_gram10_right : Option (Grid 12) := box27121_13_gram10_rightRows.map Grid.ofRows
private theorem box27121_13_gram10_right_eq : splitChild? row27121Orientation.signs box27121_13_gram10_run0 0 0 0 7 (106991283110622) true = box27121_13_gram10_right := by decide +kernel

private def box27121_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_gram10_left.bind (run row27121Orientation.signs 5 0xa074a073a043a3707340))).map Grid.toRows)
private def box27121_13_gram11_run0 : Option (Grid 12) := box27121_13_gram11_run0Rows.map Grid.ofRows
private theorem box27121_13_gram11_run0_eq : (box27121_13_gram10_left.bind (run row27121Orientation.signs 5 0xa074a073a043a3707340)) = box27121_13_gram11_run0 := by decide +kernel

private theorem box27121_13_gram11_run : box27121_13_gram10_left.bind (run row27121Orientation.signs 5 0xa074a073a043a3707340) = box27121_13_gram11_run0 :=
  box27121_13_gram11_run0_eq

def box27121_13_gram11 : Tree 12 := .close 5 0xa074a073a043a3707340
private theorem box27121_13_gram11_checked : box27121_13_gram11.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_gram10_left = true :=
  Tree.checkToFrom_close_eq box27121_13_gram11_run (by decide +kernel)

private def box27121_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_gram10_right.bind (run row27121Orientation.signs 32 0xa853a8b28571537173a08270a340a24071407130429785b68296869571a470a4a07475a392a38573a2738273a173a0738073b5328791537142313270734071307320))).map Grid.toRows)
private def box27121_13_gram12_run0 : Option (Grid 12) := box27121_13_gram12_run0Rows.map Grid.ofRows
private theorem box27121_13_gram12_run0_eq : (box27121_13_gram10_right.bind (run row27121Orientation.signs 32 0xa853a8b28571537173a08270a340a24071407130429785b68296869571a470a4a07475a392a38573a2738273a173a0738073b5328791537142313270734071307320)) = box27121_13_gram12_run0 := by decide +kernel

private def box27121_13_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_gram12_run0.bind (run row27121Orientation.signs 1 0xa853))).map Grid.toRows)
private def box27121_13_gram12_run32 : Option (Grid 12) := box27121_13_gram12_run32Rows.map Grid.ofRows
private theorem box27121_13_gram12_run32_eq : (box27121_13_gram12_run0.bind (run row27121Orientation.signs 1 0xa853)) = box27121_13_gram12_run32 := by decide +kernel

private theorem box27121_13_gram12_run : box27121_13_gram10_right.bind (run row27121Orientation.signs 33 0xa853a8b28571537173a08270a340a24071407130429785b68296869571a470a4a07475a392a38573a2738273a173a0738073b5328791537142313270734071307320) = box27121_13_gram12_run32 :=
  run_from_eq row27121Orientation.signs 32 1 0xa853a8b28571537173a08270a340a24071407130429785b68296869571a470a4a07475a392a38573a2738273a173a0738073b5328791537142313270734071307320 box27121_13_gram12_run0_eq (box27121_13_gram12_run32_eq)

def box27121_13_gram12 : Tree 12 := .close 33 0xa853a8b28571537173a08270a340a24071407130429785b68296869571a470a4a07475a392a38573a2738273a173a0738073b5328791537142313270734071307320
private theorem box27121_13_gram12_checked : box27121_13_gram12.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_gram10_right = true :=
  Tree.checkToFrom_close_eq box27121_13_gram12_run (by decide +kernel)

def box27121_13_gram10 : Tree 12 := .split 13 0x85b68695b532857171302130b3a871a4a194a974a87332707340 0 7 (106991283110622) box27121_13_gram11 box27121_13_gram12
private theorem box27121_13_gram10_checked : box27121_13_gram10.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_gram9_left = true :=
  Tree.checkToFrom_split_eq box27121_13_gram10_run box27121_13_gram10_left_eq box27121_13_gram10_right_eq box27121_13_gram11_checked box27121_13_gram12_checked

private def box27121_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_gram9_right.bind (run row27121Orientation.signs 2 0x70949074))).map Grid.toRows)
private def box27121_13_gram13_run0 : Option (Grid 12) := box27121_13_gram13_run0Rows.map Grid.ofRows
private theorem box27121_13_gram13_run0_eq : (box27121_13_gram9_right.bind (run row27121Orientation.signs 2 0x70949074)) = box27121_13_gram13_run0 := by decide +kernel

private theorem box27121_13_gram13_run : box27121_13_gram9_right.bind (run row27121Orientation.signs 2 0x70949074) = box27121_13_gram13_run0 :=
  box27121_13_gram13_run0_eq

def box27121_13_gram13 : Tree 12 := .close 2 0x70949074
private theorem box27121_13_gram13_checked : box27121_13_gram13.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box27121_13_gram13_run (by decide +kernel)

def box27121_13_gram9 : Tree 12 := .split 2 0x90727320 4 7 (-189506069463946) box27121_13_gram10 box27121_13_gram13
private theorem box27121_13_gram9_checked : box27121_13_gram9.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_gram5_right = true :=
  Tree.checkToFrom_split_eq box27121_13_gram9_run box27121_13_gram9_left_eq box27121_13_gram9_right_eq box27121_13_gram10_checked box27121_13_gram13_checked

def box27121_13_gram5 : Tree 12 := .split 1 0x8591 0 7 (95661427252294) box27121_13_gram6 box27121_13_gram9
private theorem box27121_13_gram5_checked : box27121_13_gram5.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_gram4_left = true :=
  Tree.checkToFrom_split_eq box27121_13_gram5_run box27121_13_gram5_left_eq box27121_13_gram5_right_eq box27121_13_gram6_checked box27121_13_gram9_checked

private def box27121_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_gram4_right.bind (run row27121Orientation.signs 5 0x70949074749090a7a974))).map Grid.toRows)
private def box27121_13_gram14_run0 : Option (Grid 12) := box27121_13_gram14_run0Rows.map Grid.ofRows
private theorem box27121_13_gram14_run0_eq : (box27121_13_gram4_right.bind (run row27121Orientation.signs 5 0x70949074749090a7a974)) = box27121_13_gram14_run0 := by decide +kernel

private theorem box27121_13_gram14_run : box27121_13_gram4_right.bind (run row27121Orientation.signs 5 0x70949074749090a7a974) = box27121_13_gram14_run0 :=
  box27121_13_gram14_run0_eq

def box27121_13_gram14 : Tree 12 := .close 5 0x70949074749090a7a974
private theorem box27121_13_gram14_checked : box27121_13_gram14.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_gram4_right = true :=
  Tree.checkToFrom_close_eq box27121_13_gram14_run (by decide +kernel)

def box27121_13_gram4 : Tree 12 := .split 0 0x0 4 7 (-170052153092318) box27121_13_gram5 box27121_13_gram14
private theorem box27121_13_gram4_checked : box27121_13_gram4.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_gram2_right = true :=
  Tree.checkToFrom_split_eq box27121_13_gram4_run box27121_13_gram4_left_eq box27121_13_gram4_right_eq box27121_13_gram5_checked box27121_13_gram14_checked

def box27121_13_gram2 : Tree 12 := .split 0 0x0 0 7 (73001715535639) box27121_13_gram3 box27121_13_gram4
private theorem box27121_13_gram2_checked : box27121_13_gram2.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_gram1_left = true :=
  Tree.checkToFrom_split_eq box27121_13_gram2_run box27121_13_gram2_left_eq box27121_13_gram2_right_eq box27121_13_gram3_checked box27121_13_gram4_checked

private def box27121_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_gram1_right.bind (run row27121Orientation.signs 11 0x40a7a097a0b490b470b4b794b974a974b074b072b740))).map Grid.toRows)
private def box27121_13_gram15_run0 : Option (Grid 12) := box27121_13_gram15_run0Rows.map Grid.ofRows
private theorem box27121_13_gram15_run0_eq : (box27121_13_gram1_right.bind (run row27121Orientation.signs 11 0x40a7a097a0b490b470b4b794b974a974b074b072b740)) = box27121_13_gram15_run0 := by decide +kernel

private theorem box27121_13_gram15_run : box27121_13_gram1_right.bind (run row27121Orientation.signs 11 0x40a7a097a0b490b470b4b794b974a974b074b072b740) = box27121_13_gram15_run0 :=
  box27121_13_gram15_run0_eq

def box27121_13_gram15 : Tree 12 := .close 11 0x40a7a097a0b490b470b4b794b974a974b074b072b740
private theorem box27121_13_gram15_checked : box27121_13_gram15.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_gram1_right = true :=
  Tree.checkToFrom_close_eq box27121_13_gram15_run (by decide +kernel)

def box27121_13_gram1 : Tree 12 := .split 1 0xb072 4 7 (-131144320349063) box27121_13_gram2 box27121_13_gram15
private theorem box27121_13_gram1_checked : box27121_13_gram1.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box27121_13_gram1_run box27121_13_gram1_left_eq box27121_13_gram1_right_eq box27121_13_gram2_checked box27121_13_gram15_checked

private def box27121_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_gram0_right.bind (run row27121Orientation.signs 11 0xb5732130b7a8b3a873a8a873327073a8a87373a87320))).map Grid.toRows)
private def box27121_13_gram16_run0 : Option (Grid 12) := box27121_13_gram16_run0Rows.map Grid.ofRows
private theorem box27121_13_gram16_run0_eq : (box27121_13_gram0_right.bind (run row27121Orientation.signs 11 0xb5732130b7a8b3a873a8a873327073a8a87373a87320)) = box27121_13_gram16_run0 := by decide +kernel

private theorem box27121_13_gram16_run : box27121_13_gram0_right.bind (run row27121Orientation.signs 11 0xb5732130b7a8b3a873a8a873327073a8a87373a87320) = box27121_13_gram16_run0 :=
  box27121_13_gram16_run0_eq

private def box27121_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_13_gram16_run0 0 0 4 7 (-131144320349063) false).map Grid.toRows)
private def box27121_13_gram16_left : Option (Grid 12) := box27121_13_gram16_leftRows.map Grid.ofRows
private theorem box27121_13_gram16_left_eq : splitChild? row27121Orientation.signs box27121_13_gram16_run0 0 0 4 7 (-131144320349063) false = box27121_13_gram16_left := by decide +kernel

private def box27121_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_13_gram16_run0 0 0 4 7 (-131144320349063) true).map Grid.toRows)
private def box27121_13_gram16_right : Option (Grid 12) := box27121_13_gram16_rightRows.map Grid.ofRows
private theorem box27121_13_gram16_right_eq : splitChild? row27121Orientation.signs box27121_13_gram16_run0 0 0 4 7 (-131144320349063) true = box27121_13_gram16_right := by decide +kernel

private theorem box27121_13_gram17_run : box27121_13_gram16_left.bind (run row27121Orientation.signs 0 0x0) = box27121_13_gram16_left :=
  run_from_zero row27121Orientation.signs 0 box27121_13_gram16_left

private def box27121_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_13_gram16_left 0 0 0 7 (163533639123862) false).map Grid.toRows)
private def box27121_13_gram17_left : Option (Grid 12) := box27121_13_gram17_leftRows.map Grid.ofRows
private theorem box27121_13_gram17_left_eq : splitChild? row27121Orientation.signs box27121_13_gram16_left 0 0 0 7 (163533639123862) false = box27121_13_gram17_left := by decide +kernel

private def box27121_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_13_gram16_left 0 0 0 7 (163533639123862) true).map Grid.toRows)
private def box27121_13_gram17_right : Option (Grid 12) := box27121_13_gram17_rightRows.map Grid.ofRows
private theorem box27121_13_gram17_right_eq : splitChild? row27121Orientation.signs box27121_13_gram16_left 0 0 0 7 (163533639123862) true = box27121_13_gram17_right := by decide +kernel

private theorem box27121_13_gram18_run : box27121_13_gram17_left.bind (run row27121Orientation.signs 0 0x0) = box27121_13_gram17_left :=
  run_from_zero row27121Orientation.signs 0 box27121_13_gram17_left

private def box27121_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_13_gram17_left 0 0 4 7 (-170052153092318) false).map Grid.toRows)
private def box27121_13_gram18_left : Option (Grid 12) := box27121_13_gram18_leftRows.map Grid.ofRows
private theorem box27121_13_gram18_left_eq : splitChild? row27121Orientation.signs box27121_13_gram17_left 0 0 4 7 (-170052153092318) false = box27121_13_gram18_left := by decide +kernel

private def box27121_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_13_gram17_left 0 0 4 7 (-170052153092318) true).map Grid.toRows)
private def box27121_13_gram18_right : Option (Grid 12) := box27121_13_gram18_rightRows.map Grid.ofRows
private theorem box27121_13_gram18_right_eq : splitChild? row27121Orientation.signs box27121_13_gram17_left 0 0 4 7 (-170052153092318) true = box27121_13_gram18_right := by decide +kernel

private def box27121_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_gram18_left.bind (run row27121Orientation.signs 3 0xb7a8a974a873))).map Grid.toRows)
private def box27121_13_gram19_run0 : Option (Grid 12) := box27121_13_gram19_run0Rows.map Grid.ofRows
private theorem box27121_13_gram19_run0_eq : (box27121_13_gram18_left.bind (run row27121Orientation.signs 3 0xb7a8a974a873)) = box27121_13_gram19_run0 := by decide +kernel

private theorem box27121_13_gram19_run : box27121_13_gram18_left.bind (run row27121Orientation.signs 3 0xb7a8a974a873) = box27121_13_gram19_run0 :=
  box27121_13_gram19_run0_eq

private def box27121_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_13_gram19_run0 0 0 0 7 (140927389046406) false).map Grid.toRows)
private def box27121_13_gram19_left : Option (Grid 12) := box27121_13_gram19_leftRows.map Grid.ofRows
private theorem box27121_13_gram19_left_eq : splitChild? row27121Orientation.signs box27121_13_gram19_run0 0 0 0 7 (140927389046406) false = box27121_13_gram19_left := by decide +kernel

private def box27121_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_13_gram19_run0 0 0 0 7 (140927389046406) true).map Grid.toRows)
private def box27121_13_gram19_right : Option (Grid 12) := box27121_13_gram19_rightRows.map Grid.ofRows
private theorem box27121_13_gram19_right_eq : splitChild? row27121Orientation.signs box27121_13_gram19_run0 0 0 0 7 (140927389046406) true = box27121_13_gram19_right := by decide +kernel

private def box27121_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_gram19_left.bind (run row27121Orientation.signs 32 0x50315398509885b6907286425091423192a084908270a9409340324082309310429780439072857192a08490a94071a49072a13292819081423192a082707130213085b686b4b5738473a2738273a0738073907232707340))).map Grid.toRows)
private def box27121_13_gram20_run0 : Option (Grid 12) := box27121_13_gram20_run0Rows.map Grid.ofRows
private theorem box27121_13_gram20_run0_eq : (box27121_13_gram19_left.bind (run row27121Orientation.signs 32 0x50315398509885b6907286425091423192a084908270a9409340324082309310429780439072857192a08490a94071a49072a13292819081423192a082707130213085b686b4b5738473a2738273a0738073907232707340)) = box27121_13_gram20_run0 := by decide +kernel

private def box27121_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_gram20_run0.bind (run row27121Orientation.signs 12 0x50315398509885b6907286425091423192a084908270a940))).map Grid.toRows)
private def box27121_13_gram20_run32 : Option (Grid 12) := box27121_13_gram20_run32Rows.map Grid.ofRows
private theorem box27121_13_gram20_run32_eq : (box27121_13_gram20_run0.bind (run row27121Orientation.signs 12 0x50315398509885b6907286425091423192a084908270a940)) = box27121_13_gram20_run32 := by decide +kernel

private theorem box27121_13_gram20_run : box27121_13_gram19_left.bind (run row27121Orientation.signs 44 0x50315398509885b6907286425091423192a084908270a9409340324082309310429780439072857192a08490a94071a49072a13292819081423192a082707130213085b686b4b5738473a2738273a0738073907232707340) = box27121_13_gram20_run32 :=
  run_from_eq row27121Orientation.signs 32 12 0x50315398509885b6907286425091423192a084908270a9409340324082309310429780439072857192a08490a94071a49072a13292819081423192a082707130213085b686b4b5738473a2738273a0738073907232707340 box27121_13_gram20_run0_eq (box27121_13_gram20_run32_eq)

def box27121_13_gram20 : Tree 12 := .close 44 0x50315398509885b6907286425091423192a084908270a9409340324082309310429780439072857192a08490a94071a49072a13292819081423192a082707130213085b686b4b5738473a2738273a0738073907232707340
private theorem box27121_13_gram20_checked : box27121_13_gram20.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box27121_13_gram20_run (by decide +kernel)

private def box27121_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_gram19_right.bind (run row27121Orientation.signs 32 0x402121402130421032104297218782969276718575a38273814376328571864071302130a320632063b885b6b3a586b475a3b5738473a273807376b2a0726072327073407320))).map Grid.toRows)
private def box27121_13_gram21_run0 : Option (Grid 12) := box27121_13_gram21_run0Rows.map Grid.ofRows
private theorem box27121_13_gram21_run0_eq : (box27121_13_gram19_right.bind (run row27121Orientation.signs 32 0x402121402130421032104297218782969276718575a38273814376328571864071302130a320632063b885b6b3a586b475a3b5738473a273807376b2a0726072327073407320)) = box27121_13_gram21_run0 := by decide +kernel

private def box27121_13_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_gram21_run0.bind (run row27121Orientation.signs 3 0x402121402130))).map Grid.toRows)
private def box27121_13_gram21_run32 : Option (Grid 12) := box27121_13_gram21_run32Rows.map Grid.ofRows
private theorem box27121_13_gram21_run32_eq : (box27121_13_gram21_run0.bind (run row27121Orientation.signs 3 0x402121402130)) = box27121_13_gram21_run32 := by decide +kernel

private theorem box27121_13_gram21_run : box27121_13_gram19_right.bind (run row27121Orientation.signs 35 0x402121402130421032104297218782969276718575a38273814376328571864071302130a320632063b885b6b3a586b475a3b5738473a273807376b2a0726072327073407320) = box27121_13_gram21_run32 :=
  run_from_eq row27121Orientation.signs 32 3 0x402121402130421032104297218782969276718575a38273814376328571864071302130a320632063b885b6b3a586b475a3b5738473a273807376b2a0726072327073407320 box27121_13_gram21_run0_eq (box27121_13_gram21_run32_eq)

def box27121_13_gram21 : Tree 12 := .close 35 0x402121402130421032104297218782969276718575a38273814376328571864071302130a320632063b885b6b3a586b475a3b5738473a273807376b2a0726072327073407320
private theorem box27121_13_gram21_checked : box27121_13_gram21.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box27121_13_gram21_run (by decide +kernel)

def box27121_13_gram19 : Tree 12 := .split 3 0xb7a8a974a873 0 7 (140927389046406) box27121_13_gram20 box27121_13_gram21
private theorem box27121_13_gram19_checked : box27121_13_gram19.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box27121_13_gram19_run box27121_13_gram19_left_eq box27121_13_gram19_right_eq box27121_13_gram20_checked box27121_13_gram21_checked

private def box27121_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_gram18_right.bind (run row27121Orientation.signs 2 0x84a74297))).map Grid.toRows)
private def box27121_13_gram22_run0 : Option (Grid 12) := box27121_13_gram22_run0Rows.map Grid.ofRows
private theorem box27121_13_gram22_run0_eq : (box27121_13_gram18_right.bind (run row27121Orientation.signs 2 0x84a74297)) = box27121_13_gram22_run0 := by decide +kernel

private theorem box27121_13_gram22_run : box27121_13_gram18_right.bind (run row27121Orientation.signs 2 0x84a74297) = box27121_13_gram22_run0 :=
  box27121_13_gram22_run0_eq

private def box27121_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_13_gram22_run0 0 0 0 7 (140927389046406) false).map Grid.toRows)
private def box27121_13_gram22_left : Option (Grid 12) := box27121_13_gram22_leftRows.map Grid.ofRows
private theorem box27121_13_gram22_left_eq : splitChild? row27121Orientation.signs box27121_13_gram22_run0 0 0 0 7 (140927389046406) false = box27121_13_gram22_left := by decide +kernel

private def box27121_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_13_gram22_run0 0 0 0 7 (140927389046406) true).map Grid.toRows)
private def box27121_13_gram22_right : Option (Grid 12) := box27121_13_gram22_rightRows.map Grid.ofRows
private theorem box27121_13_gram22_right_eq : splitChild? row27121Orientation.signs box27121_13_gram22_run0 0 0 0 7 (140927389046406) true = box27121_13_gram22_right := by decide +kernel

private def box27121_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_gram22_left.bind (run row27121Orientation.signs 3 0x423121303270))).map Grid.toRows)
private def box27121_13_gram23_run0 : Option (Grid 12) := box27121_13_gram23_run0Rows.map Grid.ofRows
private theorem box27121_13_gram23_run0_eq : (box27121_13_gram22_left.bind (run row27121Orientation.signs 3 0x423121303270)) = box27121_13_gram23_run0 := by decide +kernel

private theorem box27121_13_gram23_run : box27121_13_gram22_left.bind (run row27121Orientation.signs 3 0x423121303270) = box27121_13_gram23_run0 :=
  box27121_13_gram23_run0_eq

private def box27121_13_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_13_gram23_run0 0 0 4 7 (-150598236720691) false).map Grid.toRows)
private def box27121_13_gram23_left : Option (Grid 12) := box27121_13_gram23_leftRows.map Grid.ofRows
private theorem box27121_13_gram23_left_eq : splitChild? row27121Orientation.signs box27121_13_gram23_run0 0 0 4 7 (-150598236720691) false = box27121_13_gram23_left := by decide +kernel

private def box27121_13_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27121Orientation.signs box27121_13_gram23_run0 0 0 4 7 (-150598236720691) true).map Grid.toRows)
private def box27121_13_gram23_right : Option (Grid 12) := box27121_13_gram23_rightRows.map Grid.ofRows
private theorem box27121_13_gram23_right_eq : splitChild? row27121Orientation.signs box27121_13_gram23_run0 0 0 4 7 (-150598236720691) true = box27121_13_gram23_right := by decide +kernel

private def box27121_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_gram23_left.bind (run row27121Orientation.signs 4 0x70a4a074a0737340))).map Grid.toRows)
private def box27121_13_gram24_run0 : Option (Grid 12) := box27121_13_gram24_run0Rows.map Grid.ofRows
private theorem box27121_13_gram24_run0_eq : (box27121_13_gram23_left.bind (run row27121Orientation.signs 4 0x70a4a074a0737340)) = box27121_13_gram24_run0 := by decide +kernel

private theorem box27121_13_gram24_run : box27121_13_gram23_left.bind (run row27121Orientation.signs 4 0x70a4a074a0737340) = box27121_13_gram24_run0 :=
  box27121_13_gram24_run0_eq

def box27121_13_gram24 : Tree 12 := .close 4 0x70a4a074a0737340
private theorem box27121_13_gram24_checked : box27121_13_gram24.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_gram23_left = true :=
  Tree.checkToFrom_close_eq box27121_13_gram24_run (by decide +kernel)

private def box27121_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_gram23_right.bind (run row27121Orientation.signs 3 0x976276424270))).map Grid.toRows)
private def box27121_13_gram25_run0 : Option (Grid 12) := box27121_13_gram25_run0Rows.map Grid.ofRows
private theorem box27121_13_gram25_run0_eq : (box27121_13_gram23_right.bind (run row27121Orientation.signs 3 0x976276424270)) = box27121_13_gram25_run0 := by decide +kernel

private theorem box27121_13_gram25_run : box27121_13_gram23_right.bind (run row27121Orientation.signs 3 0x976276424270) = box27121_13_gram25_run0 :=
  box27121_13_gram25_run0_eq

def box27121_13_gram25 : Tree 12 := .close 3 0x976276424270
private theorem box27121_13_gram25_checked : box27121_13_gram25.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_gram23_right = true :=
  Tree.checkToFrom_close_eq box27121_13_gram25_run (by decide +kernel)

def box27121_13_gram23 : Tree 12 := .split 3 0x423121303270 4 7 (-150598236720691) box27121_13_gram24 box27121_13_gram25
private theorem box27121_13_gram23_checked : box27121_13_gram23.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_gram22_left = true :=
  Tree.checkToFrom_split_eq box27121_13_gram23_run box27121_13_gram23_left_eq box27121_13_gram23_right_eq box27121_13_gram24_checked box27121_13_gram25_checked

private def box27121_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_gram22_right.bind (run row27121Orientation.signs 32 0x214021304210321042972187829671a4a132928142318640713021308296a27382738073604232708640a14073a842979275a87384735273a0738073a0726072423132707320))).map Grid.toRows)
private def box27121_13_gram26_run0 : Option (Grid 12) := box27121_13_gram26_run0Rows.map Grid.ofRows
private theorem box27121_13_gram26_run0_eq : (box27121_13_gram22_right.bind (run row27121Orientation.signs 32 0x214021304210321042972187829671a4a132928142318640713021308296a27382738073604232708640a14073a842979275a87384735273a0738073a0726072423132707320)) = box27121_13_gram26_run0 := by decide +kernel

private def box27121_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_gram26_run0.bind (run row27121Orientation.signs 3 0x214021304210))).map Grid.toRows)
private def box27121_13_gram26_run32 : Option (Grid 12) := box27121_13_gram26_run32Rows.map Grid.ofRows
private theorem box27121_13_gram26_run32_eq : (box27121_13_gram26_run0.bind (run row27121Orientation.signs 3 0x214021304210)) = box27121_13_gram26_run32 := by decide +kernel

private theorem box27121_13_gram26_run : box27121_13_gram22_right.bind (run row27121Orientation.signs 35 0x214021304210321042972187829671a4a132928142318640713021308296a27382738073604232708640a14073a842979275a87384735273a0738073a0726072423132707320) = box27121_13_gram26_run32 :=
  run_from_eq row27121Orientation.signs 32 3 0x214021304210321042972187829671a4a132928142318640713021308296a27382738073604232708640a14073a842979275a87384735273a0738073a0726072423132707320 box27121_13_gram26_run0_eq (box27121_13_gram26_run32_eq)

def box27121_13_gram26 : Tree 12 := .close 35 0x214021304210321042972187829671a4a132928142318640713021308296a27382738073604232708640a14073a842979275a87384735273a0738073a0726072423132707320
private theorem box27121_13_gram26_checked : box27121_13_gram26.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_gram22_right = true :=
  Tree.checkToFrom_close_eq box27121_13_gram26_run (by decide +kernel)

def box27121_13_gram22 : Tree 12 := .split 2 0x84a74297 0 7 (140927389046406) box27121_13_gram23 box27121_13_gram26
private theorem box27121_13_gram22_checked : box27121_13_gram22.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box27121_13_gram22_run box27121_13_gram22_left_eq box27121_13_gram22_right_eq box27121_13_gram23_checked box27121_13_gram26_checked

def box27121_13_gram18 : Tree 12 := .split 0 0x0 4 7 (-170052153092318) box27121_13_gram19 box27121_13_gram22
private theorem box27121_13_gram18_checked : box27121_13_gram18.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box27121_13_gram18_run box27121_13_gram18_left_eq box27121_13_gram18_right_eq box27121_13_gram19_checked box27121_13_gram22_checked

private def box27121_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_gram17_right.bind (run row27121Orientation.signs 6 0x732073a832a7a873a2737320))).map Grid.toRows)
private def box27121_13_gram27_run0 : Option (Grid 12) := box27121_13_gram27_run0Rows.map Grid.ofRows
private theorem box27121_13_gram27_run0_eq : (box27121_13_gram17_right.bind (run row27121Orientation.signs 6 0x732073a832a7a873a2737320)) = box27121_13_gram27_run0 := by decide +kernel

private theorem box27121_13_gram27_run : box27121_13_gram17_right.bind (run row27121Orientation.signs 6 0x732073a832a7a873a2737320) = box27121_13_gram27_run0 :=
  box27121_13_gram27_run0_eq

def box27121_13_gram27 : Tree 12 := .close 6 0x732073a832a7a873a2737320
private theorem box27121_13_gram27_checked : box27121_13_gram27.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_gram17_right = true :=
  Tree.checkToFrom_close_eq box27121_13_gram27_run (by decide +kernel)

def box27121_13_gram17 : Tree 12 := .split 0 0x0 0 7 (163533639123862) box27121_13_gram18 box27121_13_gram27
private theorem box27121_13_gram17_checked : box27121_13_gram17.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_gram16_left = true :=
  Tree.checkToFrom_split_eq box27121_13_gram17_run box27121_13_gram17_left_eq box27121_13_gram17_right_eq box27121_13_gram18_checked box27121_13_gram27_checked

private def box27121_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27121_13_gram16_right.bind (run row27121Orientation.signs 19 0x403232414231214042302130321042a7a29792a621b4a64242a7a29792a6b1a5a695a195a974))).map Grid.toRows)
private def box27121_13_gram28_run0 : Option (Grid 12) := box27121_13_gram28_run0Rows.map Grid.ofRows
private theorem box27121_13_gram28_run0_eq : (box27121_13_gram16_right.bind (run row27121Orientation.signs 19 0x403232414231214042302130321042a7a29792a621b4a64242a7a29792a6b1a5a695a195a974)) = box27121_13_gram28_run0 := by decide +kernel

private theorem box27121_13_gram28_run : box27121_13_gram16_right.bind (run row27121Orientation.signs 19 0x403232414231214042302130321042a7a29792a621b4a64242a7a29792a6b1a5a695a195a974) = box27121_13_gram28_run0 :=
  box27121_13_gram28_run0_eq

def box27121_13_gram28 : Tree 12 := .close 19 0x403232414231214042302130321042a7a29792a621b4a64242a7a29792a6b1a5a695a195a974
private theorem box27121_13_gram28_checked : box27121_13_gram28.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_gram16_right = true :=
  Tree.checkToFrom_close_eq box27121_13_gram28_run (by decide +kernel)

def box27121_13_gram16 : Tree 12 := .split 11 0xb5732130b7a8b3a873a8a873327073a8a87373a87320 4 7 (-131144320349063) box27121_13_gram17 box27121_13_gram28
private theorem box27121_13_gram16_checked : box27121_13_gram16.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box27121_13_gram16_run box27121_13_gram16_left_eq box27121_13_gram16_right_eq box27121_13_gram17_checked box27121_13_gram28_checked

def box27121_13_gram0 : Tree 12 := .split 14 0xb7a2a2b742b674959275a9b4b16484a354a3b043a043908190418230 0 7 (118321138968950) box27121_13_gram1 box27121_13_gram16
private theorem box27121_13_gram0_checked : box27121_13_gram0.checkToFrom row27121Orientation.signs (fun _ => false) box27121_13_start = true :=
  Tree.checkToFrom_split_eq box27121_13_gram0_run box27121_13_gram0_left_eq box27121_13_gram0_right_eq box27121_13_gram1_checked box27121_13_gram16_checked

def box27121_13 : CoherenceTree 12 := .box box27121_13_gram0

theorem box27121_13_checked : box27121_13.withAngles row27121Pattern row27121Orientation.signs row27121Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27121Pattern) (s := row27121Orientation.signs) (cuts := row27121Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box27121_13_gram0)
    box27121_13_start_eq box27121_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
