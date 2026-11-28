module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box11.Bounds

/-! # Gram checks for row 17156 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17156_11_gram2_run : box17156_11_gram1_left.bind (run row17156Orientation.signs 0 0x0) = box17156_11_gram1_left :=
  run_from_zero row17156Orientation.signs 0 box17156_11_gram1_left

private def box17156_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram1_left 0 0 1 6 (-163571857746971) false).map Grid.toRows)
private def box17156_11_gram2_left : Option (Grid 12) := box17156_11_gram2_leftRows.map Grid.ofRows
private theorem box17156_11_gram2_left_eq : splitChild? row17156Orientation.signs box17156_11_gram1_left 0 0 1 6 (-163571857746971) false = box17156_11_gram2_left := by decide +kernel

private def box17156_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram1_left 0 0 1 6 (-163571857746971) true).map Grid.toRows)
private def box17156_11_gram2_right : Option (Grid 12) := box17156_11_gram2_rightRows.map Grid.ofRows
private theorem box17156_11_gram2_right_eq : splitChild? row17156Orientation.signs box17156_11_gram1_left 0 0 1 6 (-163571857746971) true = box17156_11_gram2_right := by decide +kernel

private def box17156_11_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram2_left.bind (run row17156Orientation.signs 1 0x9160))).map Grid.toRows)
private def box17156_11_gram3_run0 : Option (Grid 12) := box17156_11_gram3_run0Rows.map Grid.ofRows
private theorem box17156_11_gram3_run0_eq : (box17156_11_gram2_left.bind (run row17156Orientation.signs 1 0x9160)) = box17156_11_gram3_run0 := by decide +kernel

private theorem box17156_11_gram3_run : box17156_11_gram2_left.bind (run row17156Orientation.signs 1 0x9160) = box17156_11_gram3_run0 :=
  box17156_11_gram3_run0_eq

private def box17156_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram3_run0 0 0 1 6 (-185896485884339) false).map Grid.toRows)
private def box17156_11_gram3_left : Option (Grid 12) := box17156_11_gram3_leftRows.map Grid.ofRows
private theorem box17156_11_gram3_left_eq : splitChild? row17156Orientation.signs box17156_11_gram3_run0 0 0 1 6 (-185896485884339) false = box17156_11_gram3_left := by decide +kernel

private def box17156_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram3_run0 0 0 1 6 (-185896485884339) true).map Grid.toRows)
private def box17156_11_gram3_right : Option (Grid 12) := box17156_11_gram3_rightRows.map Grid.ofRows
private theorem box17156_11_gram3_right_eq : splitChild? row17156Orientation.signs box17156_11_gram3_run0 0 0 1 6 (-185896485884339) true = box17156_11_gram3_right := by decide +kernel

private def box17156_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram3_left.bind (run row17156Orientation.signs 1 0x6210))).map Grid.toRows)
private def box17156_11_gram4_run0 : Option (Grid 12) := box17156_11_gram4_run0Rows.map Grid.ofRows
private theorem box17156_11_gram4_run0_eq : (box17156_11_gram3_left.bind (run row17156Orientation.signs 1 0x6210)) = box17156_11_gram4_run0 := by decide +kernel

private theorem box17156_11_gram4_run : box17156_11_gram3_left.bind (run row17156Orientation.signs 1 0x6210) = box17156_11_gram4_run0 :=
  box17156_11_gram4_run0_eq

def box17156_11_gram4 : Tree 12 := .close 1 0x6210
private theorem box17156_11_gram4_checked : box17156_11_gram4.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box17156_11_gram4_run (by decide +kernel)

private theorem box17156_11_gram5_run : box17156_11_gram3_right.bind (run row17156Orientation.signs 0 0x0) = box17156_11_gram3_right :=
  run_from_zero row17156Orientation.signs 0 box17156_11_gram3_right

private def box17156_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram3_right 0 0 1 2 (46550968370943) false).map Grid.toRows)
private def box17156_11_gram5_left : Option (Grid 12) := box17156_11_gram5_leftRows.map Grid.ofRows
private theorem box17156_11_gram5_left_eq : splitChild? row17156Orientation.signs box17156_11_gram3_right 0 0 1 2 (46550968370943) false = box17156_11_gram5_left := by decide +kernel

private def box17156_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram3_right 0 0 1 2 (46550968370943) true).map Grid.toRows)
private def box17156_11_gram5_right : Option (Grid 12) := box17156_11_gram5_rightRows.map Grid.ofRows
private theorem box17156_11_gram5_right_eq : splitChild? row17156Orientation.signs box17156_11_gram3_right 0 0 1 2 (46550968370943) true = box17156_11_gram5_right := by decide +kernel

private theorem box17156_11_gram6_run : box17156_11_gram5_left.bind (run row17156Orientation.signs 0 0x0) = box17156_11_gram5_left :=
  run_from_zero row17156Orientation.signs 0 box17156_11_gram5_left

private def box17156_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram5_left 0 0 1 6 (-174734171815655) false).map Grid.toRows)
private def box17156_11_gram6_left : Option (Grid 12) := box17156_11_gram6_leftRows.map Grid.ofRows
private theorem box17156_11_gram6_left_eq : splitChild? row17156Orientation.signs box17156_11_gram5_left 0 0 1 6 (-174734171815655) false = box17156_11_gram6_left := by decide +kernel

private def box17156_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram5_left 0 0 1 6 (-174734171815655) true).map Grid.toRows)
private def box17156_11_gram6_right : Option (Grid 12) := box17156_11_gram6_rightRows.map Grid.ofRows
private theorem box17156_11_gram6_right_eq : splitChild? row17156Orientation.signs box17156_11_gram5_left 0 0 1 6 (-174734171815655) true = box17156_11_gram6_right := by decide +kernel

private def box17156_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram6_left.bind (run row17156Orientation.signs 1 0x6210))).map Grid.toRows)
private def box17156_11_gram7_run0 : Option (Grid 12) := box17156_11_gram7_run0Rows.map Grid.ofRows
private theorem box17156_11_gram7_run0_eq : (box17156_11_gram6_left.bind (run row17156Orientation.signs 1 0x6210)) = box17156_11_gram7_run0 := by decide +kernel

private theorem box17156_11_gram7_run : box17156_11_gram6_left.bind (run row17156Orientation.signs 1 0x6210) = box17156_11_gram7_run0 :=
  box17156_11_gram7_run0_eq

def box17156_11_gram7 : Tree 12 := .close 1 0x6210
private theorem box17156_11_gram7_checked : box17156_11_gram7.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram6_left = true :=
  Tree.checkToFrom_close_eq box17156_11_gram7_run (by decide +kernel)

private def box17156_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram6_right.bind (run row17156Orientation.signs 4 0x7164749671629461))).map Grid.toRows)
private def box17156_11_gram8_run0 : Option (Grid 12) := box17156_11_gram8_run0Rows.map Grid.ofRows
private theorem box17156_11_gram8_run0_eq : (box17156_11_gram6_right.bind (run row17156Orientation.signs 4 0x7164749671629461)) = box17156_11_gram8_run0 := by decide +kernel

private theorem box17156_11_gram8_run : box17156_11_gram6_right.bind (run row17156Orientation.signs 4 0x7164749671629461) = box17156_11_gram8_run0 :=
  box17156_11_gram8_run0_eq

private def box17156_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram8_run0 0 0 1 2 (36023469388020) false).map Grid.toRows)
private def box17156_11_gram8_left : Option (Grid 12) := box17156_11_gram8_leftRows.map Grid.ofRows
private theorem box17156_11_gram8_left_eq : splitChild? row17156Orientation.signs box17156_11_gram8_run0 0 0 1 2 (36023469388020) false = box17156_11_gram8_left := by decide +kernel

private def box17156_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram8_run0 0 0 1 2 (36023469388020) true).map Grid.toRows)
private def box17156_11_gram8_right : Option (Grid 12) := box17156_11_gram8_rightRows.map Grid.ofRows
private theorem box17156_11_gram8_right_eq : splitChild? row17156Orientation.signs box17156_11_gram8_run0 0 0 1 2 (36023469388020) true = box17156_11_gram8_right := by decide +kernel

private def box17156_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram8_left.bind (run row17156Orientation.signs 32 0x21b3b283b15282a1a271b3a882a751975187b2a47164a142ba3287a1a2717421a321b3a8b2a47164ba43b243a142a2717421a321432174a6a6727162a1425142a27142613210))).map Grid.toRows)
private def box17156_11_gram9_run0 : Option (Grid 12) := box17156_11_gram9_run0Rows.map Grid.ofRows
private theorem box17156_11_gram9_run0_eq : (box17156_11_gram8_left.bind (run row17156Orientation.signs 32 0x21b3b283b15282a1a271b3a882a751975187b2a47164a142ba3287a1a2717421a321b3a8b2a47164ba43b243a142a2717421a321432174a6a6727162a1425142a27142613210)) = box17156_11_gram9_run0 := by decide +kernel

private def box17156_11_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram9_run0.bind (run row17156Orientation.signs 3 0x21b3b283b152))).map Grid.toRows)
private def box17156_11_gram9_run32 : Option (Grid 12) := box17156_11_gram9_run32Rows.map Grid.ofRows
private theorem box17156_11_gram9_run32_eq : (box17156_11_gram9_run0.bind (run row17156Orientation.signs 3 0x21b3b283b152)) = box17156_11_gram9_run32 := by decide +kernel

private theorem box17156_11_gram9_run : box17156_11_gram8_left.bind (run row17156Orientation.signs 35 0x21b3b283b15282a1a271b3a882a751975187b2a47164a142ba3287a1a2717421a321b3a8b2a47164ba43b243a142a2717421a321432174a6a6727162a1425142a27142613210) = box17156_11_gram9_run32 :=
  run_from_eq row17156Orientation.signs 32 3 0x21b3b283b15282a1a271b3a882a751975187b2a47164a142ba3287a1a2717421a321b3a8b2a47164ba43b243a142a2717421a321432174a6a6727162a1425142a27142613210 box17156_11_gram9_run0_eq (box17156_11_gram9_run32_eq)

def box17156_11_gram9 : Tree 12 := .close 35 0x21b3b283b15282a1a271b3a882a751975187b2a47164a142ba3287a1a2717421a321b3a8b2a47164ba43b243a142a2717421a321432174a6a6727162a1425142a27142613210
private theorem box17156_11_gram9_checked : box17156_11_gram9.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram8_left = true :=
  Tree.checkToFrom_close_eq box17156_11_gram9_run (by decide +kernel)

private def box17156_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram8_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_11_gram10_run0 : Option (Grid 12) := box17156_11_gram10_run0Rows.map Grid.ofRows
private theorem box17156_11_gram10_run0_eq : (box17156_11_gram8_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_11_gram10_run0 := by decide +kernel

private theorem box17156_11_gram10_run : box17156_11_gram8_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_11_gram10_run0 :=
  box17156_11_gram10_run0_eq

def box17156_11_gram10 : Tree 12 := .close 1 0x6021
private theorem box17156_11_gram10_checked : box17156_11_gram10.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram8_right = true :=
  Tree.checkToFrom_close_eq box17156_11_gram10_run (by decide +kernel)

def box17156_11_gram8 : Tree 12 := .split 4 0x7164749671629461 1 2 (36023469388020) box17156_11_gram9 box17156_11_gram10
private theorem box17156_11_gram8_checked : box17156_11_gram8.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box17156_11_gram8_run box17156_11_gram8_left_eq box17156_11_gram8_right_eq box17156_11_gram9_checked box17156_11_gram10_checked

def box17156_11_gram6 : Tree 12 := .split 0 0x0 1 6 (-174734171815655) box17156_11_gram7 box17156_11_gram8
private theorem box17156_11_gram6_checked : box17156_11_gram6.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box17156_11_gram6_run box17156_11_gram6_left_eq box17156_11_gram6_right_eq box17156_11_gram7_checked box17156_11_gram8_checked

private def box17156_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram5_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_11_gram11_run0 : Option (Grid 12) := box17156_11_gram11_run0Rows.map Grid.ofRows
private theorem box17156_11_gram11_run0_eq : (box17156_11_gram5_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_11_gram11_run0 := by decide +kernel

private theorem box17156_11_gram11_run : box17156_11_gram5_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_11_gram11_run0 :=
  box17156_11_gram11_run0_eq

def box17156_11_gram11 : Tree 12 := .close 1 0x6021
private theorem box17156_11_gram11_checked : box17156_11_gram11.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram5_right = true :=
  Tree.checkToFrom_close_eq box17156_11_gram11_run (by decide +kernel)

def box17156_11_gram5 : Tree 12 := .split 0 0x0 1 2 (46550968370943) box17156_11_gram6 box17156_11_gram11
private theorem box17156_11_gram5_checked : box17156_11_gram5.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box17156_11_gram5_run box17156_11_gram5_left_eq box17156_11_gram5_right_eq box17156_11_gram6_checked box17156_11_gram11_checked

def box17156_11_gram3 : Tree 12 := .split 1 0x9160 1 6 (-185896485884339) box17156_11_gram4 box17156_11_gram5
private theorem box17156_11_gram3_checked : box17156_11_gram3.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box17156_11_gram3_run box17156_11_gram3_left_eq box17156_11_gram3_right_eq box17156_11_gram4_checked box17156_11_gram5_checked

private theorem box17156_11_gram12_run : box17156_11_gram2_right.bind (run row17156Orientation.signs 0 0x0) = box17156_11_gram2_right :=
  run_from_zero row17156Orientation.signs 0 box17156_11_gram2_right

private def box17156_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram2_right 0 0 1 2 (51311846695471) false).map Grid.toRows)
private def box17156_11_gram12_left : Option (Grid 12) := box17156_11_gram12_leftRows.map Grid.ofRows
private theorem box17156_11_gram12_left_eq : splitChild? row17156Orientation.signs box17156_11_gram2_right 0 0 1 2 (51311846695471) false = box17156_11_gram12_left := by decide +kernel

private def box17156_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram2_right 0 0 1 2 (51311846695471) true).map Grid.toRows)
private def box17156_11_gram12_right : Option (Grid 12) := box17156_11_gram12_rightRows.map Grid.ofRows
private theorem box17156_11_gram12_right_eq : splitChild? row17156Orientation.signs box17156_11_gram2_right 0 0 1 2 (51311846695471) true = box17156_11_gram12_right := by decide +kernel

private theorem box17156_11_gram13_run : box17156_11_gram12_left.bind (run row17156Orientation.signs 0 0x0) = box17156_11_gram12_left :=
  run_from_zero row17156Orientation.signs 0 box17156_11_gram12_left

private def box17156_11_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram12_left 0 0 1 6 (-141247229609603) false).map Grid.toRows)
private def box17156_11_gram13_left : Option (Grid 12) := box17156_11_gram13_leftRows.map Grid.ofRows
private theorem box17156_11_gram13_left_eq : splitChild? row17156Orientation.signs box17156_11_gram12_left 0 0 1 6 (-141247229609603) false = box17156_11_gram13_left := by decide +kernel

private def box17156_11_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram12_left 0 0 1 6 (-141247229609603) true).map Grid.toRows)
private def box17156_11_gram13_right : Option (Grid 12) := box17156_11_gram13_rightRows.map Grid.ofRows
private theorem box17156_11_gram13_right_eq : splitChild? row17156Orientation.signs box17156_11_gram12_left 0 0 1 6 (-141247229609603) true = box17156_11_gram13_right := by decide +kernel

private theorem box17156_11_gram14_run : box17156_11_gram13_left.bind (run row17156Orientation.signs 0 0x0) = box17156_11_gram13_left :=
  run_from_zero row17156Orientation.signs 0 box17156_11_gram13_left

private def box17156_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram13_left 0 0 1 2 (38403908550284) false).map Grid.toRows)
private def box17156_11_gram14_left : Option (Grid 12) := box17156_11_gram14_leftRows.map Grid.ofRows
private theorem box17156_11_gram14_left_eq : splitChild? row17156Orientation.signs box17156_11_gram13_left 0 0 1 2 (38403908550284) false = box17156_11_gram14_left := by decide +kernel

private def box17156_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram13_left 0 0 1 2 (38403908550284) true).map Grid.toRows)
private def box17156_11_gram14_right : Option (Grid 12) := box17156_11_gram14_rightRows.map Grid.ofRows
private theorem box17156_11_gram14_right_eq : splitChild? row17156Orientation.signs box17156_11_gram13_left 0 0 1 2 (38403908550284) true = box17156_11_gram14_right := by decide +kernel

private def box17156_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram14_left.bind (run row17156Orientation.signs 5 0x94607162513240213210))).map Grid.toRows)
private def box17156_11_gram15_run0 : Option (Grid 12) := box17156_11_gram15_run0Rows.map Grid.ofRows
private theorem box17156_11_gram15_run0_eq : (box17156_11_gram14_left.bind (run row17156Orientation.signs 5 0x94607162513240213210)) = box17156_11_gram15_run0 := by decide +kernel

private theorem box17156_11_gram15_run : box17156_11_gram14_left.bind (run row17156Orientation.signs 5 0x94607162513240213210) = box17156_11_gram15_run0 :=
  box17156_11_gram15_run0_eq

private def box17156_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram15_run0 0 0 1 6 (-152409543678287) false).map Grid.toRows)
private def box17156_11_gram15_left : Option (Grid 12) := box17156_11_gram15_leftRows.map Grid.ofRows
private theorem box17156_11_gram15_left_eq : splitChild? row17156Orientation.signs box17156_11_gram15_run0 0 0 1 6 (-152409543678287) false = box17156_11_gram15_left := by decide +kernel

private def box17156_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram15_run0 0 0 1 6 (-152409543678287) true).map Grid.toRows)
private def box17156_11_gram15_right : Option (Grid 12) := box17156_11_gram15_rightRows.map Grid.ofRows
private theorem box17156_11_gram15_right_eq : splitChild? row17156Orientation.signs box17156_11_gram15_run0 0 0 1 6 (-152409543678287) true = box17156_11_gram15_right := by decide +kernel

private def box17156_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram15_left.bind (run row17156Orientation.signs 5 0x71647496946191647162))).map Grid.toRows)
private def box17156_11_gram16_run0 : Option (Grid 12) := box17156_11_gram16_run0Rows.map Grid.ofRows
private theorem box17156_11_gram16_run0_eq : (box17156_11_gram15_left.bind (run row17156Orientation.signs 5 0x71647496946191647162)) = box17156_11_gram16_run0 := by decide +kernel

private theorem box17156_11_gram16_run : box17156_11_gram15_left.bind (run row17156Orientation.signs 5 0x71647496946191647162) = box17156_11_gram16_run0 :=
  box17156_11_gram16_run0_eq

private def box17156_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram16_run0 0 0 1 2 (31949939477691) false).map Grid.toRows)
private def box17156_11_gram16_left : Option (Grid 12) := box17156_11_gram16_leftRows.map Grid.ofRows
private theorem box17156_11_gram16_left_eq : splitChild? row17156Orientation.signs box17156_11_gram16_run0 0 0 1 2 (31949939477691) false = box17156_11_gram16_left := by decide +kernel

private def box17156_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram16_run0 0 0 1 2 (31949939477691) true).map Grid.toRows)
private def box17156_11_gram16_right : Option (Grid 12) := box17156_11_gram16_rightRows.map Grid.ofRows
private theorem box17156_11_gram16_right_eq : splitChild? row17156Orientation.signs box17156_11_gram16_run0 0 0 1 2 (31949939477691) true = box17156_11_gram16_right := by decide +kernel

private def box17156_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram16_left.bind (run row17156Orientation.signs 17 0xa172a28182a7a14287a1a27171647421716474929461923191649460402182103210))).map Grid.toRows)
private def box17156_11_gram17_run0 : Option (Grid 12) := box17156_11_gram17_run0Rows.map Grid.ofRows
private theorem box17156_11_gram17_run0_eq : (box17156_11_gram16_left.bind (run row17156Orientation.signs 17 0xa172a28182a7a14287a1a27171647421716474929461923191649460402182103210)) = box17156_11_gram17_run0 := by decide +kernel

private theorem box17156_11_gram17_run : box17156_11_gram16_left.bind (run row17156Orientation.signs 17 0xa172a28182a7a14287a1a27171647421716474929461923191649460402182103210) = box17156_11_gram17_run0 :=
  box17156_11_gram17_run0_eq

def box17156_11_gram17 : Tree 12 := .close 17 0xa172a28182a7a14287a1a27171647421716474929461923191649460402182103210
private theorem box17156_11_gram17_checked : box17156_11_gram17.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box17156_11_gram17_run (by decide +kernel)

private def box17156_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram16_right.bind (run row17156Orientation.signs 32 0x815282a1a271825185b998b751b75187b1a6b9757164b78381a2a142b732b13287a1a27174217321b960b3a882b686a4b2a47164ba43b743a672a342a142a27174217321b02173647164b24371625142743263417321432182103210))).map Grid.toRows)
private def box17156_11_gram18_run0 : Option (Grid 12) := box17156_11_gram18_run0Rows.map Grid.ofRows
private theorem box17156_11_gram18_run0_eq : (box17156_11_gram16_right.bind (run row17156Orientation.signs 32 0x815282a1a271825185b998b751b75187b1a6b9757164b78381a2a142b732b13287a1a27174217321b960b3a882b686a4b2a47164ba43b743a672a342a142a27174217321b02173647164b24371625142743263417321432182103210)) = box17156_11_gram18_run0 := by decide +kernel

private def box17156_11_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram18_run0.bind (run row17156Orientation.signs 14 0x815282a1a271825185b998b751b75187b1a6b9757164b78381a2a142))).map Grid.toRows)
private def box17156_11_gram18_run32 : Option (Grid 12) := box17156_11_gram18_run32Rows.map Grid.ofRows
private theorem box17156_11_gram18_run32_eq : (box17156_11_gram18_run0.bind (run row17156Orientation.signs 14 0x815282a1a271825185b998b751b75187b1a6b9757164b78381a2a142)) = box17156_11_gram18_run32 := by decide +kernel

private theorem box17156_11_gram18_run : box17156_11_gram16_right.bind (run row17156Orientation.signs 46 0x815282a1a271825185b998b751b75187b1a6b9757164b78381a2a142b732b13287a1a27174217321b960b3a882b686a4b2a47164ba43b743a672a342a142a27174217321b02173647164b24371625142743263417321432182103210) = box17156_11_gram18_run32 :=
  run_from_eq row17156Orientation.signs 32 14 0x815282a1a271825185b998b751b75187b1a6b9757164b78381a2a142b732b13287a1a27174217321b960b3a882b686a4b2a47164ba43b743a672a342a142a27174217321b02173647164b24371625142743263417321432182103210 box17156_11_gram18_run0_eq (box17156_11_gram18_run32_eq)

def box17156_11_gram18 : Tree 12 := .close 46 0x815282a1a271825185b998b751b75187b1a6b9757164b78381a2a142b732b13287a1a27174217321b960b3a882b686a4b2a47164ba43b743a672a342a142a27174217321b02173647164b24371625142743263417321432182103210
private theorem box17156_11_gram18_checked : box17156_11_gram18.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box17156_11_gram18_run (by decide +kernel)

def box17156_11_gram16 : Tree 12 := .split 5 0x71647496946191647162 1 2 (31949939477691) box17156_11_gram17 box17156_11_gram18
private theorem box17156_11_gram16_checked : box17156_11_gram16.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram15_left = true :=
  Tree.checkToFrom_split_eq box17156_11_gram16_run box17156_11_gram16_left_eq box17156_11_gram16_right_eq box17156_11_gram17_checked box17156_11_gram18_checked

private def box17156_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram15_right.bind (run row17156Orientation.signs 30 0x82a7a14287a1a2717162716474a6a672a142a271716474a6a672a271716474a6a672a642a271716474969461a2769143a6424321a276a64251424261))).map Grid.toRows)
private def box17156_11_gram19_run0 : Option (Grid 12) := box17156_11_gram19_run0Rows.map Grid.ofRows
private theorem box17156_11_gram19_run0_eq : (box17156_11_gram15_right.bind (run row17156Orientation.signs 30 0x82a7a14287a1a2717162716474a6a672a142a271716474a6a672a271716474a6a672a642a271716474969461a2769143a6424321a276a64251424261)) = box17156_11_gram19_run0 := by decide +kernel

private theorem box17156_11_gram19_run : box17156_11_gram15_right.bind (run row17156Orientation.signs 30 0x82a7a14287a1a2717162716474a6a672a142a271716474a6a672a271716474a6a672a642a271716474969461a2769143a6424321a276a64251424261) = box17156_11_gram19_run0 :=
  box17156_11_gram19_run0_eq

private def box17156_11_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram19_run0 0 0 1 2 (31949939477691) false).map Grid.toRows)
private def box17156_11_gram19_left : Option (Grid 12) := box17156_11_gram19_leftRows.map Grid.ofRows
private theorem box17156_11_gram19_left_eq : splitChild? row17156Orientation.signs box17156_11_gram19_run0 0 0 1 2 (31949939477691) false = box17156_11_gram19_left := by decide +kernel

private def box17156_11_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram19_run0 0 0 1 2 (31949939477691) true).map Grid.toRows)
private def box17156_11_gram19_right : Option (Grid 12) := box17156_11_gram19_rightRows.map Grid.ofRows
private theorem box17156_11_gram19_right_eq : splitChild? row17156Orientation.signs box17156_11_gram19_run0 0 0 1 2 (31949939477691) true = box17156_11_gram19_right := by decide +kernel

private def box17156_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram19_left.bind (run row17156Orientation.signs 8 0xa1727162a142a281a271827142618210))).map Grid.toRows)
private def box17156_11_gram20_run0 : Option (Grid 12) := box17156_11_gram20_run0Rows.map Grid.ofRows
private theorem box17156_11_gram20_run0_eq : (box17156_11_gram19_left.bind (run row17156Orientation.signs 8 0xa1727162a142a281a271827142618210)) = box17156_11_gram20_run0 := by decide +kernel

private theorem box17156_11_gram20_run : box17156_11_gram19_left.bind (run row17156Orientation.signs 8 0xa1727162a142a281a271827142618210) = box17156_11_gram20_run0 :=
  box17156_11_gram20_run0_eq

def box17156_11_gram20 : Tree 12 := .close 8 0xa1727162a142a281a271827142618210
private theorem box17156_11_gram20_checked : box17156_11_gram20.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram19_left = true :=
  Tree.checkToFrom_close_eq box17156_11_gram20_run (by decide +kernel)

private def box17156_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram19_right.bind (run row17156Orientation.signs 9 0x82b5b2a4ba84b243843282a18571a2713210))).map Grid.toRows)
private def box17156_11_gram21_run0 : Option (Grid 12) := box17156_11_gram21_run0Rows.map Grid.ofRows
private theorem box17156_11_gram21_run0_eq : (box17156_11_gram19_right.bind (run row17156Orientation.signs 9 0x82b5b2a4ba84b243843282a18571a2713210)) = box17156_11_gram21_run0 := by decide +kernel

private theorem box17156_11_gram21_run : box17156_11_gram19_right.bind (run row17156Orientation.signs 9 0x82b5b2a4ba84b243843282a18571a2713210) = box17156_11_gram21_run0 :=
  box17156_11_gram21_run0_eq

def box17156_11_gram21 : Tree 12 := .close 9 0x82b5b2a4ba84b243843282a18571a2713210
private theorem box17156_11_gram21_checked : box17156_11_gram21.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram19_right = true :=
  Tree.checkToFrom_close_eq box17156_11_gram21_run (by decide +kernel)

def box17156_11_gram19 : Tree 12 := .split 30 0x82a7a14287a1a2717162716474a6a672a142a271716474a6a672a271716474a6a672a642a271716474969461a2769143a6424321a276a64251424261 1 2 (31949939477691) box17156_11_gram20 box17156_11_gram21
private theorem box17156_11_gram19_checked : box17156_11_gram19.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box17156_11_gram19_run box17156_11_gram19_left_eq box17156_11_gram19_right_eq box17156_11_gram20_checked box17156_11_gram21_checked

def box17156_11_gram15 : Tree 12 := .split 5 0x94607162513240213210 1 6 (-152409543678287) box17156_11_gram16 box17156_11_gram19
private theorem box17156_11_gram15_checked : box17156_11_gram15.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram14_left = true :=
  Tree.checkToFrom_split_eq box17156_11_gram15_run box17156_11_gram15_left_eq box17156_11_gram15_right_eq box17156_11_gram16_checked box17156_11_gram19_checked

private def box17156_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram14_right.bind (run row17156Orientation.signs 5 0x71625142513243213210))).map Grid.toRows)
private def box17156_11_gram22_run0 : Option (Grid 12) := box17156_11_gram22_run0Rows.map Grid.ofRows
private theorem box17156_11_gram22_run0_eq : (box17156_11_gram14_right.bind (run row17156Orientation.signs 5 0x71625142513243213210)) = box17156_11_gram22_run0 := by decide +kernel

private theorem box17156_11_gram22_run : box17156_11_gram14_right.bind (run row17156Orientation.signs 5 0x71625142513243213210) = box17156_11_gram22_run0 :=
  box17156_11_gram22_run0_eq

private def box17156_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram22_run0 0 0 1 6 (-152409543678287) false).map Grid.toRows)
private def box17156_11_gram22_left : Option (Grid 12) := box17156_11_gram22_leftRows.map Grid.ofRows
private theorem box17156_11_gram22_left_eq : splitChild? row17156Orientation.signs box17156_11_gram22_run0 0 0 1 6 (-152409543678287) false = box17156_11_gram22_left := by decide +kernel

private def box17156_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram22_run0 0 0 1 6 (-152409543678287) true).map Grid.toRows)
private def box17156_11_gram22_right : Option (Grid 12) := box17156_11_gram22_rightRows.map Grid.ofRows
private theorem box17156_11_gram22_right_eq : splitChild? row17156Orientation.signs box17156_11_gram22_run0 0 0 1 6 (-152409543678287) true = box17156_11_gram22_right := by decide +kernel

private def box17156_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram22_left.bind (run row17156Orientation.signs 24 0x32a882b5b2a4b25454b3ba328571a271a3215321b3a85187ba43a342a14287a1a271716474327321b243716254324261))).map Grid.toRows)
private def box17156_11_gram23_run0 : Option (Grid 12) := box17156_11_gram23_run0Rows.map Grid.ofRows
private theorem box17156_11_gram23_run0_eq : (box17156_11_gram22_left.bind (run row17156Orientation.signs 24 0x32a882b5b2a4b25454b3ba328571a271a3215321b3a85187ba43a342a14287a1a271716474327321b243716254324261)) = box17156_11_gram23_run0 := by decide +kernel

private theorem box17156_11_gram23_run : box17156_11_gram22_left.bind (run row17156Orientation.signs 24 0x32a882b5b2a4b25454b3ba328571a271a3215321b3a85187ba43a342a14287a1a271716474327321b243716254324261) = box17156_11_gram23_run0 :=
  box17156_11_gram23_run0_eq

def box17156_11_gram23 : Tree 12 := .close 24 0x32a882b5b2a4b25454b3ba328571a271a3215321b3a85187ba43a342a14287a1a271716474327321b243716254324261
private theorem box17156_11_gram23_checked : box17156_11_gram23.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box17156_11_gram23_run (by decide +kernel)

private def box17156_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram22_right.bind (run row17156Orientation.signs 6 0x716474327321716474327321))).map Grid.toRows)
private def box17156_11_gram24_run0 : Option (Grid 12) := box17156_11_gram24_run0Rows.map Grid.ofRows
private theorem box17156_11_gram24_run0_eq : (box17156_11_gram22_right.bind (run row17156Orientation.signs 6 0x716474327321716474327321)) = box17156_11_gram24_run0 := by decide +kernel

private theorem box17156_11_gram24_run : box17156_11_gram22_right.bind (run row17156Orientation.signs 6 0x716474327321716474327321) = box17156_11_gram24_run0 :=
  box17156_11_gram24_run0_eq

private def box17156_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram24_run0 0 0 1 2 (44857877622877) false).map Grid.toRows)
private def box17156_11_gram24_left : Option (Grid 12) := box17156_11_gram24_leftRows.map Grid.ofRows
private theorem box17156_11_gram24_left_eq : splitChild? row17156Orientation.signs box17156_11_gram24_run0 0 0 1 2 (44857877622877) false = box17156_11_gram24_left := by decide +kernel

private def box17156_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram24_run0 0 0 1 2 (44857877622877) true).map Grid.toRows)
private def box17156_11_gram24_right : Option (Grid 12) := box17156_11_gram24_rightRows.map Grid.ofRows
private theorem box17156_11_gram24_right_eq : splitChild? row17156Orientation.signs box17156_11_gram24_run0 0 0 1 2 (44857877622877) true = box17156_11_gram24_right := by decide +kernel

private def box17156_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram24_left.bind (run row17156Orientation.signs 20 0x82b5b28382a18571a271b3a88273ba437162a342a14287a1a271732173647164b243634174213210))).map Grid.toRows)
private def box17156_11_gram25_run0 : Option (Grid 12) := box17156_11_gram25_run0Rows.map Grid.ofRows
private theorem box17156_11_gram25_run0_eq : (box17156_11_gram24_left.bind (run row17156Orientation.signs 20 0x82b5b28382a18571a271b3a88273ba437162a342a14287a1a271732173647164b243634174213210)) = box17156_11_gram25_run0 := by decide +kernel

private theorem box17156_11_gram25_run : box17156_11_gram24_left.bind (run row17156Orientation.signs 20 0x82b5b28382a18571a271b3a88273ba437162a342a14287a1a271732173647164b243634174213210) = box17156_11_gram25_run0 :=
  box17156_11_gram25_run0_eq

def box17156_11_gram25 : Tree 12 := .close 20 0x82b5b28382a18571a271b3a88273ba437162a342a14287a1a271732173647164b243634174213210
private theorem box17156_11_gram25_checked : box17156_11_gram25.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram24_left = true :=
  Tree.checkToFrom_close_eq box17156_11_gram25_run (by decide +kernel)

private def box17156_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram24_right.bind (run row17156Orientation.signs 17 0x32a882b5b2a48571ba61a672a342b13287a1a2717164b24371627432732143213210))).map Grid.toRows)
private def box17156_11_gram26_run0 : Option (Grid 12) := box17156_11_gram26_run0Rows.map Grid.ofRows
private theorem box17156_11_gram26_run0_eq : (box17156_11_gram24_right.bind (run row17156Orientation.signs 17 0x32a882b5b2a48571ba61a672a342b13287a1a2717164b24371627432732143213210)) = box17156_11_gram26_run0 := by decide +kernel

private theorem box17156_11_gram26_run : box17156_11_gram24_right.bind (run row17156Orientation.signs 17 0x32a882b5b2a48571ba61a672a342b13287a1a2717164b24371627432732143213210) = box17156_11_gram26_run0 :=
  box17156_11_gram26_run0_eq

def box17156_11_gram26 : Tree 12 := .close 17 0x32a882b5b2a48571ba61a672a342b13287a1a2717164b24371627432732143213210
private theorem box17156_11_gram26_checked : box17156_11_gram26.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram24_right = true :=
  Tree.checkToFrom_close_eq box17156_11_gram26_run (by decide +kernel)

def box17156_11_gram24 : Tree 12 := .split 6 0x716474327321716474327321 1 2 (44857877622877) box17156_11_gram25 box17156_11_gram26
private theorem box17156_11_gram24_checked : box17156_11_gram24.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box17156_11_gram24_run box17156_11_gram24_left_eq box17156_11_gram24_right_eq box17156_11_gram25_checked box17156_11_gram26_checked

def box17156_11_gram22 : Tree 12 := .split 5 0x71625142513243213210 1 6 (-152409543678287) box17156_11_gram23 box17156_11_gram24
private theorem box17156_11_gram22_checked : box17156_11_gram22.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box17156_11_gram22_run box17156_11_gram22_left_eq box17156_11_gram22_right_eq box17156_11_gram23_checked box17156_11_gram24_checked

def box17156_11_gram14 : Tree 12 := .split 0 0x0 1 2 (38403908550284) box17156_11_gram15 box17156_11_gram22
private theorem box17156_11_gram14_checked : box17156_11_gram14.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram13_left = true :=
  Tree.checkToFrom_split_eq box17156_11_gram14_run box17156_11_gram14_left_eq box17156_11_gram14_right_eq box17156_11_gram15_checked box17156_11_gram22_checked

private theorem box17156_11_gram27_run : box17156_11_gram13_right.bind (run row17156Orientation.signs 0 0x0) = box17156_11_gram13_right :=
  run_from_zero row17156Orientation.signs 0 box17156_11_gram13_right

private def box17156_11_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram13_right 0 0 1 2 (38403908550284) false).map Grid.toRows)
private def box17156_11_gram27_left : Option (Grid 12) := box17156_11_gram27_leftRows.map Grid.ofRows
private theorem box17156_11_gram27_left_eq : splitChild? row17156Orientation.signs box17156_11_gram13_right 0 0 1 2 (38403908550284) false = box17156_11_gram27_left := by decide +kernel

private def box17156_11_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram13_right 0 0 1 2 (38403908550284) true).map Grid.toRows)
private def box17156_11_gram27_right : Option (Grid 12) := box17156_11_gram27_rightRows.map Grid.ofRows
private theorem box17156_11_gram27_right_eq : splitChild? row17156Orientation.signs box17156_11_gram13_right 0 0 1 2 (38403908550284) true = box17156_11_gram27_right := by decide +kernel

private def box17156_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram27_left.bind (run row17156Orientation.signs 5 0x91439460432140213210))).map Grid.toRows)
private def box17156_11_gram28_run0 : Option (Grid 12) := box17156_11_gram28_run0Rows.map Grid.ofRows
private theorem box17156_11_gram28_run0_eq : (box17156_11_gram27_left.bind (run row17156Orientation.signs 5 0x91439460432140213210)) = box17156_11_gram28_run0 := by decide +kernel

private theorem box17156_11_gram28_run : box17156_11_gram27_left.bind (run row17156Orientation.signs 5 0x91439460432140213210) = box17156_11_gram28_run0 :=
  box17156_11_gram28_run0_eq

private def box17156_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram28_run0 0 0 1 6 (-130084915540919) false).map Grid.toRows)
private def box17156_11_gram28_left : Option (Grid 12) := box17156_11_gram28_leftRows.map Grid.ofRows
private theorem box17156_11_gram28_left_eq : splitChild? row17156Orientation.signs box17156_11_gram28_run0 0 0 1 6 (-130084915540919) false = box17156_11_gram28_left := by decide +kernel

private def box17156_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram28_run0 0 0 1 6 (-130084915540919) true).map Grid.toRows)
private def box17156_11_gram28_right : Option (Grid 12) := box17156_11_gram28_rightRows.map Grid.ofRows
private theorem box17156_11_gram28_right_eq : splitChild? row17156Orientation.signs box17156_11_gram28_run0 0 0 1 6 (-130084915540919) true = box17156_11_gram28_right := by decide +kernel

private def box17156_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram28_left.bind (run row17156Orientation.signs 31 0xa672a2818271a261a62182a7a27682b5b2a4a164ba43a672a342a14287a1a6718571a27151979172716292317164b2439143432174967462514294614261))).map Grid.toRows)
private def box17156_11_gram29_run0 : Option (Grid 12) := box17156_11_gram29_run0Rows.map Grid.ofRows
private theorem box17156_11_gram29_run0_eq : (box17156_11_gram28_left.bind (run row17156Orientation.signs 31 0xa672a2818271a261a62182a7a27682b5b2a4a164ba43a672a342a14287a1a6718571a27151979172716292317164b2439143432174967462514294614261)) = box17156_11_gram29_run0 := by decide +kernel

private theorem box17156_11_gram29_run : box17156_11_gram28_left.bind (run row17156Orientation.signs 31 0xa672a2818271a261a62182a7a27682b5b2a4a164ba43a672a342a14287a1a6718571a27151979172716292317164b2439143432174967462514294614261) = box17156_11_gram29_run0 :=
  box17156_11_gram29_run0_eq

def box17156_11_gram29 : Tree 12 := .close 31 0xa672a2818271a261a62182a7a27682b5b2a4a164ba43a672a342a14287a1a6718571a27151979172716292317164b2439143432174967462514294614261
private theorem box17156_11_gram29_checked : box17156_11_gram29.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box17156_11_gram29_run (by decide +kernel)

private def box17156_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram28_right.bind (run row17156Orientation.signs 5 0x63424261326163416321))).map Grid.toRows)
private def box17156_11_gram30_run0 : Option (Grid 12) := box17156_11_gram30_run0Rows.map Grid.ofRows
private theorem box17156_11_gram30_run0_eq : (box17156_11_gram28_right.bind (run row17156Orientation.signs 5 0x63424261326163416321)) = box17156_11_gram30_run0 := by decide +kernel

private theorem box17156_11_gram30_run : box17156_11_gram28_right.bind (run row17156Orientation.signs 5 0x63424261326163416321) = box17156_11_gram30_run0 :=
  box17156_11_gram30_run0_eq

def box17156_11_gram30 : Tree 12 := .close 5 0x63424261326163416321
private theorem box17156_11_gram30_checked : box17156_11_gram30.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box17156_11_gram30_run (by decide +kernel)

def box17156_11_gram28 : Tree 12 := .split 5 0x91439460432140213210 1 6 (-130084915540919) box17156_11_gram29 box17156_11_gram30
private theorem box17156_11_gram28_checked : box17156_11_gram28.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram27_left = true :=
  Tree.checkToFrom_split_eq box17156_11_gram28_run box17156_11_gram28_left_eq box17156_11_gram28_right_eq box17156_11_gram29_checked box17156_11_gram30_checked

private def box17156_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram27_right.bind (run row17156Orientation.signs 7 0x7164743273625132634143213210))).map Grid.toRows)
private def box17156_11_gram31_run0 : Option (Grid 12) := box17156_11_gram31_run0Rows.map Grid.ofRows
private theorem box17156_11_gram31_run0_eq : (box17156_11_gram27_right.bind (run row17156Orientation.signs 7 0x7164743273625132634143213210)) = box17156_11_gram31_run0 := by decide +kernel

private theorem box17156_11_gram31_run : box17156_11_gram27_right.bind (run row17156Orientation.signs 7 0x7164743273625132634143213210) = box17156_11_gram31_run0 :=
  box17156_11_gram31_run0_eq

private def box17156_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram31_run0 0 0 1 6 (-130084915540919) false).map Grid.toRows)
private def box17156_11_gram31_left : Option (Grid 12) := box17156_11_gram31_leftRows.map Grid.ofRows
private theorem box17156_11_gram31_left_eq : splitChild? row17156Orientation.signs box17156_11_gram31_run0 0 0 1 6 (-130084915540919) false = box17156_11_gram31_left := by decide +kernel

private def box17156_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram31_run0 0 0 1 6 (-130084915540919) true).map Grid.toRows)
private def box17156_11_gram31_right : Option (Grid 12) := box17156_11_gram31_rightRows.map Grid.ofRows
private theorem box17156_11_gram31_right_eq : splitChild? row17156Orientation.signs box17156_11_gram31_run0 0 0 1 6 (-130084915540919) true = box17156_11_gram31_right := by decide +kernel

private def box17156_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram31_left.bind (run row17156Orientation.signs 32 0xa0727062a28160316321a021213032a8a27682b5b2a4a164a6728571a271ba61a621a3217120b1a6a1648273a6726372a142703287a1a671a27173217162b1327164b2437362743263414321736451424261))).map Grid.toRows)
private def box17156_11_gram32_run0 : Option (Grid 12) := box17156_11_gram32_run0Rows.map Grid.ofRows
private theorem box17156_11_gram32_run0_eq : (box17156_11_gram31_left.bind (run row17156Orientation.signs 32 0xa0727062a28160316321a021213032a8a27682b5b2a4a164a6728571a271ba61a621a3217120b1a6a1648273a6726372a142703287a1a671a27173217162b1327164b2437362743263414321736451424261)) = box17156_11_gram32_run0 := by decide +kernel

private def box17156_11_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram32_run0.bind (run row17156Orientation.signs 9 0xa0727062a28160316321a021213032a8a276))).map Grid.toRows)
private def box17156_11_gram32_run32 : Option (Grid 12) := box17156_11_gram32_run32Rows.map Grid.ofRows
private theorem box17156_11_gram32_run32_eq : (box17156_11_gram32_run0.bind (run row17156Orientation.signs 9 0xa0727062a28160316321a021213032a8a276)) = box17156_11_gram32_run32 := by decide +kernel

private theorem box17156_11_gram32_run : box17156_11_gram31_left.bind (run row17156Orientation.signs 41 0xa0727062a28160316321a021213032a8a27682b5b2a4a164a6728571a271ba61a621a3217120b1a6a1648273a6726372a142703287a1a671a27173217162b1327164b2437362743263414321736451424261) = box17156_11_gram32_run32 :=
  run_from_eq row17156Orientation.signs 32 9 0xa0727062a28160316321a021213032a8a27682b5b2a4a164a6728571a271ba61a621a3217120b1a6a1648273a6726372a142703287a1a671a27173217162b1327164b2437362743263414321736451424261 box17156_11_gram32_run0_eq (box17156_11_gram32_run32_eq)

def box17156_11_gram32 : Tree 12 := .close 41 0xa0727062a28160316321a021213032a8a27682b5b2a4a164a6728571a271ba61a621a3217120b1a6a1648273a6726372a142703287a1a671a27173217162b1327164b2437362743263414321736451424261
private theorem box17156_11_gram32_checked : box17156_11_gram32.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram31_left = true :=
  Tree.checkToFrom_close_eq box17156_11_gram32_run (by decide +kernel)

private def box17156_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram31_right.bind (run row17156Orientation.signs 25 0x21a8a27682b5b2a4ba43a672a342a142a6718571a27143217120519770938273b26342639163736271625142426132616321))).map Grid.toRows)
private def box17156_11_gram33_run0 : Option (Grid 12) := box17156_11_gram33_run0Rows.map Grid.ofRows
private theorem box17156_11_gram33_run0_eq : (box17156_11_gram31_right.bind (run row17156Orientation.signs 25 0x21a8a27682b5b2a4ba43a672a342a142a6718571a27143217120519770938273b26342639163736271625142426132616321)) = box17156_11_gram33_run0 := by decide +kernel

private theorem box17156_11_gram33_run : box17156_11_gram31_right.bind (run row17156Orientation.signs 25 0x21a8a27682b5b2a4ba43a672a342a142a6718571a27143217120519770938273b26342639163736271625142426132616321) = box17156_11_gram33_run0 :=
  box17156_11_gram33_run0_eq

def box17156_11_gram33 : Tree 12 := .close 25 0x21a8a27682b5b2a4ba43a672a342a142a6718571a27143217120519770938273b26342639163736271625142426132616321
private theorem box17156_11_gram33_checked : box17156_11_gram33.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram31_right = true :=
  Tree.checkToFrom_close_eq box17156_11_gram33_run (by decide +kernel)

def box17156_11_gram31 : Tree 12 := .split 7 0x7164743273625132634143213210 1 6 (-130084915540919) box17156_11_gram32 box17156_11_gram33
private theorem box17156_11_gram31_checked : box17156_11_gram31.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram27_right = true :=
  Tree.checkToFrom_split_eq box17156_11_gram31_run box17156_11_gram31_left_eq box17156_11_gram31_right_eq box17156_11_gram32_checked box17156_11_gram33_checked

def box17156_11_gram27 : Tree 12 := .split 0 0x0 1 2 (38403908550284) box17156_11_gram28 box17156_11_gram31
private theorem box17156_11_gram27_checked : box17156_11_gram27.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram13_right = true :=
  Tree.checkToFrom_split_eq box17156_11_gram27_run box17156_11_gram27_left_eq box17156_11_gram27_right_eq box17156_11_gram28_checked box17156_11_gram31_checked

def box17156_11_gram13 : Tree 12 := .split 0 0x0 1 6 (-141247229609603) box17156_11_gram14 box17156_11_gram27
private theorem box17156_11_gram13_checked : box17156_11_gram13.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram12_left = true :=
  Tree.checkToFrom_split_eq box17156_11_gram13_run box17156_11_gram13_left_eq box17156_11_gram13_right_eq box17156_11_gram14_checked box17156_11_gram27_checked

private def box17156_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram12_right.bind (run row17156Orientation.signs 1 0x5142))).map Grid.toRows)
private def box17156_11_gram34_run0 : Option (Grid 12) := box17156_11_gram34_run0Rows.map Grid.ofRows
private theorem box17156_11_gram34_run0_eq : (box17156_11_gram12_right.bind (run row17156Orientation.signs 1 0x5142)) = box17156_11_gram34_run0 := by decide +kernel

private theorem box17156_11_gram34_run : box17156_11_gram12_right.bind (run row17156Orientation.signs 1 0x5142) = box17156_11_gram34_run0 :=
  box17156_11_gram34_run0_eq

private def box17156_11_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram34_run0 0 0 1 6 (-141247229609603) false).map Grid.toRows)
private def box17156_11_gram34_left : Option (Grid 12) := box17156_11_gram34_leftRows.map Grid.ofRows
private theorem box17156_11_gram34_left_eq : splitChild? row17156Orientation.signs box17156_11_gram34_run0 0 0 1 6 (-141247229609603) false = box17156_11_gram34_left := by decide +kernel

private def box17156_11_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram34_run0 0 0 1 6 (-141247229609603) true).map Grid.toRows)
private def box17156_11_gram34_right : Option (Grid 12) := box17156_11_gram34_rightRows.map Grid.ofRows
private theorem box17156_11_gram34_right_eq : splitChild? row17156Orientation.signs box17156_11_gram34_run0 0 0 1 6 (-141247229609603) true = box17156_11_gram34_right := by decide +kernel

private def box17156_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram34_left.bind (run row17156Orientation.signs 1 0x7162))).map Grid.toRows)
private def box17156_11_gram35_run0 : Option (Grid 12) := box17156_11_gram35_run0Rows.map Grid.ofRows
private theorem box17156_11_gram35_run0_eq : (box17156_11_gram34_left.bind (run row17156Orientation.signs 1 0x7162)) = box17156_11_gram35_run0 := by decide +kernel

private theorem box17156_11_gram35_run : box17156_11_gram34_left.bind (run row17156Orientation.signs 1 0x7162) = box17156_11_gram35_run0 :=
  box17156_11_gram35_run0_eq

private def box17156_11_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram35_run0 0 0 1 2 (64219784840658) false).map Grid.toRows)
private def box17156_11_gram35_left : Option (Grid 12) := box17156_11_gram35_leftRows.map Grid.ofRows
private theorem box17156_11_gram35_left_eq : splitChild? row17156Orientation.signs box17156_11_gram35_run0 0 0 1 2 (64219784840658) false = box17156_11_gram35_left := by decide +kernel

private def box17156_11_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram35_run0 0 0 1 2 (64219784840658) true).map Grid.toRows)
private def box17156_11_gram35_right : Option (Grid 12) := box17156_11_gram35_rightRows.map Grid.ofRows
private theorem box17156_11_gram35_right_eq : splitChild? row17156Orientation.signs box17156_11_gram35_run0 0 0 1 2 (64219784840658) true = box17156_11_gram35_right := by decide +kernel

private def box17156_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram35_left.bind (run row17156Orientation.signs 32 0x51a7519751879164948384a243a2a38271828432813282a1a5b882b5b2a4ba3298718571a271b3a8b2a47164ba43a572a34287a1a27174217164b243716274325132a321732143213210))).map Grid.toRows)
private def box17156_11_gram36_run0 : Option (Grid 12) := box17156_11_gram36_run0Rows.map Grid.ofRows
private theorem box17156_11_gram36_run0_eq : (box17156_11_gram35_left.bind (run row17156Orientation.signs 32 0x51a7519751879164948384a243a2a38271828432813282a1a5b882b5b2a4ba3298718571a271b3a8b2a47164ba43a572a34287a1a27174217164b243716274325132a321732143213210)) = box17156_11_gram36_run0 := by decide +kernel

private def box17156_11_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram36_run0.bind (run row17156Orientation.signs 5 0x51a75197518791649483))).map Grid.toRows)
private def box17156_11_gram36_run32 : Option (Grid 12) := box17156_11_gram36_run32Rows.map Grid.ofRows
private theorem box17156_11_gram36_run32_eq : (box17156_11_gram36_run0.bind (run row17156Orientation.signs 5 0x51a75197518791649483)) = box17156_11_gram36_run32 := by decide +kernel

private theorem box17156_11_gram36_run : box17156_11_gram35_left.bind (run row17156Orientation.signs 37 0x51a7519751879164948384a243a2a38271828432813282a1a5b882b5b2a4ba3298718571a271b3a8b2a47164ba43a572a34287a1a27174217164b243716274325132a321732143213210) = box17156_11_gram36_run32 :=
  run_from_eq row17156Orientation.signs 32 5 0x51a7519751879164948384a243a2a38271828432813282a1a5b882b5b2a4ba3298718571a271b3a8b2a47164ba43a572a34287a1a27174217164b243716274325132a321732143213210 box17156_11_gram36_run0_eq (box17156_11_gram36_run32_eq)

def box17156_11_gram36 : Tree 12 := .close 37 0x51a7519751879164948384a243a2a38271828432813282a1a5b882b5b2a4ba3298718571a271b3a8b2a47164ba43a572a34287a1a27174217164b243716274325132a321732143213210
private theorem box17156_11_gram36_checked : box17156_11_gram36.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram35_left = true :=
  Tree.checkToFrom_close_eq box17156_11_gram36_run (by decide +kernel)

private def box17156_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram35_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_11_gram37_run0 : Option (Grid 12) := box17156_11_gram37_run0Rows.map Grid.ofRows
private theorem box17156_11_gram37_run0_eq : (box17156_11_gram35_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_11_gram37_run0 := by decide +kernel

private theorem box17156_11_gram37_run : box17156_11_gram35_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_11_gram37_run0 :=
  box17156_11_gram37_run0_eq

def box17156_11_gram37 : Tree 12 := .close 1 0x6021
private theorem box17156_11_gram37_checked : box17156_11_gram37.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram35_right = true :=
  Tree.checkToFrom_close_eq box17156_11_gram37_run (by decide +kernel)

def box17156_11_gram35 : Tree 12 := .split 1 0x7162 1 2 (64219784840658) box17156_11_gram36 box17156_11_gram37
private theorem box17156_11_gram35_checked : box17156_11_gram35.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram34_left = true :=
  Tree.checkToFrom_split_eq box17156_11_gram35_run box17156_11_gram35_left_eq box17156_11_gram35_right_eq box17156_11_gram36_checked box17156_11_gram37_checked

private theorem box17156_11_gram38_run : box17156_11_gram34_right.bind (run row17156Orientation.signs 0 0x0) = box17156_11_gram34_right :=
  run_from_zero row17156Orientation.signs 0 box17156_11_gram34_right

private def box17156_11_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram34_right 0 0 1 2 (64219784840658) false).map Grid.toRows)
private def box17156_11_gram38_left : Option (Grid 12) := box17156_11_gram38_leftRows.map Grid.ofRows
private theorem box17156_11_gram38_left_eq : splitChild? row17156Orientation.signs box17156_11_gram34_right 0 0 1 2 (64219784840658) false = box17156_11_gram38_left := by decide +kernel

private def box17156_11_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram34_right 0 0 1 2 (64219784840658) true).map Grid.toRows)
private def box17156_11_gram38_right : Option (Grid 12) := box17156_11_gram38_rightRows.map Grid.ofRows
private theorem box17156_11_gram38_right_eq : splitChild? row17156Orientation.signs box17156_11_gram34_right 0 0 1 2 (64219784840658) true = box17156_11_gram38_right := by decide +kernel

private def box17156_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram38_left.bind (run row17156Orientation.signs 8 0x9460b243513263414321402173203210))).map Grid.toRows)
private def box17156_11_gram39_run0 : Option (Grid 12) := box17156_11_gram39_run0Rows.map Grid.ofRows
private theorem box17156_11_gram39_run0_eq : (box17156_11_gram38_left.bind (run row17156Orientation.signs 8 0x9460b243513263414321402173203210)) = box17156_11_gram39_run0 := by decide +kernel

private theorem box17156_11_gram39_run : box17156_11_gram38_left.bind (run row17156Orientation.signs 8 0x9460b243513263414321402173203210) = box17156_11_gram39_run0 :=
  box17156_11_gram39_run0_eq

private def box17156_11_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram39_run0 0 0 1 6 (-130084915540919) false).map Grid.toRows)
private def box17156_11_gram39_left : Option (Grid 12) := box17156_11_gram39_leftRows.map Grid.ofRows
private theorem box17156_11_gram39_left_eq : splitChild? row17156Orientation.signs box17156_11_gram39_run0 0 0 1 6 (-130084915540919) false = box17156_11_gram39_left := by decide +kernel

private def box17156_11_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram39_run0 0 0 1 6 (-130084915540919) true).map Grid.toRows)
private def box17156_11_gram39_right : Option (Grid 12) := box17156_11_gram39_rightRows.map Grid.ofRows
private theorem box17156_11_gram39_right_eq : splitChild? row17156Orientation.signs box17156_11_gram39_run0 0 0 1 6 (-130084915540919) true = box17156_11_gram39_right := by decide +kernel

private def box17156_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram39_left.bind (run row17156Orientation.signs 32 0x21a882a7a296a983a382a672813282a1a281a27192318721a32191809860984082b5b2a47164a283804384a286428432813286a182a1a27185217421a32182b5b2a4a1647164a67282a1a2718521742182b5b2a4a1647164a672ba3282a18571a2718621742180217120b3a8a164716487a2a672ba32703282a1a271742173217364716482b37421b3a8b2a47164ba61a32174a6b1a6a672a642a271716474327321a2767162a641))).map Grid.toRows)
private def box17156_11_gram40_run0 : Option (Grid 12) := box17156_11_gram40_run0Rows.map Grid.ofRows
private theorem box17156_11_gram40_run0_eq : (box17156_11_gram39_left.bind (run row17156Orientation.signs 32 0x21a882a7a296a983a382a672813282a1a281a27192318721a32191809860984082b5b2a47164a283804384a286428432813286a182a1a27185217421a32182b5b2a4a1647164a67282a1a2718521742182b5b2a4a1647164a672ba3282a18571a2718621742180217120b3a8a164716487a2a672ba32703282a1a271742173217364716482b37421b3a8b2a47164ba61a32174a6b1a6a672a642a271716474327321a2767162a641)) = box17156_11_gram40_run0 := by decide +kernel

private def box17156_11_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram40_run0.bind (run row17156Orientation.signs 32 0x21a882a7a296a983a382a672813282a1a281a27192318721a32191809860984082b5b2a47164a283804384a286428432813286a182a1a27185217421a32182b5b2a4a1647164a67282a1a2718521742182b5b2a4a1647164a672ba3282a18571a271862174218021))).map Grid.toRows)
private def box17156_11_gram40_run32 : Option (Grid 12) := box17156_11_gram40_run32Rows.map Grid.ofRows
private theorem box17156_11_gram40_run32_eq : (box17156_11_gram40_run0.bind (run row17156Orientation.signs 32 0x21a882a7a296a983a382a672813282a1a281a27192318721a32191809860984082b5b2a47164a283804384a286428432813286a182a1a27185217421a32182b5b2a4a1647164a67282a1a2718521742182b5b2a4a1647164a672ba3282a18571a271862174218021)) = box17156_11_gram40_run32 := by decide +kernel

private def box17156_11_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram40_run32.bind (run row17156Orientation.signs 20 0x21a882a7a296a983a382a672813282a1a281a27192318721a32191809860984082b5b2a47164a283))).map Grid.toRows)
private def box17156_11_gram40_run64 : Option (Grid 12) := box17156_11_gram40_run64Rows.map Grid.ofRows
private theorem box17156_11_gram40_run64_eq : (box17156_11_gram40_run32.bind (run row17156Orientation.signs 20 0x21a882a7a296a983a382a672813282a1a281a27192318721a32191809860984082b5b2a47164a283)) = box17156_11_gram40_run64 := by decide +kernel

private theorem box17156_11_gram40_run : box17156_11_gram39_left.bind (run row17156Orientation.signs 84 0x21a882a7a296a983a382a672813282a1a281a27192318721a32191809860984082b5b2a47164a283804384a286428432813286a182a1a27185217421a32182b5b2a4a1647164a67282a1a2718521742182b5b2a4a1647164a672ba3282a18571a2718621742180217120b3a8a164716487a2a672ba32703282a1a271742173217364716482b37421b3a8b2a47164ba61a32174a6b1a6a672a642a271716474327321a2767162a641) = box17156_11_gram40_run64 :=
  run_from_eq row17156Orientation.signs 32 52 0x21a882a7a296a983a382a672813282a1a281a27192318721a32191809860984082b5b2a47164a283804384a286428432813286a182a1a27185217421a32182b5b2a4a1647164a67282a1a2718521742182b5b2a4a1647164a672ba3282a18571a2718621742180217120b3a8a164716487a2a672ba32703282a1a271742173217364716482b37421b3a8b2a47164ba61a32174a6b1a6a672a642a271716474327321a2767162a641 box17156_11_gram40_run0_eq (run_from_eq row17156Orientation.signs 32 20 0x21a882a7a296a983a382a672813282a1a281a27192318721a32191809860984082b5b2a47164a283804384a286428432813286a182a1a27185217421a32182b5b2a4a1647164a67282a1a2718521742182b5b2a4a1647164a672ba3282a18571a271862174218021 box17156_11_gram40_run32_eq (box17156_11_gram40_run64_eq))

def box17156_11_gram40 : Tree 12 := .close 84 0x21a882a7a296a983a382a672813282a1a281a27192318721a32191809860984082b5b2a47164a283804384a286428432813286a182a1a27185217421a32182b5b2a4a1647164a67282a1a2718521742182b5b2a4a1647164a672ba3282a18571a2718621742180217120b3a8a164716487a2a672ba32703282a1a271742173217364716482b37421b3a8b2a47164ba61a32174a6b1a6a672a642a271716474327321a2767162a641
private theorem box17156_11_gram40_checked : box17156_11_gram40.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram39_left = true :=
  Tree.checkToFrom_close_eq box17156_11_gram40_run (by decide +kernel)

private def box17156_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram39_right.bind (run row17156Orientation.signs 26 0x32a882b5b2a4a3428571a271ba61a672716287a1a27171207062703260316321b243736263414321a276736474324261a6416341))).map Grid.toRows)
private def box17156_11_gram41_run0 : Option (Grid 12) := box17156_11_gram41_run0Rows.map Grid.ofRows
private theorem box17156_11_gram41_run0_eq : (box17156_11_gram39_right.bind (run row17156Orientation.signs 26 0x32a882b5b2a4a3428571a271ba61a672716287a1a27171207062703260316321b243736263414321a276736474324261a6416341)) = box17156_11_gram41_run0 := by decide +kernel

private theorem box17156_11_gram41_run : box17156_11_gram39_right.bind (run row17156Orientation.signs 26 0x32a882b5b2a4a3428571a271ba61a672716287a1a27171207062703260316321b243736263414321a276736474324261a6416341) = box17156_11_gram41_run0 :=
  box17156_11_gram41_run0_eq

def box17156_11_gram41 : Tree 12 := .close 26 0x32a882b5b2a4a3428571a271ba61a672716287a1a27171207062703260316321b243736263414321a276736474324261a6416341
private theorem box17156_11_gram41_checked : box17156_11_gram41.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram39_right = true :=
  Tree.checkToFrom_close_eq box17156_11_gram41_run (by decide +kernel)

def box17156_11_gram39 : Tree 12 := .split 8 0x9460b243513263414321402173203210 1 6 (-130084915540919) box17156_11_gram40 box17156_11_gram41
private theorem box17156_11_gram39_checked : box17156_11_gram39.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram38_left = true :=
  Tree.checkToFrom_split_eq box17156_11_gram39_run box17156_11_gram39_left_eq box17156_11_gram39_right_eq box17156_11_gram40_checked box17156_11_gram41_checked

private def box17156_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram38_right.bind (run row17156Orientation.signs 7 0xb243716274325132432173203210))).map Grid.toRows)
private def box17156_11_gram42_run0 : Option (Grid 12) := box17156_11_gram42_run0Rows.map Grid.ofRows
private theorem box17156_11_gram42_run0_eq : (box17156_11_gram38_right.bind (run row17156Orientation.signs 7 0xb243716274325132432173203210)) = box17156_11_gram42_run0 := by decide +kernel

private theorem box17156_11_gram42_run : box17156_11_gram38_right.bind (run row17156Orientation.signs 7 0xb243716274325132432173203210) = box17156_11_gram42_run0 :=
  box17156_11_gram42_run0_eq

private def box17156_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram42_run0 0 0 1 6 (-130084915540919) false).map Grid.toRows)
private def box17156_11_gram42_left : Option (Grid 12) := box17156_11_gram42_leftRows.map Grid.ofRows
private theorem box17156_11_gram42_left_eq : splitChild? row17156Orientation.signs box17156_11_gram42_run0 0 0 1 6 (-130084915540919) false = box17156_11_gram42_left := by decide +kernel

private def box17156_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram42_run0 0 0 1 6 (-130084915540919) true).map Grid.toRows)
private def box17156_11_gram42_right : Option (Grid 12) := box17156_11_gram42_rightRows.map Grid.ofRows
private theorem box17156_11_gram42_right_eq : splitChild? row17156Orientation.signs box17156_11_gram42_run0 0 0 1 6 (-130084915540919) true = box17156_11_gram42_right := by decide +kernel

private def box17156_11_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram42_left.bind (run row17156Orientation.signs 32 0x312032a882b5b2a3b24343a2a38282a1a271a321b3a882b5b2a4a164a672ba328571a271a321b3a8b2a47164ba43a342743287a1a2717321a27671647162a641))).map Grid.toRows)
private def box17156_11_gram43_run0 : Option (Grid 12) := box17156_11_gram43_run0Rows.map Grid.ofRows
private theorem box17156_11_gram43_run0_eq : (box17156_11_gram42_left.bind (run row17156Orientation.signs 32 0x312032a882b5b2a3b24343a2a38282a1a271a321b3a882b5b2a4a164a672ba328571a271a321b3a8b2a47164ba43a342743287a1a2717321a27671647162a641)) = box17156_11_gram43_run0 := by decide +kernel

private theorem box17156_11_gram43_run : box17156_11_gram42_left.bind (run row17156Orientation.signs 32 0x312032a882b5b2a3b24343a2a38282a1a271a321b3a882b5b2a4a164a672ba328571a271a321b3a8b2a47164ba43a342743287a1a2717321a27671647162a641) = box17156_11_gram43_run0 :=
  box17156_11_gram43_run0_eq

def box17156_11_gram43 : Tree 12 := .close 32 0x312032a882b5b2a3b24343a2a38282a1a271a321b3a882b5b2a4a164a672ba328571a271a321b3a8b2a47164ba43a342743287a1a2717321a27671647162a641
private theorem box17156_11_gram43_checked : box17156_11_gram43.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram42_left = true :=
  Tree.checkToFrom_close_eq box17156_11_gram43_run (by decide +kernel)

private def box17156_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram42_right.bind (run row17156Orientation.signs 5 0xa27673647164a6416341))).map Grid.toRows)
private def box17156_11_gram44_run0 : Option (Grid 12) := box17156_11_gram44_run0Rows.map Grid.ofRows
private theorem box17156_11_gram44_run0_eq : (box17156_11_gram42_right.bind (run row17156Orientation.signs 5 0xa27673647164a6416341)) = box17156_11_gram44_run0 := by decide +kernel

private theorem box17156_11_gram44_run : box17156_11_gram42_right.bind (run row17156Orientation.signs 5 0xa27673647164a6416341) = box17156_11_gram44_run0 :=
  box17156_11_gram44_run0_eq

private def box17156_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram44_run0 0 0 1 2 (70673753913251) false).map Grid.toRows)
private def box17156_11_gram44_left : Option (Grid 12) := box17156_11_gram44_leftRows.map Grid.ofRows
private theorem box17156_11_gram44_left_eq : splitChild? row17156Orientation.signs box17156_11_gram44_run0 0 0 1 2 (70673753913251) false = box17156_11_gram44_left := by decide +kernel

private def box17156_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_11_gram44_run0 0 0 1 2 (70673753913251) true).map Grid.toRows)
private def box17156_11_gram44_right : Option (Grid 12) := box17156_11_gram44_rightRows.map Grid.ofRows
private theorem box17156_11_gram44_right_eq : splitChild? row17156Orientation.signs box17156_11_gram44_run0 0 0 1 2 (70673753913251) true = box17156_11_gram44_right := by decide +kernel

private def box17156_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram44_left.bind (run row17156Orientation.signs 32 0xa382a2718271a32182b5a1b4b2a4a164a6727162ba32b1328571a2717120b3a8b1a6b2a4a1647164a672703287a1a271ba617421a321712071647064b243a6727362b14274325132a271634143214021732063203210))).map Grid.toRows)
private def box17156_11_gram45_run0 : Option (Grid 12) := box17156_11_gram45_run0Rows.map Grid.ofRows
private theorem box17156_11_gram45_run0_eq : (box17156_11_gram44_left.bind (run row17156Orientation.signs 32 0xa382a2718271a32182b5a1b4b2a4a164a6727162ba32b1328571a2717120b3a8b1a6b2a4a1647164a672703287a1a271ba617421a321712071647064b243a6727362b14274325132a271634143214021732063203210)) = box17156_11_gram45_run0 := by decide +kernel

private def box17156_11_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram45_run0.bind (run row17156Orientation.signs 11 0xa382a2718271a32182b5a1b4b2a4a164a6727162ba32))).map Grid.toRows)
private def box17156_11_gram45_run32 : Option (Grid 12) := box17156_11_gram45_run32Rows.map Grid.ofRows
private theorem box17156_11_gram45_run32_eq : (box17156_11_gram45_run0.bind (run row17156Orientation.signs 11 0xa382a2718271a32182b5a1b4b2a4a164a6727162ba32)) = box17156_11_gram45_run32 := by decide +kernel

private theorem box17156_11_gram45_run : box17156_11_gram44_left.bind (run row17156Orientation.signs 43 0xa382a2718271a32182b5a1b4b2a4a164a6727162ba32b1328571a2717120b3a8b1a6b2a4a1647164a672703287a1a271ba617421a321712071647064b243a6727362b14274325132a271634143214021732063203210) = box17156_11_gram45_run32 :=
  run_from_eq row17156Orientation.signs 32 11 0xa382a2718271a32182b5a1b4b2a4a164a6727162ba32b1328571a2717120b3a8b1a6b2a4a1647164a672703287a1a271ba617421a321712071647064b243a6727362b14274325132a271634143214021732063203210 box17156_11_gram45_run0_eq (box17156_11_gram45_run32_eq)

def box17156_11_gram45 : Tree 12 := .close 43 0xa382a2718271a32182b5a1b4b2a4a164a6727162ba32b1328571a2717120b3a8b1a6b2a4a1647164a672703287a1a271ba617421a321712071647064b243a6727362b14274325132a271634143214021732063203210
private theorem box17156_11_gram45_checked : box17156_11_gram45.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram44_left = true :=
  Tree.checkToFrom_close_eq box17156_11_gram45_run (by decide +kernel)

private def box17156_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_11_gram44_right.bind (run row17156Orientation.signs 29 0xa283a24343a2a38282a1a32182b5b2a48571a271ba617120a1647164a672703287a1a27174217321712071647064b24374324321402173203210))).map Grid.toRows)
private def box17156_11_gram46_run0 : Option (Grid 12) := box17156_11_gram46_run0Rows.map Grid.ofRows
private theorem box17156_11_gram46_run0_eq : (box17156_11_gram44_right.bind (run row17156Orientation.signs 29 0xa283a24343a2a38282a1a32182b5b2a48571a271ba617120a1647164a672703287a1a27174217321712071647064b24374324321402173203210)) = box17156_11_gram46_run0 := by decide +kernel

private theorem box17156_11_gram46_run : box17156_11_gram44_right.bind (run row17156Orientation.signs 29 0xa283a24343a2a38282a1a32182b5b2a48571a271ba617120a1647164a672703287a1a27174217321712071647064b24374324321402173203210) = box17156_11_gram46_run0 :=
  box17156_11_gram46_run0_eq

def box17156_11_gram46 : Tree 12 := .close 29 0xa283a24343a2a38282a1a32182b5b2a48571a271ba617120a1647164a672703287a1a27174217321712071647064b24374324321402173203210
private theorem box17156_11_gram46_checked : box17156_11_gram46.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram44_right = true :=
  Tree.checkToFrom_close_eq box17156_11_gram46_run (by decide +kernel)

def box17156_11_gram44 : Tree 12 := .split 5 0xa27673647164a6416341 1 2 (70673753913251) box17156_11_gram45 box17156_11_gram46
private theorem box17156_11_gram44_checked : box17156_11_gram44.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram42_right = true :=
  Tree.checkToFrom_split_eq box17156_11_gram44_run box17156_11_gram44_left_eq box17156_11_gram44_right_eq box17156_11_gram45_checked box17156_11_gram46_checked

def box17156_11_gram42 : Tree 12 := .split 7 0xb243716274325132432173203210 1 6 (-130084915540919) box17156_11_gram43 box17156_11_gram44
private theorem box17156_11_gram42_checked : box17156_11_gram42.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram38_right = true :=
  Tree.checkToFrom_split_eq box17156_11_gram42_run box17156_11_gram42_left_eq box17156_11_gram42_right_eq box17156_11_gram43_checked box17156_11_gram44_checked

def box17156_11_gram38 : Tree 12 := .split 0 0x0 1 2 (64219784840658) box17156_11_gram39 box17156_11_gram42
private theorem box17156_11_gram38_checked : box17156_11_gram38.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram34_right = true :=
  Tree.checkToFrom_split_eq box17156_11_gram38_run box17156_11_gram38_left_eq box17156_11_gram38_right_eq box17156_11_gram39_checked box17156_11_gram42_checked

def box17156_11_gram34 : Tree 12 := .split 1 0x5142 1 6 (-141247229609603) box17156_11_gram35 box17156_11_gram38
private theorem box17156_11_gram34_checked : box17156_11_gram34.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box17156_11_gram34_run box17156_11_gram34_left_eq box17156_11_gram34_right_eq box17156_11_gram35_checked box17156_11_gram38_checked

def box17156_11_gram12 : Tree 12 := .split 0 0x0 1 2 (51311846695471) box17156_11_gram13 box17156_11_gram34
private theorem box17156_11_gram12_checked : box17156_11_gram12.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram2_right = true :=
  Tree.checkToFrom_split_eq box17156_11_gram12_run box17156_11_gram12_left_eq box17156_11_gram12_right_eq box17156_11_gram13_checked box17156_11_gram34_checked

def box17156_11_gram2 : Tree 12 := .split 0 0x0 1 6 (-163571857746971) box17156_11_gram3 box17156_11_gram12
theorem box17156_11_gram2_checked : box17156_11_gram2.checkToFrom row17156Orientation.signs (fun _ => false) box17156_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box17156_11_gram2_run box17156_11_gram2_left_eq box17156_11_gram2_right_eq box17156_11_gram3_checked box17156_11_gram12_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
