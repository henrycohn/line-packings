module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box06.Bounds

/-! # Gram checks for row 27034 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram5_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_6_gram6_run0 : Option (Grid 12) := box27034_6_gram6_run0Rows.map Grid.ofRows
private theorem box27034_6_gram6_run0_eq : (box27034_6_gram5_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_6_gram6_run0 := by decide +kernel

private theorem box27034_6_gram6_run : box27034_6_gram5_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_6_gram6_run0 :=
  box27034_6_gram6_run0_eq

private def box27034_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram6_run0 0 0 0 6 (87513890648174) false).map Grid.toRows)
private def box27034_6_gram6_left : Option (Grid 12) := box27034_6_gram6_leftRows.map Grid.ofRows
private theorem box27034_6_gram6_left_eq : splitChild? row27034Orientation.signs box27034_6_gram6_run0 0 0 0 6 (87513890648174) false = box27034_6_gram6_left := by decide +kernel

private def box27034_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram6_run0 0 0 0 6 (87513890648174) true).map Grid.toRows)
private def box27034_6_gram6_right : Option (Grid 12) := box27034_6_gram6_rightRows.map Grid.ofRows
private theorem box27034_6_gram6_right_eq : splitChild? row27034Orientation.signs box27034_6_gram6_run0 0 0 0 6 (87513890648174) true = box27034_6_gram6_right := by decide +kernel

private def box27034_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram6_left.bind (run row27034Orientation.signs 2 0x90626140))).map Grid.toRows)
private def box27034_6_gram7_run0 : Option (Grid 12) := box27034_6_gram7_run0Rows.map Grid.ofRows
private theorem box27034_6_gram7_run0_eq : (box27034_6_gram6_left.bind (run row27034Orientation.signs 2 0x90626140)) = box27034_6_gram7_run0 := by decide +kernel

private theorem box27034_6_gram7_run : box27034_6_gram6_left.bind (run row27034Orientation.signs 2 0x90626140) = box27034_6_gram7_run0 :=
  box27034_6_gram7_run0_eq

private def box27034_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram7_run0 0 0 0 11 (-30132248973082) false).map Grid.toRows)
private def box27034_6_gram7_left : Option (Grid 12) := box27034_6_gram7_leftRows.map Grid.ofRows
private theorem box27034_6_gram7_left_eq : splitChild? row27034Orientation.signs box27034_6_gram7_run0 0 0 0 11 (-30132248973082) false = box27034_6_gram7_left := by decide +kernel

private def box27034_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram7_run0 0 0 0 11 (-30132248973082) true).map Grid.toRows)
private def box27034_6_gram7_right : Option (Grid 12) := box27034_6_gram7_rightRows.map Grid.ofRows
private theorem box27034_6_gram7_right_eq : splitChild? row27034Orientation.signs box27034_6_gram7_run0 0 0 0 11 (-30132248973082) true = box27034_6_gram7_right := by decide +kernel

private def box27034_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram7_left.bind (run row27034Orientation.signs 5 0xb320321061b021b0b410))).map Grid.toRows)
private def box27034_6_gram8_run0 : Option (Grid 12) := box27034_6_gram8_run0Rows.map Grid.ofRows
private theorem box27034_6_gram8_run0_eq : (box27034_6_gram7_left.bind (run row27034Orientation.signs 5 0xb320321061b021b0b410)) = box27034_6_gram8_run0 := by decide +kernel

private theorem box27034_6_gram8_run : box27034_6_gram7_left.bind (run row27034Orientation.signs 5 0xb320321061b021b0b410) = box27034_6_gram8_run0 :=
  box27034_6_gram8_run0_eq

private def box27034_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram8_run0 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box27034_6_gram8_left : Option (Grid 12) := box27034_6_gram8_leftRows.map Grid.ofRows
private theorem box27034_6_gram8_left_eq : splitChild? row27034Orientation.signs box27034_6_gram8_run0 0 0 4 6 (-159796477886777) false = box27034_6_gram8_left := by decide +kernel

private def box27034_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram8_run0 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box27034_6_gram8_right : Option (Grid 12) := box27034_6_gram8_rightRows.map Grid.ofRows
private theorem box27034_6_gram8_right_eq : splitChild? row27034Orientation.signs box27034_6_gram8_run0 0 0 4 6 (-159796477886777) true = box27034_6_gram8_right := by decide +kernel

private def box27034_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram8_left.bind (run row27034Orientation.signs 6 0x80b484b3b340b49642966140))).map Grid.toRows)
private def box27034_6_gram9_run0 : Option (Grid 12) := box27034_6_gram9_run0Rows.map Grid.ofRows
private theorem box27034_6_gram9_run0_eq : (box27034_6_gram8_left.bind (run row27034Orientation.signs 6 0x80b484b3b340b49642966140)) = box27034_6_gram9_run0 := by decide +kernel

private theorem box27034_6_gram9_run : box27034_6_gram8_left.bind (run row27034Orientation.signs 6 0x80b484b3b340b49642966140) = box27034_6_gram9_run0 :=
  box27034_6_gram9_run0_eq

private def box27034_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram9_run0 0 0 0 6 (53788999367076) false).map Grid.toRows)
private def box27034_6_gram9_left : Option (Grid 12) := box27034_6_gram9_leftRows.map Grid.ofRows
private theorem box27034_6_gram9_left_eq : splitChild? row27034Orientation.signs box27034_6_gram9_run0 0 0 0 6 (53788999367076) false = box27034_6_gram9_left := by decide +kernel

private def box27034_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram9_run0 0 0 0 6 (53788999367076) true).map Grid.toRows)
private def box27034_6_gram9_right : Option (Grid 12) := box27034_6_gram9_rightRows.map Grid.ofRows
private theorem box27034_6_gram9_right_eq : splitChild? row27034Orientation.signs box27034_6_gram9_run0 0 0 0 6 (53788999367076) true = box27034_6_gram9_right := by decide +kernel

private def box27034_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram9_left.bind (run row27034Orientation.signs 10 0x843080b49043843080b493649062634084306310))).map Grid.toRows)
private def box27034_6_gram10_run0 : Option (Grid 12) := box27034_6_gram10_run0Rows.map Grid.ofRows
private theorem box27034_6_gram10_run0_eq : (box27034_6_gram9_left.bind (run row27034Orientation.signs 10 0x843080b49043843080b493649062634084306310)) = box27034_6_gram10_run0 := by decide +kernel

private theorem box27034_6_gram10_run : box27034_6_gram9_left.bind (run row27034Orientation.signs 10 0x843080b49043843080b493649062634084306310) = box27034_6_gram10_run0 :=
  box27034_6_gram10_run0_eq

private def box27034_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram10_run0 0 0 0 11 (-53673418254168) false).map Grid.toRows)
private def box27034_6_gram10_left : Option (Grid 12) := box27034_6_gram10_leftRows.map Grid.ofRows
private theorem box27034_6_gram10_left_eq : splitChild? row27034Orientation.signs box27034_6_gram10_run0 0 0 0 11 (-53673418254168) false = box27034_6_gram10_left := by decide +kernel

private def box27034_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram10_run0 0 0 0 11 (-53673418254168) true).map Grid.toRows)
private def box27034_6_gram10_right : Option (Grid 12) := box27034_6_gram10_rightRows.map Grid.ofRows
private theorem box27034_6_gram10_right_eq : splitChild? row27034Orientation.signs box27034_6_gram10_run0 0 0 0 11 (-53673418254168) true = box27034_6_gram10_right := by decide +kernel

private def box27034_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram10_left.bind (run row27034Orientation.signs 3 0xb08484b0b410))).map Grid.toRows)
private def box27034_6_gram11_run0 : Option (Grid 12) := box27034_6_gram11_run0Rows.map Grid.ofRows
private theorem box27034_6_gram11_run0_eq : (box27034_6_gram10_left.bind (run row27034Orientation.signs 3 0xb08484b0b410)) = box27034_6_gram11_run0 := by decide +kernel

private theorem box27034_6_gram11_run : box27034_6_gram10_left.bind (run row27034Orientation.signs 3 0xb08484b0b410) = box27034_6_gram11_run0 :=
  box27034_6_gram11_run0_eq

def box27034_6_gram11 : Tree 12 := .close 3 0xb08484b0b410
private theorem box27034_6_gram11_checked : box27034_6_gram11.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram11_run (by decide +kernel)

private def box27034_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram10_right.bind (run row27034Orientation.signs 7 0xb09690b4b964b480b94080b4b460))).map Grid.toRows)
private def box27034_6_gram12_run0 : Option (Grid 12) := box27034_6_gram12_run0Rows.map Grid.ofRows
private theorem box27034_6_gram12_run0_eq : (box27034_6_gram10_right.bind (run row27034Orientation.signs 7 0xb09690b4b964b480b94080b4b460)) = box27034_6_gram12_run0 := by decide +kernel

private theorem box27034_6_gram12_run : box27034_6_gram10_right.bind (run row27034Orientation.signs 7 0xb09690b4b964b480b94080b4b460) = box27034_6_gram12_run0 :=
  box27034_6_gram12_run0_eq

def box27034_6_gram12 : Tree 12 := .close 7 0xb09690b4b964b480b94080b4b460
private theorem box27034_6_gram12_checked : box27034_6_gram12.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram12_run (by decide +kernel)

def box27034_6_gram10 : Tree 12 := .split 10 0x843080b49043843080b493649062634084306310 0 11 (-53673418254168) box27034_6_gram11 box27034_6_gram12
private theorem box27034_6_gram10_checked : box27034_6_gram10.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram9_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram10_run box27034_6_gram10_left_eq box27034_6_gram10_right_eq box27034_6_gram11_checked box27034_6_gram12_checked

private def box27034_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram9_right.bind (run row27034Orientation.signs 8 0x843090b680b4b9649364843082306310))).map Grid.toRows)
private def box27034_6_gram13_run0 : Option (Grid 12) := box27034_6_gram13_run0Rows.map Grid.ofRows
private theorem box27034_6_gram13_run0_eq : (box27034_6_gram9_right.bind (run row27034Orientation.signs 8 0x843090b680b4b9649364843082306310)) = box27034_6_gram13_run0 := by decide +kernel

private theorem box27034_6_gram13_run : box27034_6_gram9_right.bind (run row27034Orientation.signs 8 0x843090b680b4b9649364843082306310) = box27034_6_gram13_run0 :=
  box27034_6_gram13_run0_eq

private def box27034_6_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram13_run0 0 0 0 11 (-53673418254168) false).map Grid.toRows)
private def box27034_6_gram13_left : Option (Grid 12) := box27034_6_gram13_leftRows.map Grid.ofRows
private theorem box27034_6_gram13_left_eq : splitChild? row27034Orientation.signs box27034_6_gram13_run0 0 0 0 11 (-53673418254168) false = box27034_6_gram13_left := by decide +kernel

private def box27034_6_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram13_run0 0 0 0 11 (-53673418254168) true).map Grid.toRows)
private def box27034_6_gram13_right : Option (Grid 12) := box27034_6_gram13_rightRows.map Grid.ofRows
private theorem box27034_6_gram13_right_eq : splitChild? row27034Orientation.signs box27034_6_gram13_run0 0 0 0 11 (-53673418254168) true = box27034_6_gram13_right := by decide +kernel

private def box27034_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram13_left.bind (run row27034Orientation.signs 3 0xb08484b0b410))).map Grid.toRows)
private def box27034_6_gram14_run0 : Option (Grid 12) := box27034_6_gram14_run0Rows.map Grid.ofRows
private theorem box27034_6_gram14_run0_eq : (box27034_6_gram13_left.bind (run row27034Orientation.signs 3 0xb08484b0b410)) = box27034_6_gram14_run0 := by decide +kernel

private theorem box27034_6_gram14_run : box27034_6_gram13_left.bind (run row27034Orientation.signs 3 0xb08484b0b410) = box27034_6_gram14_run0 :=
  box27034_6_gram14_run0_eq

def box27034_6_gram14 : Tree 12 := .close 3 0xb08484b0b410
private theorem box27034_6_gram14_checked : box27034_6_gram14.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram13_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram14_run (by decide +kernel)

private def box27034_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram13_right.bind (run row27034Orientation.signs 11 0xb140b480843080b4843080b442b0843080b4b260b410))).map Grid.toRows)
private def box27034_6_gram15_run0 : Option (Grid 12) := box27034_6_gram15_run0Rows.map Grid.ofRows
private theorem box27034_6_gram15_run0_eq : (box27034_6_gram13_right.bind (run row27034Orientation.signs 11 0xb140b480843080b4843080b442b0843080b4b260b410)) = box27034_6_gram15_run0 := by decide +kernel

private theorem box27034_6_gram15_run : box27034_6_gram13_right.bind (run row27034Orientation.signs 11 0xb140b480843080b4843080b442b0843080b4b260b410) = box27034_6_gram15_run0 :=
  box27034_6_gram15_run0_eq

private def box27034_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram15_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27034_6_gram15_left : Option (Grid 12) := box27034_6_gram15_leftRows.map Grid.ofRows
private theorem box27034_6_gram15_left_eq : splitChild? row27034Orientation.signs box27034_6_gram15_run0 0 0 4 6 (-183085206186910) false = box27034_6_gram15_left := by decide +kernel

private def box27034_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram15_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27034_6_gram15_right : Option (Grid 12) := box27034_6_gram15_rightRows.map Grid.ofRows
private theorem box27034_6_gram15_right_eq : splitChild? row27034Orientation.signs box27034_6_gram15_run0 0 0 4 6 (-183085206186910) true = box27034_6_gram15_right := by decide +kernel

private def box27034_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram15_left.bind (run row27034Orientation.signs 6 0x906292b0b96090b4b964b460))).map Grid.toRows)
private def box27034_6_gram16_run0 : Option (Grid 12) := box27034_6_gram16_run0Rows.map Grid.ofRows
private theorem box27034_6_gram16_run0_eq : (box27034_6_gram15_left.bind (run row27034Orientation.signs 6 0x906292b0b96090b4b964b460)) = box27034_6_gram16_run0 := by decide +kernel

private theorem box27034_6_gram16_run : box27034_6_gram15_left.bind (run row27034Orientation.signs 6 0x906292b0b96090b4b964b460) = box27034_6_gram16_run0 :=
  box27034_6_gram16_run0_eq

def box27034_6_gram16 : Tree 12 := .close 6 0x906292b0b96090b4b964b460
private theorem box27034_6_gram16_checked : box27034_6_gram16.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram16_run (by decide +kernel)

private def box27034_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram15_right.bind (run row27034Orientation.signs 16 0x964064204296928690b4b9649864986386b182b1b46042602160864063406140))).map Grid.toRows)
private def box27034_6_gram17_run0 : Option (Grid 12) := box27034_6_gram17_run0Rows.map Grid.ofRows
private theorem box27034_6_gram17_run0_eq : (box27034_6_gram15_right.bind (run row27034Orientation.signs 16 0x964064204296928690b4b9649864986386b182b1b46042602160864063406140)) = box27034_6_gram17_run0 := by decide +kernel

private theorem box27034_6_gram17_run : box27034_6_gram15_right.bind (run row27034Orientation.signs 16 0x964064204296928690b4b9649864986386b182b1b46042602160864063406140) = box27034_6_gram17_run0 :=
  box27034_6_gram17_run0_eq

def box27034_6_gram17 : Tree 12 := .close 16 0x964064204296928690b4b9649864986386b182b1b46042602160864063406140
private theorem box27034_6_gram17_checked : box27034_6_gram17.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram15_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram17_run (by decide +kernel)

def box27034_6_gram15 : Tree 12 := .split 11 0xb140b480843080b4843080b442b0843080b4b260b410 4 6 (-183085206186910) box27034_6_gram16 box27034_6_gram17
private theorem box27034_6_gram15_checked : box27034_6_gram15.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram13_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram15_run box27034_6_gram15_left_eq box27034_6_gram15_right_eq box27034_6_gram16_checked box27034_6_gram17_checked

def box27034_6_gram13 : Tree 12 := .split 8 0x843090b680b4b9649364843082306310 0 11 (-53673418254168) box27034_6_gram14 box27034_6_gram15
private theorem box27034_6_gram13_checked : box27034_6_gram13.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram13_run box27034_6_gram13_left_eq box27034_6_gram13_right_eq box27034_6_gram14_checked box27034_6_gram15_checked

def box27034_6_gram9 : Tree 12 := .split 6 0x80b484b3b340b49642966140 0 6 (53788999367076) box27034_6_gram10 box27034_6_gram13
private theorem box27034_6_gram9_checked : box27034_6_gram9.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram9_run box27034_6_gram9_left_eq box27034_6_gram9_right_eq box27034_6_gram10_checked box27034_6_gram13_checked

private theorem box27034_6_gram18_run : box27034_6_gram8_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram8_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram8_right

private def box27034_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram8_right 0 0 0 6 (53788999367076) false).map Grid.toRows)
private def box27034_6_gram18_left : Option (Grid 12) := box27034_6_gram18_leftRows.map Grid.ofRows
private theorem box27034_6_gram18_left_eq : splitChild? row27034Orientation.signs box27034_6_gram8_right 0 0 0 6 (53788999367076) false = box27034_6_gram18_left := by decide +kernel

private def box27034_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram8_right 0 0 0 6 (53788999367076) true).map Grid.toRows)
private def box27034_6_gram18_right : Option (Grid 12) := box27034_6_gram18_rightRows.map Grid.ofRows
private theorem box27034_6_gram18_right_eq : splitChild? row27034Orientation.signs box27034_6_gram8_right 0 0 0 6 (53788999367076) true = box27034_6_gram18_right := by decide +kernel

private def box27034_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram18_left.bind (run row27034Orientation.signs 7 0x80b484b3b34090628061b4606140))).map Grid.toRows)
private def box27034_6_gram19_run0 : Option (Grid 12) := box27034_6_gram19_run0Rows.map Grid.ofRows
private theorem box27034_6_gram19_run0_eq : (box27034_6_gram18_left.bind (run row27034Orientation.signs 7 0x80b484b3b34090628061b4606140)) = box27034_6_gram19_run0 := by decide +kernel

private theorem box27034_6_gram19_run : box27034_6_gram18_left.bind (run row27034Orientation.signs 7 0x80b484b3b34090628061b4606140) = box27034_6_gram19_run0 :=
  box27034_6_gram19_run0_eq

private def box27034_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram19_run0 0 0 0 11 (-53782867319095) false).map Grid.toRows)
private def box27034_6_gram19_left : Option (Grid 12) := box27034_6_gram19_leftRows.map Grid.ofRows
private theorem box27034_6_gram19_left_eq : splitChild? row27034Orientation.signs box27034_6_gram19_run0 0 0 0 11 (-53782867319095) false = box27034_6_gram19_left := by decide +kernel

private def box27034_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram19_run0 0 0 0 11 (-53782867319095) true).map Grid.toRows)
private def box27034_6_gram19_right : Option (Grid 12) := box27034_6_gram19_rightRows.map Grid.ofRows
private theorem box27034_6_gram19_right_eq : splitChild? row27034Orientation.signs box27034_6_gram19_run0 0 0 0 11 (-53782867319095) true = box27034_6_gram19_right := by decide +kernel

private def box27034_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram19_left.bind (run row27034Orientation.signs 4 0xb083804384b0b340))).map Grid.toRows)
private def box27034_6_gram20_run0 : Option (Grid 12) := box27034_6_gram20_run0Rows.map Grid.ofRows
private theorem box27034_6_gram20_run0_eq : (box27034_6_gram19_left.bind (run row27034Orientation.signs 4 0xb083804384b0b340)) = box27034_6_gram20_run0 := by decide +kernel

private theorem box27034_6_gram20_run : box27034_6_gram19_left.bind (run row27034Orientation.signs 4 0xb083804384b0b340) = box27034_6_gram20_run0 :=
  box27034_6_gram20_run0_eq

def box27034_6_gram20 : Tree 12 := .close 4 0xb083804384b0b340
private theorem box27034_6_gram20_checked : box27034_6_gram20.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram20_run (by decide +kernel)

private def box27034_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram19_right.bind (run row27034Orientation.signs 9 0xb09690b4b964b94090b6b496b964b460b940))).map Grid.toRows)
private def box27034_6_gram21_run0 : Option (Grid 12) := box27034_6_gram21_run0Rows.map Grid.ofRows
private theorem box27034_6_gram21_run0_eq : (box27034_6_gram19_right.bind (run row27034Orientation.signs 9 0xb09690b4b964b94090b6b496b964b460b940)) = box27034_6_gram21_run0 := by decide +kernel

private theorem box27034_6_gram21_run : box27034_6_gram19_right.bind (run row27034Orientation.signs 9 0xb09690b4b964b94090b6b496b964b460b940) = box27034_6_gram21_run0 :=
  box27034_6_gram21_run0_eq

def box27034_6_gram21 : Tree 12 := .close 9 0xb09690b4b964b94090b6b496b964b460b940
private theorem box27034_6_gram21_checked : box27034_6_gram21.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram21_run (by decide +kernel)

def box27034_6_gram19 : Tree 12 := .split 7 0x80b484b3b34090628061b4606140 0 11 (-53782867319095) box27034_6_gram20 box27034_6_gram21
private theorem box27034_6_gram19_checked : box27034_6_gram19.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram18_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram19_run box27034_6_gram19_left_eq box27034_6_gram19_right_eq box27034_6_gram20_checked box27034_6_gram21_checked

private def box27034_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram18_right.bind (run row27034Orientation.signs 4 0x9043936463406310))).map Grid.toRows)
private def box27034_6_gram22_run0 : Option (Grid 12) := box27034_6_gram22_run0Rows.map Grid.ofRows
private theorem box27034_6_gram22_run0_eq : (box27034_6_gram18_right.bind (run row27034Orientation.signs 4 0x9043936463406310)) = box27034_6_gram22_run0 := by decide +kernel

private theorem box27034_6_gram22_run : box27034_6_gram18_right.bind (run row27034Orientation.signs 4 0x9043936463406310) = box27034_6_gram22_run0 :=
  box27034_6_gram22_run0_eq

private def box27034_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram22_run0 0 0 0 11 (-53782867319095) false).map Grid.toRows)
private def box27034_6_gram22_left : Option (Grid 12) := box27034_6_gram22_leftRows.map Grid.ofRows
private theorem box27034_6_gram22_left_eq : splitChild? row27034Orientation.signs box27034_6_gram22_run0 0 0 0 11 (-53782867319095) false = box27034_6_gram22_left := by decide +kernel

private def box27034_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram22_run0 0 0 0 11 (-53782867319095) true).map Grid.toRows)
private def box27034_6_gram22_right : Option (Grid 12) := box27034_6_gram22_rightRows.map Grid.ofRows
private theorem box27034_6_gram22_right_eq : splitChild? row27034Orientation.signs box27034_6_gram22_run0 0 0 0 11 (-53782867319095) true = box27034_6_gram22_right := by decide +kernel

private def box27034_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram22_left.bind (run row27034Orientation.signs 22 0x40b8b49680b4b940843080b484b3b48380439062b34092b6b96484b3b483b340b483b340b460b260b410b310))).map Grid.toRows)
private def box27034_6_gram23_run0 : Option (Grid 12) := box27034_6_gram23_run0Rows.map Grid.ofRows
private theorem box27034_6_gram23_run0_eq : (box27034_6_gram22_left.bind (run row27034Orientation.signs 22 0x40b8b49680b4b940843080b484b3b48380439062b34092b6b96484b3b483b340b483b340b460b260b410b310)) = box27034_6_gram23_run0 := by decide +kernel

private theorem box27034_6_gram23_run : box27034_6_gram22_left.bind (run row27034Orientation.signs 22 0x40b8b49680b4b940843080b484b3b48380439062b34092b6b96484b3b483b340b483b340b460b260b410b310) = box27034_6_gram23_run0 :=
  box27034_6_gram23_run0_eq

def box27034_6_gram23 : Tree 12 := .close 22 0x40b8b49680b4b940843080b484b3b48380439062b34092b6b96484b3b483b340b483b340b460b260b410b310
private theorem box27034_6_gram23_checked : box27034_6_gram23.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram23_run (by decide +kernel)

private def box27034_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram22_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_6_gram24_run0 : Option (Grid 12) := box27034_6_gram24_run0Rows.map Grid.ofRows
private theorem box27034_6_gram24_run0_eq : (box27034_6_gram22_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_6_gram24_run0 := by decide +kernel

private theorem box27034_6_gram24_run : box27034_6_gram22_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_6_gram24_run0 :=
  box27034_6_gram24_run0_eq

private def box27034_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram24_run0 0 0 4 6 (-136507749586644) false).map Grid.toRows)
private def box27034_6_gram24_left : Option (Grid 12) := box27034_6_gram24_leftRows.map Grid.ofRows
private theorem box27034_6_gram24_left_eq : splitChild? row27034Orientation.signs box27034_6_gram24_run0 0 0 4 6 (-136507749586644) false = box27034_6_gram24_left := by decide +kernel

private def box27034_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram24_run0 0 0 4 6 (-136507749586644) true).map Grid.toRows)
private def box27034_6_gram24_right : Option (Grid 12) := box27034_6_gram24_rightRows.map Grid.ofRows
private theorem box27034_6_gram24_right_eq : splitChild? row27034Orientation.signs box27034_6_gram24_run0 0 0 4 6 (-136507749586644) true = box27034_6_gram24_right := by decide +kernel

private def box27034_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram24_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_6_gram25_run0 : Option (Grid 12) := box27034_6_gram25_run0Rows.map Grid.ofRows
private theorem box27034_6_gram25_run0_eq : (box27034_6_gram24_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_6_gram25_run0 := by decide +kernel

private theorem box27034_6_gram25_run : box27034_6_gram24_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_6_gram25_run0 :=
  box27034_6_gram25_run0_eq

def box27034_6_gram25 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_6_gram25_checked : box27034_6_gram25.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram25_run (by decide +kernel)

private def box27034_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram24_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_6_gram26_run0 : Option (Grid 12) := box27034_6_gram26_run0Rows.map Grid.ofRows
private theorem box27034_6_gram26_run0_eq : (box27034_6_gram24_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_6_gram26_run0 := by decide +kernel

private theorem box27034_6_gram26_run : box27034_6_gram24_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_6_gram26_run0 :=
  box27034_6_gram26_run0_eq

def box27034_6_gram26 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_6_gram26_checked : box27034_6_gram26.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram26_run (by decide +kernel)

def box27034_6_gram24 : Tree 12 := .split 1 0xb260 4 6 (-136507749586644) box27034_6_gram25 box27034_6_gram26
private theorem box27034_6_gram24_checked : box27034_6_gram24.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram24_run box27034_6_gram24_left_eq box27034_6_gram24_right_eq box27034_6_gram25_checked box27034_6_gram26_checked

def box27034_6_gram22 : Tree 12 := .split 4 0x9043936463406310 0 11 (-53782867319095) box27034_6_gram23 box27034_6_gram24
private theorem box27034_6_gram22_checked : box27034_6_gram22.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram22_run box27034_6_gram22_left_eq box27034_6_gram22_right_eq box27034_6_gram23_checked box27034_6_gram24_checked

def box27034_6_gram18 : Tree 12 := .split 0 0x0 0 6 (53788999367076) box27034_6_gram19 box27034_6_gram22
private theorem box27034_6_gram18_checked : box27034_6_gram18.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram18_run box27034_6_gram18_left_eq box27034_6_gram18_right_eq box27034_6_gram19_checked box27034_6_gram22_checked

def box27034_6_gram8 : Tree 12 := .split 5 0xb320321061b021b0b410 4 6 (-159796477886777) box27034_6_gram9 box27034_6_gram18
private theorem box27034_6_gram8_checked : box27034_6_gram8.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram8_run box27034_6_gram8_left_eq box27034_6_gram8_right_eq box27034_6_gram9_checked box27034_6_gram18_checked

private def box27034_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram7_right.bind (run row27034Orientation.signs 2 0x61b0b410))).map Grid.toRows)
private def box27034_6_gram27_run0 : Option (Grid 12) := box27034_6_gram27_run0Rows.map Grid.ofRows
private theorem box27034_6_gram27_run0_eq : (box27034_6_gram7_right.bind (run row27034Orientation.signs 2 0x61b0b410)) = box27034_6_gram27_run0 := by decide +kernel

private theorem box27034_6_gram27_run : box27034_6_gram7_right.bind (run row27034Orientation.signs 2 0x61b0b410) = box27034_6_gram27_run0 :=
  box27034_6_gram27_run0_eq

private def box27034_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram27_run0 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box27034_6_gram27_left : Option (Grid 12) := box27034_6_gram27_leftRows.map Grid.ofRows
private theorem box27034_6_gram27_left_eq : splitChild? row27034Orientation.signs box27034_6_gram27_run0 0 0 4 6 (-159796477886777) false = box27034_6_gram27_left := by decide +kernel

private def box27034_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram27_run0 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box27034_6_gram27_right : Option (Grid 12) := box27034_6_gram27_rightRows.map Grid.ofRows
private theorem box27034_6_gram27_right_eq : splitChild? row27034Orientation.signs box27034_6_gram27_run0 0 0 4 6 (-159796477886777) true = box27034_6_gram27_right := by decide +kernel

private def box27034_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram27_left.bind (run row27034Orientation.signs 2 0xb4966140))).map Grid.toRows)
private def box27034_6_gram28_run0 : Option (Grid 12) := box27034_6_gram28_run0Rows.map Grid.ofRows
private theorem box27034_6_gram28_run0_eq : (box27034_6_gram27_left.bind (run row27034Orientation.signs 2 0xb4966140)) = box27034_6_gram28_run0 := by decide +kernel

private theorem box27034_6_gram28_run : box27034_6_gram27_left.bind (run row27034Orientation.signs 2 0xb4966140) = box27034_6_gram28_run0 :=
  box27034_6_gram28_run0_eq

private def box27034_6_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram28_run0 0 0 0 6 (53788999367076) false).map Grid.toRows)
private def box27034_6_gram28_left : Option (Grid 12) := box27034_6_gram28_leftRows.map Grid.ofRows
private theorem box27034_6_gram28_left_eq : splitChild? row27034Orientation.signs box27034_6_gram28_run0 0 0 0 6 (53788999367076) false = box27034_6_gram28_left := by decide +kernel

private def box27034_6_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram28_run0 0 0 0 6 (53788999367076) true).map Grid.toRows)
private def box27034_6_gram28_right : Option (Grid 12) := box27034_6_gram28_rightRows.map Grid.ofRows
private theorem box27034_6_gram28_right_eq : splitChild? row27034Orientation.signs box27034_6_gram28_run0 0 0 0 6 (53788999367076) true = box27034_6_gram28_right := by decide +kernel

private def box27034_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram28_left.bind (run row27034Orientation.signs 13 0xb09690b4b964904364b0b94090b6b496936464b0b46063406310))).map Grid.toRows)
private def box27034_6_gram29_run0 : Option (Grid 12) := box27034_6_gram29_run0Rows.map Grid.ofRows
private theorem box27034_6_gram29_run0_eq : (box27034_6_gram28_left.bind (run row27034Orientation.signs 13 0xb09690b4b964904364b0b94090b6b496936464b0b46063406310)) = box27034_6_gram29_run0 := by decide +kernel

private theorem box27034_6_gram29_run : box27034_6_gram28_left.bind (run row27034Orientation.signs 13 0xb09690b4b964904364b0b94090b6b496936464b0b46063406310) = box27034_6_gram29_run0 :=
  box27034_6_gram29_run0_eq

def box27034_6_gram29 : Tree 12 := .close 13 0xb09690b4b964904364b0b94090b6b496936464b0b46063406310
private theorem box27034_6_gram29_checked : box27034_6_gram29.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram28_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram29_run (by decide +kernel)

private theorem box27034_6_gram30_run : box27034_6_gram28_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram28_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram28_right

private def box27034_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram28_right 0 0 0 11 (-6481630627070) false).map Grid.toRows)
private def box27034_6_gram30_left : Option (Grid 12) := box27034_6_gram30_leftRows.map Grid.ofRows
private theorem box27034_6_gram30_left_eq : splitChild? row27034Orientation.signs box27034_6_gram28_right 0 0 0 11 (-6481630627070) false = box27034_6_gram30_left := by decide +kernel

private def box27034_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram28_right 0 0 0 11 (-6481630627070) true).map Grid.toRows)
private def box27034_6_gram30_right : Option (Grid 12) := box27034_6_gram30_rightRows.map Grid.ofRows
private theorem box27034_6_gram30_right_eq : splitChild? row27034Orientation.signs box27034_6_gram28_right 0 0 0 11 (-6481630627070) true = box27034_6_gram30_right := by decide +kernel

private def box27034_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram30_left.bind (run row27034Orientation.signs 7 0x9043936463406310614061b0b260))).map Grid.toRows)
private def box27034_6_gram31_run0 : Option (Grid 12) := box27034_6_gram31_run0Rows.map Grid.ofRows
private theorem box27034_6_gram31_run0_eq : (box27034_6_gram30_left.bind (run row27034Orientation.signs 7 0x9043936463406310614061b0b260)) = box27034_6_gram31_run0 := by decide +kernel

private theorem box27034_6_gram31_run : box27034_6_gram30_left.bind (run row27034Orientation.signs 7 0x9043936463406310614061b0b260) = box27034_6_gram31_run0 :=
  box27034_6_gram31_run0_eq

private def box27034_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram31_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27034_6_gram31_left : Option (Grid 12) := box27034_6_gram31_leftRows.map Grid.ofRows
private theorem box27034_6_gram31_left_eq : splitChild? row27034Orientation.signs box27034_6_gram31_run0 0 0 4 6 (-183085206186910) false = box27034_6_gram31_left := by decide +kernel

private def box27034_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram31_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27034_6_gram31_right : Option (Grid 12) := box27034_6_gram31_rightRows.map Grid.ofRows
private theorem box27034_6_gram31_right_eq : splitChild? row27034Orientation.signs box27034_6_gram31_run0 0 0 4 6 (-183085206186910) true = box27034_6_gram31_right := by decide +kernel

private def box27034_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram31_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460))).map Grid.toRows)
private def box27034_6_gram32_run0 : Option (Grid 12) := box27034_6_gram32_run0Rows.map Grid.ofRows
private theorem box27034_6_gram32_run0_eq : (box27034_6_gram31_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460)) = box27034_6_gram32_run0 := by decide +kernel

private theorem box27034_6_gram32_run : box27034_6_gram31_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460) = box27034_6_gram32_run0 :=
  box27034_6_gram32_run0_eq

def box27034_6_gram32 : Tree 12 := .close 7 0x9064906292b0b96090b4b964b460
private theorem box27034_6_gram32_checked : box27034_6_gram32.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram32_run (by decide +kernel)

private def box27034_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram31_right.bind (run row27034Orientation.signs 4 0x964090b4b964b460))).map Grid.toRows)
private def box27034_6_gram33_run0 : Option (Grid 12) := box27034_6_gram33_run0Rows.map Grid.ofRows
private theorem box27034_6_gram33_run0_eq : (box27034_6_gram31_right.bind (run row27034Orientation.signs 4 0x964090b4b964b460)) = box27034_6_gram33_run0 := by decide +kernel

private theorem box27034_6_gram33_run : box27034_6_gram31_right.bind (run row27034Orientation.signs 4 0x964090b4b964b460) = box27034_6_gram33_run0 :=
  box27034_6_gram33_run0_eq

def box27034_6_gram33 : Tree 12 := .close 4 0x964090b4b964b460
private theorem box27034_6_gram33_checked : box27034_6_gram33.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram33_run (by decide +kernel)

def box27034_6_gram31 : Tree 12 := .split 7 0x9043936463406310614061b0b260 4 6 (-183085206186910) box27034_6_gram32 box27034_6_gram33
private theorem box27034_6_gram31_checked : box27034_6_gram31.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram30_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram31_run box27034_6_gram31_left_eq box27034_6_gram31_right_eq box27034_6_gram32_checked box27034_6_gram33_checked

private def box27034_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram30_right.bind (run row27034Orientation.signs 7 0x904393646310614061b0b460b260))).map Grid.toRows)
private def box27034_6_gram34_run0 : Option (Grid 12) := box27034_6_gram34_run0Rows.map Grid.ofRows
private theorem box27034_6_gram34_run0_eq : (box27034_6_gram30_right.bind (run row27034Orientation.signs 7 0x904393646310614061b0b460b260)) = box27034_6_gram34_run0 := by decide +kernel

private theorem box27034_6_gram34_run : box27034_6_gram30_right.bind (run row27034Orientation.signs 7 0x904393646310614061b0b460b260) = box27034_6_gram34_run0 :=
  box27034_6_gram34_run0_eq

private def box27034_6_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram34_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27034_6_gram34_left : Option (Grid 12) := box27034_6_gram34_leftRows.map Grid.ofRows
private theorem box27034_6_gram34_left_eq : splitChild? row27034Orientation.signs box27034_6_gram34_run0 0 0 4 6 (-183085206186910) false = box27034_6_gram34_left := by decide +kernel

private def box27034_6_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram34_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27034_6_gram34_right : Option (Grid 12) := box27034_6_gram34_rightRows.map Grid.ofRows
private theorem box27034_6_gram34_right_eq : splitChild? row27034Orientation.signs box27034_6_gram34_run0 0 0 4 6 (-183085206186910) true = box27034_6_gram34_right := by decide +kernel

private def box27034_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram34_left.bind (run row27034Orientation.signs 5 0x906292b0b96090b4b964))).map Grid.toRows)
private def box27034_6_gram35_run0 : Option (Grid 12) := box27034_6_gram35_run0Rows.map Grid.ofRows
private theorem box27034_6_gram35_run0_eq : (box27034_6_gram34_left.bind (run row27034Orientation.signs 5 0x906292b0b96090b4b964)) = box27034_6_gram35_run0 := by decide +kernel

private theorem box27034_6_gram35_run : box27034_6_gram34_left.bind (run row27034Orientation.signs 5 0x906292b0b96090b4b964) = box27034_6_gram35_run0 :=
  box27034_6_gram35_run0_eq

def box27034_6_gram35 : Tree 12 := .close 5 0x906292b0b96090b4b964
private theorem box27034_6_gram35_checked : box27034_6_gram35.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram34_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram35_run (by decide +kernel)

private def box27034_6_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram34_right.bind (run row27034Orientation.signs 3 0xb094b964b460))).map Grid.toRows)
private def box27034_6_gram36_run0 : Option (Grid 12) := box27034_6_gram36_run0Rows.map Grid.ofRows
private theorem box27034_6_gram36_run0_eq : (box27034_6_gram34_right.bind (run row27034Orientation.signs 3 0xb094b964b460)) = box27034_6_gram36_run0 := by decide +kernel

private theorem box27034_6_gram36_run : box27034_6_gram34_right.bind (run row27034Orientation.signs 3 0xb094b964b460) = box27034_6_gram36_run0 :=
  box27034_6_gram36_run0_eq

def box27034_6_gram36 : Tree 12 := .close 3 0xb094b964b460
private theorem box27034_6_gram36_checked : box27034_6_gram36.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram34_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram36_run (by decide +kernel)

def box27034_6_gram34 : Tree 12 := .split 7 0x904393646310614061b0b460b260 4 6 (-183085206186910) box27034_6_gram35 box27034_6_gram36
private theorem box27034_6_gram34_checked : box27034_6_gram34.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram30_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram34_run box27034_6_gram34_left_eq box27034_6_gram34_right_eq box27034_6_gram35_checked box27034_6_gram36_checked

def box27034_6_gram30 : Tree 12 := .split 0 0x0 0 11 (-6481630627070) box27034_6_gram31 box27034_6_gram34
private theorem box27034_6_gram30_checked : box27034_6_gram30.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram28_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram30_run box27034_6_gram30_left_eq box27034_6_gram30_right_eq box27034_6_gram31_checked box27034_6_gram34_checked

def box27034_6_gram28 : Tree 12 := .split 2 0xb4966140 0 6 (53788999367076) box27034_6_gram29 box27034_6_gram30
private theorem box27034_6_gram28_checked : box27034_6_gram28.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram27_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram28_run box27034_6_gram28_left_eq box27034_6_gram28_right_eq box27034_6_gram29_checked box27034_6_gram30_checked

private def box27034_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram27_right.bind (run row27034Orientation.signs 3 0x61b0b140b460))).map Grid.toRows)
private def box27034_6_gram37_run0 : Option (Grid 12) := box27034_6_gram37_run0Rows.map Grid.ofRows
private theorem box27034_6_gram37_run0_eq : (box27034_6_gram27_right.bind (run row27034Orientation.signs 3 0x61b0b140b460)) = box27034_6_gram37_run0 := by decide +kernel

private theorem box27034_6_gram37_run : box27034_6_gram27_right.bind (run row27034Orientation.signs 3 0x61b0b140b460) = box27034_6_gram37_run0 :=
  box27034_6_gram37_run0_eq

private def box27034_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram37_run0 0 0 0 6 (53788999367076) false).map Grid.toRows)
private def box27034_6_gram37_left : Option (Grid 12) := box27034_6_gram37_leftRows.map Grid.ofRows
private theorem box27034_6_gram37_left_eq : splitChild? row27034Orientation.signs box27034_6_gram37_run0 0 0 0 6 (53788999367076) false = box27034_6_gram37_left := by decide +kernel

private def box27034_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram37_run0 0 0 0 6 (53788999367076) true).map Grid.toRows)
private def box27034_6_gram37_right : Option (Grid 12) := box27034_6_gram37_rightRows.map Grid.ofRows
private theorem box27034_6_gram37_right_eq : splitChild? row27034Orientation.signs box27034_6_gram37_run0 0 0 0 6 (53788999367076) true = box27034_6_gram37_right := by decide +kernel

private def box27034_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram37_left.bind (run row27034Orientation.signs 12 0xb09690b4b9649043b94064b990b6936464b0b46063406310))).map Grid.toRows)
private def box27034_6_gram38_run0 : Option (Grid 12) := box27034_6_gram38_run0Rows.map Grid.ofRows
private theorem box27034_6_gram38_run0_eq : (box27034_6_gram37_left.bind (run row27034Orientation.signs 12 0xb09690b4b9649043b94064b990b6936464b0b46063406310)) = box27034_6_gram38_run0 := by decide +kernel

private theorem box27034_6_gram38_run : box27034_6_gram37_left.bind (run row27034Orientation.signs 12 0xb09690b4b9649043b94064b990b6936464b0b46063406310) = box27034_6_gram38_run0 :=
  box27034_6_gram38_run0_eq

def box27034_6_gram38 : Tree 12 := .close 12 0xb09690b4b9649043b94064b990b6936464b0b46063406310
private theorem box27034_6_gram38_checked : box27034_6_gram38.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram37_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram38_run (by decide +kernel)

private def box27034_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram37_right.bind (run row27034Orientation.signs 4 0x9043936463406310))).map Grid.toRows)
private def box27034_6_gram39_run0 : Option (Grid 12) := box27034_6_gram39_run0Rows.map Grid.ofRows
private theorem box27034_6_gram39_run0_eq : (box27034_6_gram37_right.bind (run row27034Orientation.signs 4 0x9043936463406310)) = box27034_6_gram39_run0 := by decide +kernel

private theorem box27034_6_gram39_run : box27034_6_gram37_right.bind (run row27034Orientation.signs 4 0x9043936463406310) = box27034_6_gram39_run0 :=
  box27034_6_gram39_run0_eq

private def box27034_6_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram39_run0 0 0 0 11 (-6481630627070) false).map Grid.toRows)
private def box27034_6_gram39_left : Option (Grid 12) := box27034_6_gram39_leftRows.map Grid.ofRows
private theorem box27034_6_gram39_left_eq : splitChild? row27034Orientation.signs box27034_6_gram39_run0 0 0 0 11 (-6481630627070) false = box27034_6_gram39_left := by decide +kernel

private def box27034_6_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram39_run0 0 0 0 11 (-6481630627070) true).map Grid.toRows)
private def box27034_6_gram39_right : Option (Grid 12) := box27034_6_gram39_rightRows.map Grid.ofRows
private theorem box27034_6_gram39_right_eq : splitChild? row27034Orientation.signs box27034_6_gram39_run0 0 0 0 11 (-6481630627070) true = box27034_6_gram39_right := by decide +kernel

private def box27034_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram39_left.bind (run row27034Orientation.signs 27 0x9064905395b064b0b94090b6b496b9409062925395415260504165b054b052b0504154b0504154b0504154b050b132b0b260b340b140))).map Grid.toRows)
private def box27034_6_gram40_run0 : Option (Grid 12) := box27034_6_gram40_run0Rows.map Grid.ofRows
private theorem box27034_6_gram40_run0_eq : (box27034_6_gram39_left.bind (run row27034Orientation.signs 27 0x9064905395b064b0b94090b6b496b9409062925395415260504165b054b052b0504154b0504154b0504154b050b132b0b260b340b140)) = box27034_6_gram40_run0 := by decide +kernel

private theorem box27034_6_gram40_run : box27034_6_gram39_left.bind (run row27034Orientation.signs 27 0x9064905395b064b0b94090b6b496b9409062925395415260504165b054b052b0504154b0504154b0504154b050b132b0b260b340b140) = box27034_6_gram40_run0 :=
  box27034_6_gram40_run0_eq

def box27034_6_gram40 : Tree 12 := .close 27 0x9064905395b064b0b94090b6b496b9409062925395415260504165b054b052b0504154b0504154b0504154b050b132b0b260b340b140
private theorem box27034_6_gram40_checked : box27034_6_gram40.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram39_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram40_run (by decide +kernel)

private def box27034_6_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram39_right.bind (run row27034Orientation.signs 8 0x429692b3b96332b0b34042b0b460b260))).map Grid.toRows)
private def box27034_6_gram41_run0 : Option (Grid 12) := box27034_6_gram41_run0Rows.map Grid.ofRows
private theorem box27034_6_gram41_run0_eq : (box27034_6_gram39_right.bind (run row27034Orientation.signs 8 0x429692b3b96332b0b34042b0b460b260)) = box27034_6_gram41_run0 := by decide +kernel

private theorem box27034_6_gram41_run : box27034_6_gram39_right.bind (run row27034Orientation.signs 8 0x429692b3b96332b0b34042b0b460b260) = box27034_6_gram41_run0 :=
  box27034_6_gram41_run0_eq

def box27034_6_gram41 : Tree 12 := .close 8 0x429692b3b96332b0b34042b0b460b260
private theorem box27034_6_gram41_checked : box27034_6_gram41.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram39_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram41_run (by decide +kernel)

def box27034_6_gram39 : Tree 12 := .split 4 0x9043936463406310 0 11 (-6481630627070) box27034_6_gram40 box27034_6_gram41
private theorem box27034_6_gram39_checked : box27034_6_gram39.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram37_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram39_run box27034_6_gram39_left_eq box27034_6_gram39_right_eq box27034_6_gram40_checked box27034_6_gram41_checked

def box27034_6_gram37 : Tree 12 := .split 3 0x61b0b140b460 0 6 (53788999367076) box27034_6_gram38 box27034_6_gram39
private theorem box27034_6_gram37_checked : box27034_6_gram37.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram27_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram37_run box27034_6_gram37_left_eq box27034_6_gram37_right_eq box27034_6_gram38_checked box27034_6_gram39_checked

def box27034_6_gram27 : Tree 12 := .split 2 0x61b0b410 4 6 (-159796477886777) box27034_6_gram28 box27034_6_gram37
private theorem box27034_6_gram27_checked : box27034_6_gram27.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram27_run box27034_6_gram27_left_eq box27034_6_gram27_right_eq box27034_6_gram28_checked box27034_6_gram37_checked

def box27034_6_gram7 : Tree 12 := .split 2 0x90626140 0 11 (-30132248973082) box27034_6_gram8 box27034_6_gram27
private theorem box27034_6_gram7_checked : box27034_6_gram7.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram7_run box27034_6_gram7_left_eq box27034_6_gram7_right_eq box27034_6_gram8_checked box27034_6_gram27_checked

private theorem box27034_6_gram42_run : box27034_6_gram6_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram6_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram6_right

private def box27034_6_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram6_right 0 0 0 11 (-30132248973082) false).map Grid.toRows)
private def box27034_6_gram42_left : Option (Grid 12) := box27034_6_gram42_leftRows.map Grid.ofRows
private theorem box27034_6_gram42_left_eq : splitChild? row27034Orientation.signs box27034_6_gram6_right 0 0 0 11 (-30132248973082) false = box27034_6_gram42_left := by decide +kernel

private def box27034_6_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram6_right 0 0 0 11 (-30132248973082) true).map Grid.toRows)
private def box27034_6_gram42_right : Option (Grid 12) := box27034_6_gram42_rightRows.map Grid.ofRows
private theorem box27034_6_gram42_right_eq : splitChild? row27034Orientation.signs box27034_6_gram6_right 0 0 0 11 (-30132248973082) true = box27034_6_gram42_right := by decide +kernel

private def box27034_6_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram42_left.bind (run row27034Orientation.signs 9 0xb460631060b2b260614060b261b0b410b210))).map Grid.toRows)
private def box27034_6_gram43_run0 : Option (Grid 12) := box27034_6_gram43_run0Rows.map Grid.ofRows
private theorem box27034_6_gram43_run0_eq : (box27034_6_gram42_left.bind (run row27034Orientation.signs 9 0xb460631060b2b260614060b261b0b410b210)) = box27034_6_gram43_run0 := by decide +kernel

private theorem box27034_6_gram43_run : box27034_6_gram42_left.bind (run row27034Orientation.signs 9 0xb460631060b2b260614060b261b0b410b210) = box27034_6_gram43_run0 :=
  box27034_6_gram43_run0_eq

private def box27034_6_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram43_run0 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box27034_6_gram43_left : Option (Grid 12) := box27034_6_gram43_leftRows.map Grid.ofRows
private theorem box27034_6_gram43_left_eq : splitChild? row27034Orientation.signs box27034_6_gram43_run0 0 0 4 6 (-159796477886777) false = box27034_6_gram43_left := by decide +kernel

private def box27034_6_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram43_run0 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box27034_6_gram43_right : Option (Grid 12) := box27034_6_gram43_rightRows.map Grid.ofRows
private theorem box27034_6_gram43_right_eq : splitChild? row27034Orientation.signs box27034_6_gram43_run0 0 0 4 6 (-159796477886777) true = box27034_6_gram43_right := by decide +kernel

private def box27034_6_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram43_left.bind (run row27034Orientation.signs 16 0xb094906292b191b0b94060b2906292b690b4b2612160b140614090b6b964b460))).map Grid.toRows)
private def box27034_6_gram44_run0 : Option (Grid 12) := box27034_6_gram44_run0Rows.map Grid.ofRows
private theorem box27034_6_gram44_run0_eq : (box27034_6_gram43_left.bind (run row27034Orientation.signs 16 0xb094906292b191b0b94060b2906292b690b4b2612160b140614090b6b964b460)) = box27034_6_gram44_run0 := by decide +kernel

private theorem box27034_6_gram44_run : box27034_6_gram43_left.bind (run row27034Orientation.signs 16 0xb094906292b191b0b94060b2906292b690b4b2612160b140614090b6b964b460) = box27034_6_gram44_run0 :=
  box27034_6_gram44_run0_eq

def box27034_6_gram44 : Tree 12 := .close 16 0xb094906292b191b0b94060b2906292b690b4b2612160b140614090b6b964b460
private theorem box27034_6_gram44_checked : box27034_6_gram44.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram43_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram44_run (by decide +kernel)

private theorem box27034_6_gram45_run : box27034_6_gram43_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram43_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram43_right

private def box27034_6_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram43_right 0 0 0 11 (-53782867319095) false).map Grid.toRows)
private def box27034_6_gram45_left : Option (Grid 12) := box27034_6_gram45_leftRows.map Grid.ofRows
private theorem box27034_6_gram45_left_eq : splitChild? row27034Orientation.signs box27034_6_gram43_right 0 0 0 11 (-53782867319095) false = box27034_6_gram45_left := by decide +kernel

private def box27034_6_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram43_right 0 0 0 11 (-53782867319095) true).map Grid.toRows)
private def box27034_6_gram45_right : Option (Grid 12) := box27034_6_gram45_rightRows.map Grid.ofRows
private theorem box27034_6_gram45_right_eq : splitChild? row27034Orientation.signs box27034_6_gram43_right 0 0 0 11 (-53782867319095) true = box27034_6_gram45_right := by decide +kernel

private def box27034_6_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram45_left.bind (run row27034Orientation.signs 13 0xb08484b0b480b460843080b484b360b2b460b260b340b410b310))).map Grid.toRows)
private def box27034_6_gram46_run0 : Option (Grid 12) := box27034_6_gram46_run0Rows.map Grid.ofRows
private theorem box27034_6_gram46_run0_eq : (box27034_6_gram45_left.bind (run row27034Orientation.signs 13 0xb08484b0b480b460843080b484b360b2b460b260b340b410b310)) = box27034_6_gram46_run0 := by decide +kernel

private theorem box27034_6_gram46_run : box27034_6_gram45_left.bind (run row27034Orientation.signs 13 0xb08484b0b480b460843080b484b360b2b460b260b340b410b310) = box27034_6_gram46_run0 :=
  box27034_6_gram46_run0_eq

def box27034_6_gram46 : Tree 12 := .close 13 0xb08484b0b480b460843080b484b360b2b460b260b340b410b310
private theorem box27034_6_gram46_checked : box27034_6_gram46.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram45_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram46_run (by decide +kernel)

private def box27034_6_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram45_right.bind (run row27034Orientation.signs 9 0xb260904360b2b260936460b221b0b260b410))).map Grid.toRows)
private def box27034_6_gram47_run0 : Option (Grid 12) := box27034_6_gram47_run0Rows.map Grid.ofRows
private theorem box27034_6_gram47_run0_eq : (box27034_6_gram45_right.bind (run row27034Orientation.signs 9 0xb260904360b2b260936460b221b0b260b410)) = box27034_6_gram47_run0 := by decide +kernel

private theorem box27034_6_gram47_run : box27034_6_gram45_right.bind (run row27034Orientation.signs 9 0xb260904360b2b260936460b221b0b260b410) = box27034_6_gram47_run0 :=
  box27034_6_gram47_run0_eq

private def box27034_6_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram47_run0 0 0 4 6 (-136507749586644) false).map Grid.toRows)
private def box27034_6_gram47_left : Option (Grid 12) := box27034_6_gram47_leftRows.map Grid.ofRows
private theorem box27034_6_gram47_left_eq : splitChild? row27034Orientation.signs box27034_6_gram47_run0 0 0 4 6 (-136507749586644) false = box27034_6_gram47_left := by decide +kernel

private def box27034_6_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram47_run0 0 0 4 6 (-136507749586644) true).map Grid.toRows)
private def box27034_6_gram47_right : Option (Grid 12) := box27034_6_gram47_rightRows.map Grid.ofRows
private theorem box27034_6_gram47_right_eq : splitChild? row27034Orientation.signs box27034_6_gram47_run0 0 0 4 6 (-136507749586644) true = box27034_6_gram47_right := by decide +kernel

private def box27034_6_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram47_left.bind (run row27034Orientation.signs 11 0x9062923191b0321090b4b9649364b460216063406140))).map Grid.toRows)
private def box27034_6_gram48_run0 : Option (Grid 12) := box27034_6_gram48_run0Rows.map Grid.ofRows
private theorem box27034_6_gram48_run0_eq : (box27034_6_gram47_left.bind (run row27034Orientation.signs 11 0x9062923191b0321090b4b9649364b460216063406140)) = box27034_6_gram48_run0 := by decide +kernel

private theorem box27034_6_gram48_run : box27034_6_gram47_left.bind (run row27034Orientation.signs 11 0x9062923191b0321090b4b9649364b460216063406140) = box27034_6_gram48_run0 :=
  box27034_6_gram48_run0_eq

def box27034_6_gram48 : Tree 12 := .close 11 0x9062923191b0321090b4b9649364b460216063406140
private theorem box27034_6_gram48_checked : box27034_6_gram48.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram47_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram48_run (by decide +kernel)

private def box27034_6_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram47_right.bind (run row27034Orientation.signs 5 0xb0949064906292b6b964))).map Grid.toRows)
private def box27034_6_gram49_run0 : Option (Grid 12) := box27034_6_gram49_run0Rows.map Grid.ofRows
private theorem box27034_6_gram49_run0_eq : (box27034_6_gram47_right.bind (run row27034Orientation.signs 5 0xb0949064906292b6b964)) = box27034_6_gram49_run0 := by decide +kernel

private theorem box27034_6_gram49_run : box27034_6_gram47_right.bind (run row27034Orientation.signs 5 0xb0949064906292b6b964) = box27034_6_gram49_run0 :=
  box27034_6_gram49_run0_eq

def box27034_6_gram49 : Tree 12 := .close 5 0xb0949064906292b6b964
private theorem box27034_6_gram49_checked : box27034_6_gram49.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram47_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram49_run (by decide +kernel)

def box27034_6_gram47 : Tree 12 := .split 9 0xb260904360b2b260936460b221b0b260b410 4 6 (-136507749586644) box27034_6_gram48 box27034_6_gram49
private theorem box27034_6_gram47_checked : box27034_6_gram47.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram45_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram47_run box27034_6_gram47_left_eq box27034_6_gram47_right_eq box27034_6_gram48_checked box27034_6_gram49_checked

def box27034_6_gram45 : Tree 12 := .split 0 0x0 0 11 (-53782867319095) box27034_6_gram46 box27034_6_gram47
private theorem box27034_6_gram45_checked : box27034_6_gram45.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram43_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram45_run box27034_6_gram45_left_eq box27034_6_gram45_right_eq box27034_6_gram46_checked box27034_6_gram47_checked

def box27034_6_gram43 : Tree 12 := .split 9 0xb460631060b2b260614060b261b0b410b210 4 6 (-159796477886777) box27034_6_gram44 box27034_6_gram45
private theorem box27034_6_gram43_checked : box27034_6_gram43.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram42_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram43_run box27034_6_gram43_left_eq box27034_6_gram43_right_eq box27034_6_gram44_checked box27034_6_gram45_checked

private def box27034_6_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram42_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_6_gram50_run0 : Option (Grid 12) := box27034_6_gram50_run0Rows.map Grid.ofRows
private theorem box27034_6_gram50_run0_eq : (box27034_6_gram42_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_6_gram50_run0 := by decide +kernel

private theorem box27034_6_gram50_run : box27034_6_gram42_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_6_gram50_run0 :=
  box27034_6_gram50_run0_eq

private def box27034_6_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram50_run0 0 0 4 6 (-159796477886777) false).map Grid.toRows)
private def box27034_6_gram50_left : Option (Grid 12) := box27034_6_gram50_leftRows.map Grid.ofRows
private theorem box27034_6_gram50_left_eq : splitChild? row27034Orientation.signs box27034_6_gram50_run0 0 0 4 6 (-159796477886777) false = box27034_6_gram50_left := by decide +kernel

private def box27034_6_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram50_run0 0 0 4 6 (-159796477886777) true).map Grid.toRows)
private def box27034_6_gram50_right : Option (Grid 12) := box27034_6_gram50_rightRows.map Grid.ofRows
private theorem box27034_6_gram50_right_eq : splitChild? row27034Orientation.signs box27034_6_gram50_run0 0 0 4 6 (-159796477886777) true = box27034_6_gram50_right := by decide +kernel

private def box27034_6_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram50_left.bind (run row27034Orientation.signs 3 0x42b6b4966394))).map Grid.toRows)
private def box27034_6_gram51_run0 : Option (Grid 12) := box27034_6_gram51_run0Rows.map Grid.ofRows
private theorem box27034_6_gram51_run0_eq : (box27034_6_gram50_left.bind (run row27034Orientation.signs 3 0x42b6b4966394)) = box27034_6_gram51_run0 := by decide +kernel

private theorem box27034_6_gram51_run : box27034_6_gram50_left.bind (run row27034Orientation.signs 3 0x42b6b4966394) = box27034_6_gram51_run0 :=
  box27034_6_gram51_run0_eq

private def box27034_6_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram51_run0 0 0 0 6 (120568026779268) false).map Grid.toRows)
private def box27034_6_gram51_left : Option (Grid 12) := box27034_6_gram51_leftRows.map Grid.ofRows
private theorem box27034_6_gram51_left_eq : splitChild? row27034Orientation.signs box27034_6_gram51_run0 0 0 0 6 (120568026779268) false = box27034_6_gram51_left := by decide +kernel

private def box27034_6_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram51_run0 0 0 0 6 (120568026779268) true).map Grid.toRows)
private def box27034_6_gram51_right : Option (Grid 12) := box27034_6_gram51_rightRows.map Grid.ofRows
private theorem box27034_6_gram51_right_eq : splitChild? row27034Orientation.signs box27034_6_gram51_run0 0 0 0 6 (120568026779268) true = box27034_6_gram51_right := by decide +kernel

private def box27034_6_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram51_left.bind (run row27034Orientation.signs 3 0x936490626340))).map Grid.toRows)
private def box27034_6_gram52_run0 : Option (Grid 12) := box27034_6_gram52_run0Rows.map Grid.ofRows
private theorem box27034_6_gram52_run0_eq : (box27034_6_gram51_left.bind (run row27034Orientation.signs 3 0x936490626340)) = box27034_6_gram52_run0 := by decide +kernel

private theorem box27034_6_gram52_run : box27034_6_gram51_left.bind (run row27034Orientation.signs 3 0x936490626340) = box27034_6_gram52_run0 :=
  box27034_6_gram52_run0_eq

private def box27034_6_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram52_run0 0 0 0 11 (-6481630627070) false).map Grid.toRows)
private def box27034_6_gram52_left : Option (Grid 12) := box27034_6_gram52_leftRows.map Grid.ofRows
private theorem box27034_6_gram52_left_eq : splitChild? row27034Orientation.signs box27034_6_gram52_run0 0 0 0 11 (-6481630627070) false = box27034_6_gram52_left := by decide +kernel

private def box27034_6_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram52_run0 0 0 0 11 (-6481630627070) true).map Grid.toRows)
private def box27034_6_gram52_right : Option (Grid 12) := box27034_6_gram52_rightRows.map Grid.ofRows
private theorem box27034_6_gram52_right_eq : splitChild? row27034Orientation.signs box27034_6_gram52_run0 0 0 0 11 (-6481630627070) true = box27034_6_gram52_right := by decide +kernel

private def box27034_6_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram52_left.bind (run row27034Orientation.signs 3 0x9043b260b410))).map Grid.toRows)
private def box27034_6_gram53_run0 : Option (Grid 12) := box27034_6_gram53_run0Rows.map Grid.ofRows
private theorem box27034_6_gram53_run0_eq : (box27034_6_gram52_left.bind (run row27034Orientation.signs 3 0x9043b260b410)) = box27034_6_gram53_run0 := by decide +kernel

private theorem box27034_6_gram53_run : box27034_6_gram52_left.bind (run row27034Orientation.signs 3 0x9043b260b410) = box27034_6_gram53_run0 :=
  box27034_6_gram53_run0_eq

private def box27034_6_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram53_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27034_6_gram53_left : Option (Grid 12) := box27034_6_gram53_leftRows.map Grid.ofRows
private theorem box27034_6_gram53_left_eq : splitChild? row27034Orientation.signs box27034_6_gram53_run0 0 0 4 6 (-183085206186910) false = box27034_6_gram53_left := by decide +kernel

private def box27034_6_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram53_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27034_6_gram53_right : Option (Grid 12) := box27034_6_gram53_rightRows.map Grid.ofRows
private theorem box27034_6_gram53_right_eq : splitChild? row27034Orientation.signs box27034_6_gram53_run0 0 0 4 6 (-183085206186910) true = box27034_6_gram53_right := by decide +kernel

private def box27034_6_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram53_left.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460))).map Grid.toRows)
private def box27034_6_gram54_run0 : Option (Grid 12) := box27034_6_gram54_run0Rows.map Grid.ofRows
private theorem box27034_6_gram54_run0_eq : (box27034_6_gram53_left.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460)) = box27034_6_gram54_run0 := by decide +kernel

private theorem box27034_6_gram54_run : box27034_6_gram53_left.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460) = box27034_6_gram54_run0 :=
  box27034_6_gram54_run0_eq

def box27034_6_gram54 : Tree 12 := .close 6 0xb960b92092b690b4b964b460
private theorem box27034_6_gram54_checked : box27034_6_gram54.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram53_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram54_run (by decide +kernel)

private def box27034_6_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram53_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964))).map Grid.toRows)
private def box27034_6_gram55_run0 : Option (Grid 12) := box27034_6_gram55_run0Rows.map Grid.ofRows
private theorem box27034_6_gram55_run0_eq : (box27034_6_gram53_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964)) = box27034_6_gram55_run0 := by decide +kernel

private theorem box27034_6_gram55_run : box27034_6_gram53_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964) = box27034_6_gram55_run0 :=
  box27034_6_gram55_run0_eq

def box27034_6_gram55 : Tree 12 := .close 5 0x906292b092b690b4b964
private theorem box27034_6_gram55_checked : box27034_6_gram55.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram53_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram55_run (by decide +kernel)

def box27034_6_gram53 : Tree 12 := .split 3 0x9043b260b410 4 6 (-183085206186910) box27034_6_gram54 box27034_6_gram55
private theorem box27034_6_gram53_checked : box27034_6_gram53.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram52_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram53_run box27034_6_gram53_left_eq box27034_6_gram53_right_eq box27034_6_gram54_checked box27034_6_gram55_checked

private def box27034_6_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram52_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_6_gram56_run0 : Option (Grid 12) := box27034_6_gram56_run0Rows.map Grid.ofRows
private theorem box27034_6_gram56_run0_eq : (box27034_6_gram52_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_6_gram56_run0 := by decide +kernel

private theorem box27034_6_gram56_run : box27034_6_gram52_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_6_gram56_run0 :=
  box27034_6_gram56_run0_eq

private def box27034_6_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram56_run0 0 0 4 6 (-183085206186910) false).map Grid.toRows)
private def box27034_6_gram56_left : Option (Grid 12) := box27034_6_gram56_leftRows.map Grid.ofRows
private theorem box27034_6_gram56_left_eq : splitChild? row27034Orientation.signs box27034_6_gram56_run0 0 0 4 6 (-183085206186910) false = box27034_6_gram56_left := by decide +kernel

private def box27034_6_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram56_run0 0 0 4 6 (-183085206186910) true).map Grid.toRows)
private def box27034_6_gram56_right : Option (Grid 12) := box27034_6_gram56_rightRows.map Grid.ofRows
private theorem box27034_6_gram56_right_eq : splitChild? row27034Orientation.signs box27034_6_gram56_run0 0 0 4 6 (-183085206186910) true = box27034_6_gram56_right := by decide +kernel

private def box27034_6_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram56_left.bind (run row27034Orientation.signs 7 0xb094b964906292b6b496b964b460))).map Grid.toRows)
private def box27034_6_gram57_run0 : Option (Grid 12) := box27034_6_gram57_run0Rows.map Grid.ofRows
private theorem box27034_6_gram57_run0_eq : (box27034_6_gram56_left.bind (run row27034Orientation.signs 7 0xb094b964906292b6b496b964b460)) = box27034_6_gram57_run0 := by decide +kernel

private theorem box27034_6_gram57_run : box27034_6_gram56_left.bind (run row27034Orientation.signs 7 0xb094b964906292b6b496b964b460) = box27034_6_gram57_run0 :=
  box27034_6_gram57_run0_eq

def box27034_6_gram57 : Tree 12 := .close 7 0xb094b964906292b6b496b964b460
private theorem box27034_6_gram57_checked : box27034_6_gram57.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram56_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram57_run (by decide +kernel)

private def box27034_6_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram56_right.bind (run row27034Orientation.signs 8 0xb960b92092b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_6_gram58_run0 : Option (Grid 12) := box27034_6_gram58_run0Rows.map Grid.ofRows
private theorem box27034_6_gram58_run0_eq : (box27034_6_gram56_right.bind (run row27034Orientation.signs 8 0xb960b92092b690b4b9649063b4606340)) = box27034_6_gram58_run0 := by decide +kernel

private theorem box27034_6_gram58_run : box27034_6_gram56_right.bind (run row27034Orientation.signs 8 0xb960b92092b690b4b9649063b4606340) = box27034_6_gram58_run0 :=
  box27034_6_gram58_run0_eq

def box27034_6_gram58 : Tree 12 := .close 8 0xb960b92092b690b4b9649063b4606340
private theorem box27034_6_gram58_checked : box27034_6_gram58.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram56_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram58_run (by decide +kernel)

def box27034_6_gram56 : Tree 12 := .split 1 0xb260 4 6 (-183085206186910) box27034_6_gram57 box27034_6_gram58
private theorem box27034_6_gram56_checked : box27034_6_gram56.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram52_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram56_run box27034_6_gram56_left_eq box27034_6_gram56_right_eq box27034_6_gram57_checked box27034_6_gram58_checked

def box27034_6_gram52 : Tree 12 := .split 3 0x936490626340 0 11 (-6481630627070) box27034_6_gram53 box27034_6_gram56
private theorem box27034_6_gram52_checked : box27034_6_gram52.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram51_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram52_run box27034_6_gram52_left_eq box27034_6_gram52_right_eq box27034_6_gram53_checked box27034_6_gram56_checked

private def box27034_6_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram51_right.bind (run row27034Orientation.signs 8 0x90b6b964906260b2b460b260614060b2))).map Grid.toRows)
private def box27034_6_gram59_run0 : Option (Grid 12) := box27034_6_gram59_run0Rows.map Grid.ofRows
private theorem box27034_6_gram59_run0_eq : (box27034_6_gram51_right.bind (run row27034Orientation.signs 8 0x90b6b964906260b2b460b260614060b2)) = box27034_6_gram59_run0 := by decide +kernel

private theorem box27034_6_gram59_run : box27034_6_gram51_right.bind (run row27034Orientation.signs 8 0x90b6b964906260b2b460b260614060b2) = box27034_6_gram59_run0 :=
  box27034_6_gram59_run0_eq

private def box27034_6_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram59_run0 0 0 0 11 (-6481630627070) false).map Grid.toRows)
private def box27034_6_gram59_left : Option (Grid 12) := box27034_6_gram59_leftRows.map Grid.ofRows
private theorem box27034_6_gram59_left_eq : splitChild? row27034Orientation.signs box27034_6_gram59_run0 0 0 0 11 (-6481630627070) false = box27034_6_gram59_left := by decide +kernel

private def box27034_6_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram59_run0 0 0 0 11 (-6481630627070) true).map Grid.toRows)
private def box27034_6_gram59_right : Option (Grid 12) := box27034_6_gram59_rightRows.map Grid.ofRows
private theorem box27034_6_gram59_right_eq : splitChild? row27034Orientation.signs box27034_6_gram59_run0 0 0 0 11 (-6481630627070) true = box27034_6_gram59_right := by decide +kernel

private def box27034_6_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram59_left.bind (run row27034Orientation.signs 27 0xb942b961b2614231b92192b042b091b021b0b290b960b26021609240b140614090b4b96460b2b26142b061b021b0b460b260b140b410))).map Grid.toRows)
private def box27034_6_gram60_run0 : Option (Grid 12) := box27034_6_gram60_run0Rows.map Grid.ofRows
private theorem box27034_6_gram60_run0_eq : (box27034_6_gram59_left.bind (run row27034Orientation.signs 27 0xb942b961b2614231b92192b042b091b021b0b290b960b26021609240b140614090b4b96460b2b26142b061b021b0b460b260b140b410)) = box27034_6_gram60_run0 := by decide +kernel

private theorem box27034_6_gram60_run : box27034_6_gram59_left.bind (run row27034Orientation.signs 27 0xb942b961b2614231b92192b042b091b021b0b290b960b26021609240b140614090b4b96460b2b26142b061b021b0b460b260b140b410) = box27034_6_gram60_run0 :=
  box27034_6_gram60_run0_eq

def box27034_6_gram60 : Tree 12 := .close 27 0xb942b961b2614231b92192b042b091b021b0b290b960b26021609240b140614090b4b96460b2b26142b061b021b0b460b260b140b410
private theorem box27034_6_gram60_checked : box27034_6_gram60.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram59_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram60_run (by decide +kernel)

private def box27034_6_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram59_right.bind (run row27034Orientation.signs 10 0xb940b42042969062924090b4b96442b0b260b410))).map Grid.toRows)
private def box27034_6_gram61_run0 : Option (Grid 12) := box27034_6_gram61_run0Rows.map Grid.ofRows
private theorem box27034_6_gram61_run0_eq : (box27034_6_gram59_right.bind (run row27034Orientation.signs 10 0xb940b42042969062924090b4b96442b0b260b410)) = box27034_6_gram61_run0 := by decide +kernel

private theorem box27034_6_gram61_run : box27034_6_gram59_right.bind (run row27034Orientation.signs 10 0xb940b42042969062924090b4b96442b0b260b410) = box27034_6_gram61_run0 :=
  box27034_6_gram61_run0_eq

def box27034_6_gram61 : Tree 12 := .close 10 0xb940b42042969062924090b4b96442b0b260b410
private theorem box27034_6_gram61_checked : box27034_6_gram61.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram59_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram61_run (by decide +kernel)

def box27034_6_gram59 : Tree 12 := .split 8 0x90b6b964906260b2b460b260614060b2 0 11 (-6481630627070) box27034_6_gram60 box27034_6_gram61
private theorem box27034_6_gram59_checked : box27034_6_gram59.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram51_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram59_run box27034_6_gram59_left_eq box27034_6_gram59_right_eq box27034_6_gram60_checked box27034_6_gram61_checked

def box27034_6_gram51 : Tree 12 := .split 3 0x42b6b4966394 0 6 (120568026779268) box27034_6_gram52 box27034_6_gram59
private theorem box27034_6_gram51_checked : box27034_6_gram51.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram50_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram51_run box27034_6_gram51_left_eq box27034_6_gram51_right_eq box27034_6_gram52_checked box27034_6_gram59_checked

private theorem box27034_6_gram62_run : box27034_6_gram50_right.bind (run row27034Orientation.signs 0 0x0) = box27034_6_gram50_right :=
  run_from_zero row27034Orientation.signs 0 box27034_6_gram50_right

private def box27034_6_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram50_right 0 0 0 6 (120568026779268) false).map Grid.toRows)
private def box27034_6_gram62_left : Option (Grid 12) := box27034_6_gram62_leftRows.map Grid.ofRows
private theorem box27034_6_gram62_left_eq : splitChild? row27034Orientation.signs box27034_6_gram50_right 0 0 0 6 (120568026779268) false = box27034_6_gram62_left := by decide +kernel

private def box27034_6_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram50_right 0 0 0 6 (120568026779268) true).map Grid.toRows)
private def box27034_6_gram62_right : Option (Grid 12) := box27034_6_gram62_rightRows.map Grid.ofRows
private theorem box27034_6_gram62_right_eq : splitChild? row27034Orientation.signs box27034_6_gram50_right 0 0 0 6 (120568026779268) true = box27034_6_gram62_right := by decide +kernel

private def box27034_6_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram62_left.bind (run row27034Orientation.signs 6 0x936463406310906261b06140))).map Grid.toRows)
private def box27034_6_gram63_run0 : Option (Grid 12) := box27034_6_gram63_run0Rows.map Grid.ofRows
private theorem box27034_6_gram63_run0_eq : (box27034_6_gram62_left.bind (run row27034Orientation.signs 6 0x936463406310906261b06140)) = box27034_6_gram63_run0 := by decide +kernel

private theorem box27034_6_gram63_run : box27034_6_gram62_left.bind (run row27034Orientation.signs 6 0x936463406310906261b06140) = box27034_6_gram63_run0 :=
  box27034_6_gram63_run0_eq

private def box27034_6_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram63_run0 0 0 0 11 (-6481630627070) false).map Grid.toRows)
private def box27034_6_gram63_left : Option (Grid 12) := box27034_6_gram63_leftRows.map Grid.ofRows
private theorem box27034_6_gram63_left_eq : splitChild? row27034Orientation.signs box27034_6_gram63_run0 0 0 0 11 (-6481630627070) false = box27034_6_gram63_left := by decide +kernel

private def box27034_6_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram63_run0 0 0 0 11 (-6481630627070) true).map Grid.toRows)
private def box27034_6_gram63_right : Option (Grid 12) := box27034_6_gram63_rightRows.map Grid.ofRows
private theorem box27034_6_gram63_right_eq : splitChild? row27034Orientation.signs box27034_6_gram63_run0 0 0 0 11 (-6481630627070) true = box27034_6_gram63_right := by decide +kernel

private def box27034_6_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram63_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_6_gram64_run0 : Option (Grid 12) := box27034_6_gram64_run0Rows.map Grid.ofRows
private theorem box27034_6_gram64_run0_eq : (box27034_6_gram63_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_6_gram64_run0 := by decide +kernel

private theorem box27034_6_gram64_run : box27034_6_gram63_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_6_gram64_run0 :=
  box27034_6_gram64_run0_eq

private def box27034_6_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram64_run0 0 0 4 6 (-136507749586644) false).map Grid.toRows)
private def box27034_6_gram64_left : Option (Grid 12) := box27034_6_gram64_leftRows.map Grid.ofRows
private theorem box27034_6_gram64_left_eq : splitChild? row27034Orientation.signs box27034_6_gram64_run0 0 0 4 6 (-136507749586644) false = box27034_6_gram64_left := by decide +kernel

private def box27034_6_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram64_run0 0 0 4 6 (-136507749586644) true).map Grid.toRows)
private def box27034_6_gram64_right : Option (Grid 12) := box27034_6_gram64_rightRows.map Grid.ofRows
private theorem box27034_6_gram64_right_eq : splitChild? row27034Orientation.signs box27034_6_gram64_run0 0 0 4 6 (-136507749586644) true = box27034_6_gram64_right := by decide +kernel

private def box27034_6_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram64_left.bind (run row27034Orientation.signs 7 0x906292b0b96090b4b9649063b460))).map Grid.toRows)
private def box27034_6_gram65_run0 : Option (Grid 12) := box27034_6_gram65_run0Rows.map Grid.ofRows
private theorem box27034_6_gram65_run0_eq : (box27034_6_gram64_left.bind (run row27034Orientation.signs 7 0x906292b0b96090b4b9649063b460)) = box27034_6_gram65_run0 := by decide +kernel

private theorem box27034_6_gram65_run : box27034_6_gram64_left.bind (run row27034Orientation.signs 7 0x906292b0b96090b4b9649063b460) = box27034_6_gram65_run0 :=
  box27034_6_gram65_run0_eq

def box27034_6_gram65 : Tree 12 := .close 7 0x906292b0b96090b4b9649063b460
private theorem box27034_6_gram65_checked : box27034_6_gram65.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram64_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram65_run (by decide +kernel)

private def box27034_6_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram64_right.bind (run row27034Orientation.signs 7 0x9064906292b690b4b9649063b460))).map Grid.toRows)
private def box27034_6_gram66_run0 : Option (Grid 12) := box27034_6_gram66_run0Rows.map Grid.ofRows
private theorem box27034_6_gram66_run0_eq : (box27034_6_gram64_right.bind (run row27034Orientation.signs 7 0x9064906292b690b4b9649063b460)) = box27034_6_gram66_run0 := by decide +kernel

private theorem box27034_6_gram66_run : box27034_6_gram64_right.bind (run row27034Orientation.signs 7 0x9064906292b690b4b9649063b460) = box27034_6_gram66_run0 :=
  box27034_6_gram66_run0_eq

def box27034_6_gram66 : Tree 12 := .close 7 0x9064906292b690b4b9649063b460
private theorem box27034_6_gram66_checked : box27034_6_gram66.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram64_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram66_run (by decide +kernel)

def box27034_6_gram64 : Tree 12 := .split 1 0xb260 4 6 (-136507749586644) box27034_6_gram65 box27034_6_gram66
private theorem box27034_6_gram64_checked : box27034_6_gram64.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram63_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram64_run box27034_6_gram64_left_eq box27034_6_gram64_right_eq box27034_6_gram65_checked box27034_6_gram66_checked

private def box27034_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram63_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96332b0b34042b0b460b260))).map Grid.toRows)
private def box27034_6_gram67_run0 : Option (Grid 12) := box27034_6_gram67_run0Rows.map Grid.ofRows
private theorem box27034_6_gram67_run0_eq : (box27034_6_gram63_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96332b0b34042b0b460b260)) = box27034_6_gram67_run0 := by decide +kernel

private theorem box27034_6_gram67_run : box27034_6_gram63_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96332b0b34042b0b460b260) = box27034_6_gram67_run0 :=
  box27034_6_gram67_run0_eq

def box27034_6_gram67 : Tree 12 := .close 9 0x6420429692b3b96332b0b34042b0b460b260
private theorem box27034_6_gram67_checked : box27034_6_gram67.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram63_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram67_run (by decide +kernel)

def box27034_6_gram63 : Tree 12 := .split 6 0x936463406310906261b06140 0 11 (-6481630627070) box27034_6_gram64 box27034_6_gram67
private theorem box27034_6_gram63_checked : box27034_6_gram63.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram62_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram63_run box27034_6_gram63_left_eq box27034_6_gram63_right_eq box27034_6_gram64_checked box27034_6_gram67_checked

private def box27034_6_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram62_right.bind (run row27034Orientation.signs 2 0x426060b2))).map Grid.toRows)
private def box27034_6_gram68_run0 : Option (Grid 12) := box27034_6_gram68_run0Rows.map Grid.ofRows
private theorem box27034_6_gram68_run0_eq : (box27034_6_gram62_right.bind (run row27034Orientation.signs 2 0x426060b2)) = box27034_6_gram68_run0 := by decide +kernel

private theorem box27034_6_gram68_run : box27034_6_gram62_right.bind (run row27034Orientation.signs 2 0x426060b2) = box27034_6_gram68_run0 :=
  box27034_6_gram68_run0_eq

private def box27034_6_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram68_run0 0 0 0 11 (-6481630627070) false).map Grid.toRows)
private def box27034_6_gram68_left : Option (Grid 12) := box27034_6_gram68_leftRows.map Grid.ofRows
private theorem box27034_6_gram68_left_eq : splitChild? row27034Orientation.signs box27034_6_gram68_run0 0 0 0 11 (-6481630627070) false = box27034_6_gram68_left := by decide +kernel

private def box27034_6_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram68_run0 0 0 0 11 (-6481630627070) true).map Grid.toRows)
private def box27034_6_gram68_right : Option (Grid 12) := box27034_6_gram68_rightRows.map Grid.ofRows
private theorem box27034_6_gram68_right_eq : splitChild? row27034Orientation.signs box27034_6_gram68_run0 0 0 0 11 (-6481630627070) true = box27034_6_gram68_right := by decide +kernel

private def box27034_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram68_left.bind (run row27034Orientation.signs 13 0x6420429660b242b0b26092b660b2b260b96460b2b460b260b410))).map Grid.toRows)
private def box27034_6_gram69_run0 : Option (Grid 12) := box27034_6_gram69_run0Rows.map Grid.ofRows
private theorem box27034_6_gram69_run0_eq : (box27034_6_gram68_left.bind (run row27034Orientation.signs 13 0x6420429660b242b0b26092b660b2b260b96460b2b460b260b410)) = box27034_6_gram69_run0 := by decide +kernel

private theorem box27034_6_gram69_run : box27034_6_gram68_left.bind (run row27034Orientation.signs 13 0x6420429660b242b0b26092b660b2b260b96460b2b460b260b410) = box27034_6_gram69_run0 :=
  box27034_6_gram69_run0_eq

def box27034_6_gram69 : Tree 12 := .close 13 0x6420429660b242b0b26092b660b2b260b96460b2b460b260b410
private theorem box27034_6_gram69_checked : box27034_6_gram69.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram68_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram69_run (by decide +kernel)

private def box27034_6_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram68_right.bind (run row27034Orientation.signs 4 0xb26060b2b260b410))).map Grid.toRows)
private def box27034_6_gram70_run0 : Option (Grid 12) := box27034_6_gram70_run0Rows.map Grid.ofRows
private theorem box27034_6_gram70_run0_eq : (box27034_6_gram68_right.bind (run row27034Orientation.signs 4 0xb26060b2b260b410)) = box27034_6_gram70_run0 := by decide +kernel

private theorem box27034_6_gram70_run : box27034_6_gram68_right.bind (run row27034Orientation.signs 4 0xb26060b2b260b410) = box27034_6_gram70_run0 :=
  box27034_6_gram70_run0_eq

private def box27034_6_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram70_run0 0 0 4 6 (-136507749586644) false).map Grid.toRows)
private def box27034_6_gram70_left : Option (Grid 12) := box27034_6_gram70_leftRows.map Grid.ofRows
private theorem box27034_6_gram70_left_eq : splitChild? row27034Orientation.signs box27034_6_gram70_run0 0 0 4 6 (-136507749586644) false = box27034_6_gram70_left := by decide +kernel

private def box27034_6_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_6_gram70_run0 0 0 4 6 (-136507749586644) true).map Grid.toRows)
private def box27034_6_gram70_right : Option (Grid 12) := box27034_6_gram70_rightRows.map Grid.ofRows
private theorem box27034_6_gram70_right_eq : splitChild? row27034Orientation.signs box27034_6_gram70_run0 0 0 4 6 (-136507749586644) true = box27034_6_gram70_right := by decide +kernel

private def box27034_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram70_left.bind (run row27034Orientation.signs 5 0x429692b6b96442b0b460))).map Grid.toRows)
private def box27034_6_gram71_run0 : Option (Grid 12) := box27034_6_gram71_run0Rows.map Grid.ofRows
private theorem box27034_6_gram71_run0_eq : (box27034_6_gram70_left.bind (run row27034Orientation.signs 5 0x429692b6b96442b0b460)) = box27034_6_gram71_run0 := by decide +kernel

private theorem box27034_6_gram71_run : box27034_6_gram70_left.bind (run row27034Orientation.signs 5 0x429692b6b96442b0b460) = box27034_6_gram71_run0 :=
  box27034_6_gram71_run0_eq

def box27034_6_gram71 : Tree 12 := .close 5 0x429692b6b96442b0b460
private theorem box27034_6_gram71_checked : box27034_6_gram71.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram70_left = true :=
  Tree.checkToFrom_close_eq box27034_6_gram71_run (by decide +kernel)

private def box27034_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_6_gram70_right.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460))).map Grid.toRows)
private def box27034_6_gram72_run0 : Option (Grid 12) := box27034_6_gram72_run0Rows.map Grid.ofRows
private theorem box27034_6_gram72_run0_eq : (box27034_6_gram70_right.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460)) = box27034_6_gram72_run0 := by decide +kernel

private theorem box27034_6_gram72_run : box27034_6_gram70_right.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460) = box27034_6_gram72_run0 :=
  box27034_6_gram72_run0_eq

def box27034_6_gram72 : Tree 12 := .close 6 0xb0949064906292b6b964b460
private theorem box27034_6_gram72_checked : box27034_6_gram72.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram70_right = true :=
  Tree.checkToFrom_close_eq box27034_6_gram72_run (by decide +kernel)

def box27034_6_gram70 : Tree 12 := .split 4 0xb26060b2b260b410 4 6 (-136507749586644) box27034_6_gram71 box27034_6_gram72
private theorem box27034_6_gram70_checked : box27034_6_gram70.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram68_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram70_run box27034_6_gram70_left_eq box27034_6_gram70_right_eq box27034_6_gram71_checked box27034_6_gram72_checked

def box27034_6_gram68 : Tree 12 := .split 2 0x426060b2 0 11 (-6481630627070) box27034_6_gram69 box27034_6_gram70
private theorem box27034_6_gram68_checked : box27034_6_gram68.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram62_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram68_run box27034_6_gram68_left_eq box27034_6_gram68_right_eq box27034_6_gram69_checked box27034_6_gram70_checked

def box27034_6_gram62 : Tree 12 := .split 0 0x0 0 6 (120568026779268) box27034_6_gram63 box27034_6_gram68
private theorem box27034_6_gram62_checked : box27034_6_gram62.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram50_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram62_run box27034_6_gram62_left_eq box27034_6_gram62_right_eq box27034_6_gram63_checked box27034_6_gram68_checked

def box27034_6_gram50 : Tree 12 := .split 1 0xb410 4 6 (-159796477886777) box27034_6_gram51 box27034_6_gram62
private theorem box27034_6_gram50_checked : box27034_6_gram50.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram42_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram50_run box27034_6_gram50_left_eq box27034_6_gram50_right_eq box27034_6_gram51_checked box27034_6_gram62_checked

def box27034_6_gram42 : Tree 12 := .split 0 0x0 0 11 (-30132248973082) box27034_6_gram43 box27034_6_gram50
private theorem box27034_6_gram42_checked : box27034_6_gram42.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box27034_6_gram42_run box27034_6_gram42_left_eq box27034_6_gram42_right_eq box27034_6_gram43_checked box27034_6_gram50_checked

def box27034_6_gram6 : Tree 12 := .split 1 0xb496 0 6 (87513890648174) box27034_6_gram7 box27034_6_gram42
theorem box27034_6_gram6_checked : box27034_6_gram6.checkToFrom row27034Orientation.signs (fun _ => false) box27034_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box27034_6_gram6_run box27034_6_gram6_left_eq box27034_6_gram6_right_eq box27034_6_gram7_checked box27034_6_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
