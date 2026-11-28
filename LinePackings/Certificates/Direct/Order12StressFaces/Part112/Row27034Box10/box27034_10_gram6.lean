module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box10.Bounds

/-! # Gram checks for row 27034 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram5_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_10_gram6_run0 : Option (Grid 12) := box27034_10_gram6_run0Rows.map Grid.ofRows
private theorem box27034_10_gram6_run0_eq : (box27034_10_gram5_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_10_gram6_run0 := by decide +kernel

private theorem box27034_10_gram6_run : box27034_10_gram5_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_10_gram6_run0 :=
  box27034_10_gram6_run0_eq

private def box27034_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram6_run0 0 0 0 6 (90632206669966) false).map Grid.toRows)
private def box27034_10_gram6_left : Option (Grid 12) := box27034_10_gram6_leftRows.map Grid.ofRows
private theorem box27034_10_gram6_left_eq : splitChild? row27034Orientation.signs box27034_10_gram6_run0 0 0 0 6 (90632206669966) false = box27034_10_gram6_left := by decide +kernel

private def box27034_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram6_run0 0 0 0 6 (90632206669966) true).map Grid.toRows)
private def box27034_10_gram6_right : Option (Grid 12) := box27034_10_gram6_rightRows.map Grid.ofRows
private theorem box27034_10_gram6_right_eq : splitChild? row27034Orientation.signs box27034_10_gram6_run0 0 0 0 6 (90632206669966) true = box27034_10_gram6_right := by decide +kernel

private def box27034_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram6_left.bind (run row27034Orientation.signs 2 0x90626140))).map Grid.toRows)
private def box27034_10_gram7_run0 : Option (Grid 12) := box27034_10_gram7_run0Rows.map Grid.ofRows
private theorem box27034_10_gram7_run0_eq : (box27034_10_gram6_left.bind (run row27034Orientation.signs 2 0x90626140)) = box27034_10_gram7_run0 := by decide +kernel

private theorem box27034_10_gram7_run : box27034_10_gram6_left.bind (run row27034Orientation.signs 2 0x90626140) = box27034_10_gram7_run0 :=
  box27034_10_gram7_run0_eq

private def box27034_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram7_run0 0 0 0 11 (-26599171140224) false).map Grid.toRows)
private def box27034_10_gram7_left : Option (Grid 12) := box27034_10_gram7_leftRows.map Grid.ofRows
private theorem box27034_10_gram7_left_eq : splitChild? row27034Orientation.signs box27034_10_gram7_run0 0 0 0 11 (-26599171140224) false = box27034_10_gram7_left := by decide +kernel

private def box27034_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram7_run0 0 0 0 11 (-26599171140224) true).map Grid.toRows)
private def box27034_10_gram7_right : Option (Grid 12) := box27034_10_gram7_rightRows.map Grid.ofRows
private theorem box27034_10_gram7_right_eq : splitChild? row27034Orientation.signs box27034_10_gram7_run0 0 0 0 11 (-26599171140224) true = box27034_10_gram7_right := by decide +kernel

private def box27034_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram7_left.bind (run row27034Orientation.signs 5 0xb320321061b021b0b410))).map Grid.toRows)
private def box27034_10_gram8_run0 : Option (Grid 12) := box27034_10_gram8_run0Rows.map Grid.ofRows
private theorem box27034_10_gram8_run0_eq : (box27034_10_gram7_left.bind (run row27034Orientation.signs 5 0xb320321061b021b0b410)) = box27034_10_gram8_run0 := by decide +kernel

private theorem box27034_10_gram8_run : box27034_10_gram7_left.bind (run row27034Orientation.signs 5 0xb320321061b021b0b410) = box27034_10_gram8_run0 :=
  box27034_10_gram8_run0_eq

private def box27034_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram8_run0 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box27034_10_gram8_left : Option (Grid 12) := box27034_10_gram8_leftRows.map Grid.ofRows
private theorem box27034_10_gram8_left_eq : splitChild? row27034Orientation.signs box27034_10_gram8_run0 0 0 4 6 (-161990188302143) false = box27034_10_gram8_left := by decide +kernel

private def box27034_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram8_run0 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box27034_10_gram8_right : Option (Grid 12) := box27034_10_gram8_rightRows.map Grid.ofRows
private theorem box27034_10_gram8_right_eq : splitChild? row27034Orientation.signs box27034_10_gram8_run0 0 0 4 6 (-161990188302143) true = box27034_10_gram8_right := by decide +kernel

private def box27034_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram8_left.bind (run row27034Orientation.signs 4 0x84b3b340b4966140))).map Grid.toRows)
private def box27034_10_gram9_run0 : Option (Grid 12) := box27034_10_gram9_run0Rows.map Grid.ofRows
private theorem box27034_10_gram9_run0_eq : (box27034_10_gram8_left.bind (run row27034Orientation.signs 4 0x84b3b340b4966140)) = box27034_10_gram9_run0 := by decide +kernel

private theorem box27034_10_gram9_run : box27034_10_gram8_left.bind (run row27034Orientation.signs 4 0x84b3b340b4966140) = box27034_10_gram9_run0 :=
  box27034_10_gram9_run0_eq

private def box27034_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram9_run0 0 0 0 6 (57518962767108) false).map Grid.toRows)
private def box27034_10_gram9_left : Option (Grid 12) := box27034_10_gram9_leftRows.map Grid.ofRows
private theorem box27034_10_gram9_left_eq : splitChild? row27034Orientation.signs box27034_10_gram9_run0 0 0 0 6 (57518962767108) false = box27034_10_gram9_left := by decide +kernel

private def box27034_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram9_run0 0 0 0 6 (57518962767108) true).map Grid.toRows)
private def box27034_10_gram9_right : Option (Grid 12) := box27034_10_gram9_rightRows.map Grid.ofRows
private theorem box27034_10_gram9_right_eq : splitChild? row27034Orientation.signs box27034_10_gram9_run0 0 0 0 6 (57518962767108) true = box27034_10_gram9_right := by decide +kernel

private def box27034_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram9_left.bind (run row27034Orientation.signs 10 0x80b4843080b4843080b490439364906263406310))).map Grid.toRows)
private def box27034_10_gram10_run0 : Option (Grid 12) := box27034_10_gram10_run0Rows.map Grid.ofRows
private theorem box27034_10_gram10_run0_eq : (box27034_10_gram9_left.bind (run row27034Orientation.signs 10 0x80b4843080b4843080b490439364906263406310)) = box27034_10_gram10_run0 := by decide +kernel

private theorem box27034_10_gram10_run : box27034_10_gram9_left.bind (run row27034Orientation.signs 10 0x80b4843080b4843080b490439364906263406310) = box27034_10_gram10_run0 :=
  box27034_10_gram10_run0_eq

private def box27034_10_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram10_run0 0 0 0 11 (-50044256065724) false).map Grid.toRows)
private def box27034_10_gram10_left : Option (Grid 12) := box27034_10_gram10_leftRows.map Grid.ofRows
private theorem box27034_10_gram10_left_eq : splitChild? row27034Orientation.signs box27034_10_gram10_run0 0 0 0 11 (-50044256065724) false = box27034_10_gram10_left := by decide +kernel

private def box27034_10_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram10_run0 0 0 0 11 (-50044256065724) true).map Grid.toRows)
private def box27034_10_gram10_right : Option (Grid 12) := box27034_10_gram10_rightRows.map Grid.ofRows
private theorem box27034_10_gram10_right_eq : splitChild? row27034Orientation.signs box27034_10_gram10_run0 0 0 0 11 (-50044256065724) true = box27034_10_gram10_right := by decide +kernel

private def box27034_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram10_left.bind (run row27034Orientation.signs 8 0xb09690b4b084b96484b0b480b940b410))).map Grid.toRows)
private def box27034_10_gram11_run0 : Option (Grid 12) := box27034_10_gram11_run0Rows.map Grid.ofRows
private theorem box27034_10_gram11_run0_eq : (box27034_10_gram10_left.bind (run row27034Orientation.signs 8 0xb09690b4b084b96484b0b480b940b410)) = box27034_10_gram11_run0 := by decide +kernel

private theorem box27034_10_gram11_run : box27034_10_gram10_left.bind (run row27034Orientation.signs 8 0xb09690b4b084b96484b0b480b940b410) = box27034_10_gram11_run0 :=
  box27034_10_gram11_run0_eq

def box27034_10_gram11 : Tree 12 := .close 8 0xb09690b4b084b96484b0b480b940b410
private theorem box27034_10_gram11_checked : box27034_10_gram11.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram10_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram11_run (by decide +kernel)

private theorem box27034_10_gram12_run : box27034_10_gram10_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram10_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram10_right

private def box27034_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram10_right 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram12_left : Option (Grid 12) := box27034_10_gram12_leftRows.map Grid.ofRows
private theorem box27034_10_gram12_left_eq : splitChild? row27034Orientation.signs box27034_10_gram10_right 0 0 4 6 (-184920933208459) false = box27034_10_gram12_left := by decide +kernel

private def box27034_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram10_right 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram12_right : Option (Grid 12) := box27034_10_gram12_rightRows.map Grid.ofRows
private theorem box27034_10_gram12_right_eq : splitChild? row27034Orientation.signs box27034_10_gram10_right 0 0 4 6 (-184920933208459) true = box27034_10_gram12_right := by decide +kernel

private def box27034_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram12_left.bind (run row27034Orientation.signs 5 0xb960b940b49690b4b964))).map Grid.toRows)
private def box27034_10_gram13_run0 : Option (Grid 12) := box27034_10_gram13_run0Rows.map Grid.ofRows
private theorem box27034_10_gram13_run0_eq : (box27034_10_gram12_left.bind (run row27034Orientation.signs 5 0xb960b940b49690b4b964)) = box27034_10_gram13_run0 := by decide +kernel

private theorem box27034_10_gram13_run : box27034_10_gram12_left.bind (run row27034Orientation.signs 5 0xb960b940b49690b4b964) = box27034_10_gram13_run0 :=
  box27034_10_gram13_run0_eq

def box27034_10_gram13 : Tree 12 := .close 5 0xb960b940b49690b4b964
private theorem box27034_10_gram13_checked : box27034_10_gram13.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram13_run (by decide +kernel)

private def box27034_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram12_right.bind (run row27034Orientation.signs 4 0x964090b4b964b460))).map Grid.toRows)
private def box27034_10_gram14_run0 : Option (Grid 12) := box27034_10_gram14_run0Rows.map Grid.ofRows
private theorem box27034_10_gram14_run0_eq : (box27034_10_gram12_right.bind (run row27034Orientation.signs 4 0x964090b4b964b460)) = box27034_10_gram14_run0 := by decide +kernel

private theorem box27034_10_gram14_run : box27034_10_gram12_right.bind (run row27034Orientation.signs 4 0x964090b4b964b460) = box27034_10_gram14_run0 :=
  box27034_10_gram14_run0_eq

def box27034_10_gram14 : Tree 12 := .close 4 0x964090b4b964b460
private theorem box27034_10_gram14_checked : box27034_10_gram14.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram12_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram14_run (by decide +kernel)

def box27034_10_gram12 : Tree 12 := .split 0 0x0 4 6 (-184920933208459) box27034_10_gram13 box27034_10_gram14
private theorem box27034_10_gram12_checked : box27034_10_gram12.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram10_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram12_run box27034_10_gram12_left_eq box27034_10_gram12_right_eq box27034_10_gram13_checked box27034_10_gram14_checked

def box27034_10_gram10 : Tree 12 := .split 10 0x80b4843080b4843080b490439364906263406310 0 11 (-50044256065724) box27034_10_gram11 box27034_10_gram12
private theorem box27034_10_gram10_checked : box27034_10_gram10.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram9_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram10_run box27034_10_gram10_left_eq box27034_10_gram10_right_eq box27034_10_gram11_checked box27034_10_gram12_checked

private def box27034_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram9_right.bind (run row27034Orientation.signs 8 0x80b4843080b4843080b4904393646310))).map Grid.toRows)
private def box27034_10_gram15_run0 : Option (Grid 12) := box27034_10_gram15_run0Rows.map Grid.ofRows
private theorem box27034_10_gram15_run0_eq : (box27034_10_gram9_right.bind (run row27034Orientation.signs 8 0x80b4843080b4843080b4904393646310)) = box27034_10_gram15_run0 := by decide +kernel

private theorem box27034_10_gram15_run : box27034_10_gram9_right.bind (run row27034Orientation.signs 8 0x80b4843080b4843080b4904393646310) = box27034_10_gram15_run0 :=
  box27034_10_gram15_run0_eq

private def box27034_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram15_run0 0 0 0 11 (-50044256065724) false).map Grid.toRows)
private def box27034_10_gram15_left : Option (Grid 12) := box27034_10_gram15_leftRows.map Grid.ofRows
private theorem box27034_10_gram15_left_eq : splitChild? row27034Orientation.signs box27034_10_gram15_run0 0 0 0 11 (-50044256065724) false = box27034_10_gram15_left := by decide +kernel

private def box27034_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram15_run0 0 0 0 11 (-50044256065724) true).map Grid.toRows)
private def box27034_10_gram15_right : Option (Grid 12) := box27034_10_gram15_rightRows.map Grid.ofRows
private theorem box27034_10_gram15_right_eq : splitChild? row27034Orientation.signs box27034_10_gram15_run0 0 0 0 11 (-50044256065724) true = box27034_10_gram15_right := by decide +kernel

private def box27034_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram15_left.bind (run row27034Orientation.signs 5 0x40b880b484b0b480b410))).map Grid.toRows)
private def box27034_10_gram16_run0 : Option (Grid 12) := box27034_10_gram16_run0Rows.map Grid.ofRows
private theorem box27034_10_gram16_run0_eq : (box27034_10_gram15_left.bind (run row27034Orientation.signs 5 0x40b880b484b0b480b410)) = box27034_10_gram16_run0 := by decide +kernel

private theorem box27034_10_gram16_run : box27034_10_gram15_left.bind (run row27034Orientation.signs 5 0x40b880b484b0b480b410) = box27034_10_gram16_run0 :=
  box27034_10_gram16_run0_eq

def box27034_10_gram16 : Tree 12 := .close 5 0x40b880b484b0b480b410
private theorem box27034_10_gram16_checked : box27034_10_gram16.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram16_run (by decide +kernel)

private def box27034_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram15_right.bind (run row27034Orientation.signs 3 0xb260b140b410))).map Grid.toRows)
private def box27034_10_gram17_run0 : Option (Grid 12) := box27034_10_gram17_run0Rows.map Grid.ofRows
private theorem box27034_10_gram17_run0_eq : (box27034_10_gram15_right.bind (run row27034Orientation.signs 3 0xb260b140b410)) = box27034_10_gram17_run0 := by decide +kernel

private theorem box27034_10_gram17_run : box27034_10_gram15_right.bind (run row27034Orientation.signs 3 0xb260b140b410) = box27034_10_gram17_run0 :=
  box27034_10_gram17_run0_eq

private def box27034_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram17_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram17_left : Option (Grid 12) := box27034_10_gram17_leftRows.map Grid.ofRows
private theorem box27034_10_gram17_left_eq : splitChild? row27034Orientation.signs box27034_10_gram17_run0 0 0 4 6 (-184920933208459) false = box27034_10_gram17_left := by decide +kernel

private def box27034_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram17_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram17_right : Option (Grid 12) := box27034_10_gram17_rightRows.map Grid.ofRows
private theorem box27034_10_gram17_right_eq : splitChild? row27034Orientation.signs box27034_10_gram17_run0 0 0 4 6 (-184920933208459) true = box27034_10_gram17_right := by decide +kernel

private def box27034_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram17_left.bind (run row27034Orientation.signs 5 0x906292b690b4b964b460))).map Grid.toRows)
private def box27034_10_gram18_run0 : Option (Grid 12) := box27034_10_gram18_run0Rows.map Grid.ofRows
private theorem box27034_10_gram18_run0_eq : (box27034_10_gram17_left.bind (run row27034Orientation.signs 5 0x906292b690b4b964b460)) = box27034_10_gram18_run0 := by decide +kernel

private theorem box27034_10_gram18_run : box27034_10_gram17_left.bind (run row27034Orientation.signs 5 0x906292b690b4b964b460) = box27034_10_gram18_run0 :=
  box27034_10_gram18_run0_eq

def box27034_10_gram18 : Tree 12 := .close 5 0x906292b690b4b964b460
private theorem box27034_10_gram18_checked : box27034_10_gram18.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram18_run (by decide +kernel)

private def box27034_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram17_right.bind (run row27034Orientation.signs 9 0x906292b690b4b9649083986386b163406140))).map Grid.toRows)
private def box27034_10_gram19_run0 : Option (Grid 12) := box27034_10_gram19_run0Rows.map Grid.ofRows
private theorem box27034_10_gram19_run0_eq : (box27034_10_gram17_right.bind (run row27034Orientation.signs 9 0x906292b690b4b9649083986386b163406140)) = box27034_10_gram19_run0 := by decide +kernel

private theorem box27034_10_gram19_run : box27034_10_gram17_right.bind (run row27034Orientation.signs 9 0x906292b690b4b9649083986386b163406140) = box27034_10_gram19_run0 :=
  box27034_10_gram19_run0_eq

def box27034_10_gram19 : Tree 12 := .close 9 0x906292b690b4b9649083986386b163406140
private theorem box27034_10_gram19_checked : box27034_10_gram19.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram17_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram19_run (by decide +kernel)

def box27034_10_gram17 : Tree 12 := .split 3 0xb260b140b410 4 6 (-184920933208459) box27034_10_gram18 box27034_10_gram19
private theorem box27034_10_gram17_checked : box27034_10_gram17.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram15_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram17_run box27034_10_gram17_left_eq box27034_10_gram17_right_eq box27034_10_gram18_checked box27034_10_gram19_checked

def box27034_10_gram15 : Tree 12 := .split 8 0x80b4843080b4843080b4904393646310 0 11 (-50044256065724) box27034_10_gram16 box27034_10_gram17
private theorem box27034_10_gram15_checked : box27034_10_gram15.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram15_run box27034_10_gram15_left_eq box27034_10_gram15_right_eq box27034_10_gram16_checked box27034_10_gram17_checked

def box27034_10_gram9 : Tree 12 := .split 4 0x84b3b340b4966140 0 6 (57518962767108) box27034_10_gram10 box27034_10_gram15
private theorem box27034_10_gram9_checked : box27034_10_gram9.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram9_run box27034_10_gram9_left_eq box27034_10_gram9_right_eq box27034_10_gram10_checked box27034_10_gram15_checked

private theorem box27034_10_gram20_run : box27034_10_gram8_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram8_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram8_right

private def box27034_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram8_right 0 0 0 6 (57518962767108) false).map Grid.toRows)
private def box27034_10_gram20_left : Option (Grid 12) := box27034_10_gram20_leftRows.map Grid.ofRows
private theorem box27034_10_gram20_left_eq : splitChild? row27034Orientation.signs box27034_10_gram8_right 0 0 0 6 (57518962767108) false = box27034_10_gram20_left := by decide +kernel

private def box27034_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram8_right 0 0 0 6 (57518962767108) true).map Grid.toRows)
private def box27034_10_gram20_right : Option (Grid 12) := box27034_10_gram20_rightRows.map Grid.ofRows
private theorem box27034_10_gram20_right_eq : splitChild? row27034Orientation.signs box27034_10_gram8_right 0 0 0 6 (57518962767108) true = box27034_10_gram20_right := by decide +kernel

private def box27034_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram20_left.bind (run row27034Orientation.signs 15 0x4210804321303210936484b34231b340213063103210b460426021606140))).map Grid.toRows)
private def box27034_10_gram21_run0 : Option (Grid 12) := box27034_10_gram21_run0Rows.map Grid.ofRows
private theorem box27034_10_gram21_run0_eq : (box27034_10_gram20_left.bind (run row27034Orientation.signs 15 0x4210804321303210936484b34231b340213063103210b460426021606140)) = box27034_10_gram21_run0 := by decide +kernel

private theorem box27034_10_gram21_run : box27034_10_gram20_left.bind (run row27034Orientation.signs 15 0x4210804321303210936484b34231b340213063103210b460426021606140) = box27034_10_gram21_run0 :=
  box27034_10_gram21_run0_eq

private def box27034_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram21_run0 0 0 0 11 (-50044256065724) false).map Grid.toRows)
private def box27034_10_gram21_left : Option (Grid 12) := box27034_10_gram21_leftRows.map Grid.ofRows
private theorem box27034_10_gram21_left_eq : splitChild? row27034Orientation.signs box27034_10_gram21_run0 0 0 0 11 (-50044256065724) false = box27034_10_gram21_left := by decide +kernel

private def box27034_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram21_run0 0 0 0 11 (-50044256065724) true).map Grid.toRows)
private def box27034_10_gram21_right : Option (Grid 12) := box27034_10_gram21_rightRows.map Grid.ofRows
private theorem box27034_10_gram21_right_eq : splitChild? row27034Orientation.signs box27034_10_gram21_run0 0 0 0 11 (-50044256065724) true = box27034_10_gram21_right := by decide +kernel

private def box27034_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram21_left.bind (run row27034Orientation.signs 7 0xb083804384b080b4b48384b0b340))).map Grid.toRows)
private def box27034_10_gram22_run0 : Option (Grid 12) := box27034_10_gram22_run0Rows.map Grid.ofRows
private theorem box27034_10_gram22_run0_eq : (box27034_10_gram21_left.bind (run row27034Orientation.signs 7 0xb083804384b080b4b48384b0b340)) = box27034_10_gram22_run0 := by decide +kernel

private theorem box27034_10_gram22_run : box27034_10_gram21_left.bind (run row27034Orientation.signs 7 0xb083804384b080b4b48384b0b340) = box27034_10_gram22_run0 :=
  box27034_10_gram22_run0_eq

def box27034_10_gram22 : Tree 12 := .close 7 0xb083804384b080b4b48384b0b340
private theorem box27034_10_gram22_checked : box27034_10_gram22.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram22_run (by decide +kernel)

private def box27034_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram21_right.bind (run row27034Orientation.signs 30 0x421042962143923132404296918498439231843098b680b4918498438640843098b680b48640843080b4843080b49143843093b480b484b3b340b460))).map Grid.toRows)
private def box27034_10_gram23_run0 : Option (Grid 12) := box27034_10_gram23_run0Rows.map Grid.ofRows
private theorem box27034_10_gram23_run0_eq : (box27034_10_gram21_right.bind (run row27034Orientation.signs 30 0x421042962143923132404296918498439231843098b680b4918498438640843098b680b48640843080b4843080b49143843093b480b484b3b340b460)) = box27034_10_gram23_run0 := by decide +kernel

private theorem box27034_10_gram23_run : box27034_10_gram21_right.bind (run row27034Orientation.signs 30 0x421042962143923132404296918498439231843098b680b4918498438640843098b680b48640843080b4843080b49143843093b480b484b3b340b460) = box27034_10_gram23_run0 :=
  box27034_10_gram23_run0_eq

def box27034_10_gram23 : Tree 12 := .close 30 0x421042962143923132404296918498439231843098b680b4918498438640843098b680b48640843080b4843080b49143843093b480b484b3b340b460
private theorem box27034_10_gram23_checked : box27034_10_gram23.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram23_run (by decide +kernel)

def box27034_10_gram21 : Tree 12 := .split 15 0x4210804321303210936484b34231b340213063103210b460426021606140 0 11 (-50044256065724) box27034_10_gram22 box27034_10_gram23
private theorem box27034_10_gram21_checked : box27034_10_gram21.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram21_run box27034_10_gram21_left_eq box27034_10_gram21_right_eq box27034_10_gram22_checked box27034_10_gram23_checked

private def box27034_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram20_right.bind (run row27034Orientation.signs 4 0x9043936463406310))).map Grid.toRows)
private def box27034_10_gram24_run0 : Option (Grid 12) := box27034_10_gram24_run0Rows.map Grid.ofRows
private theorem box27034_10_gram24_run0_eq : (box27034_10_gram20_right.bind (run row27034Orientation.signs 4 0x9043936463406310)) = box27034_10_gram24_run0 := by decide +kernel

private theorem box27034_10_gram24_run : box27034_10_gram20_right.bind (run row27034Orientation.signs 4 0x9043936463406310) = box27034_10_gram24_run0 :=
  box27034_10_gram24_run0_eq

private def box27034_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram24_run0 0 0 0 11 (-50044256065724) false).map Grid.toRows)
private def box27034_10_gram24_left : Option (Grid 12) := box27034_10_gram24_leftRows.map Grid.ofRows
private theorem box27034_10_gram24_left_eq : splitChild? row27034Orientation.signs box27034_10_gram24_run0 0 0 0 11 (-50044256065724) false = box27034_10_gram24_left := by decide +kernel

private def box27034_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram24_run0 0 0 0 11 (-50044256065724) true).map Grid.toRows)
private def box27034_10_gram24_right : Option (Grid 12) := box27034_10_gram24_rightRows.map Grid.ofRows
private theorem box27034_10_gram24_right_eq : splitChild? row27034Orientation.signs box27034_10_gram24_run0 0 0 0 11 (-50044256065724) true = box27034_10_gram24_right := by decide +kernel

private def box27034_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram24_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_10_gram25_run0 : Option (Grid 12) := box27034_10_gram25_run0Rows.map Grid.ofRows
private theorem box27034_10_gram25_run0_eq : (box27034_10_gram24_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_10_gram25_run0 := by decide +kernel

private theorem box27034_10_gram25_run : box27034_10_gram24_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_10_gram25_run0 :=
  box27034_10_gram25_run0_eq

private def box27034_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram25_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box27034_10_gram25_left : Option (Grid 12) := box27034_10_gram25_leftRows.map Grid.ofRows
private theorem box27034_10_gram25_left_eq : splitChild? row27034Orientation.signs box27034_10_gram25_run0 0 0 4 6 (-139059443395828) false = box27034_10_gram25_left := by decide +kernel

private def box27034_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram25_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box27034_10_gram25_right : Option (Grid 12) := box27034_10_gram25_rightRows.map Grid.ofRows
private theorem box27034_10_gram25_right_eq : splitChild? row27034Orientation.signs box27034_10_gram25_run0 0 0 4 6 (-139059443395828) true = box27034_10_gram25_right := by decide +kernel

private def box27034_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram25_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_10_gram26_run0 : Option (Grid 12) := box27034_10_gram26_run0Rows.map Grid.ofRows
private theorem box27034_10_gram26_run0_eq : (box27034_10_gram25_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_10_gram26_run0 := by decide +kernel

private theorem box27034_10_gram26_run : box27034_10_gram25_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_10_gram26_run0 :=
  box27034_10_gram26_run0_eq

def box27034_10_gram26 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_10_gram26_checked : box27034_10_gram26.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram26_run (by decide +kernel)

private def box27034_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram25_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_10_gram27_run0 : Option (Grid 12) := box27034_10_gram27_run0Rows.map Grid.ofRows
private theorem box27034_10_gram27_run0_eq : (box27034_10_gram25_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_10_gram27_run0 := by decide +kernel

private theorem box27034_10_gram27_run : box27034_10_gram25_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_10_gram27_run0 :=
  box27034_10_gram27_run0_eq

def box27034_10_gram27 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_10_gram27_checked : box27034_10_gram27.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram27_run (by decide +kernel)

def box27034_10_gram25 : Tree 12 := .split 1 0xb260 4 6 (-139059443395828) box27034_10_gram26 box27034_10_gram27
private theorem box27034_10_gram25_checked : box27034_10_gram25.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram25_run box27034_10_gram25_left_eq box27034_10_gram25_right_eq box27034_10_gram26_checked box27034_10_gram27_checked

private def box27034_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram24_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_10_gram28_run0 : Option (Grid 12) := box27034_10_gram28_run0Rows.map Grid.ofRows
private theorem box27034_10_gram28_run0_eq : (box27034_10_gram24_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_10_gram28_run0 := by decide +kernel

private theorem box27034_10_gram28_run : box27034_10_gram24_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_10_gram28_run0 :=
  box27034_10_gram28_run0_eq

private def box27034_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram28_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box27034_10_gram28_left : Option (Grid 12) := box27034_10_gram28_leftRows.map Grid.ofRows
private theorem box27034_10_gram28_left_eq : splitChild? row27034Orientation.signs box27034_10_gram28_run0 0 0 4 6 (-139059443395828) false = box27034_10_gram28_left := by decide +kernel

private def box27034_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram28_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box27034_10_gram28_right : Option (Grid 12) := box27034_10_gram28_rightRows.map Grid.ofRows
private theorem box27034_10_gram28_right_eq : splitChild? row27034Orientation.signs box27034_10_gram28_run0 0 0 4 6 (-139059443395828) true = box27034_10_gram28_right := by decide +kernel

private def box27034_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram28_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_10_gram29_run0 : Option (Grid 12) := box27034_10_gram29_run0Rows.map Grid.ofRows
private theorem box27034_10_gram29_run0_eq : (box27034_10_gram28_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_10_gram29_run0 := by decide +kernel

private theorem box27034_10_gram29_run : box27034_10_gram28_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_10_gram29_run0 :=
  box27034_10_gram29_run0_eq

def box27034_10_gram29 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_10_gram29_checked : box27034_10_gram29.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram29_run (by decide +kernel)

private def box27034_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram28_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_10_gram30_run0 : Option (Grid 12) := box27034_10_gram30_run0Rows.map Grid.ofRows
private theorem box27034_10_gram30_run0_eq : (box27034_10_gram28_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_10_gram30_run0 := by decide +kernel

private theorem box27034_10_gram30_run : box27034_10_gram28_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_10_gram30_run0 :=
  box27034_10_gram30_run0_eq

def box27034_10_gram30 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_10_gram30_checked : box27034_10_gram30.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram30_run (by decide +kernel)

def box27034_10_gram28 : Tree 12 := .split 1 0xb260 4 6 (-139059443395828) box27034_10_gram29 box27034_10_gram30
private theorem box27034_10_gram28_checked : box27034_10_gram28.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram28_run box27034_10_gram28_left_eq box27034_10_gram28_right_eq box27034_10_gram29_checked box27034_10_gram30_checked

def box27034_10_gram24 : Tree 12 := .split 4 0x9043936463406310 0 11 (-50044256065724) box27034_10_gram25 box27034_10_gram28
private theorem box27034_10_gram24_checked : box27034_10_gram24.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram24_run box27034_10_gram24_left_eq box27034_10_gram24_right_eq box27034_10_gram25_checked box27034_10_gram28_checked

def box27034_10_gram20 : Tree 12 := .split 0 0x0 0 6 (57518962767108) box27034_10_gram21 box27034_10_gram24
private theorem box27034_10_gram20_checked : box27034_10_gram20.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram20_run box27034_10_gram20_left_eq box27034_10_gram20_right_eq box27034_10_gram21_checked box27034_10_gram24_checked

def box27034_10_gram8 : Tree 12 := .split 5 0xb320321061b021b0b410 4 6 (-161990188302143) box27034_10_gram9 box27034_10_gram20
private theorem box27034_10_gram8_checked : box27034_10_gram8.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram8_run box27034_10_gram8_left_eq box27034_10_gram8_right_eq box27034_10_gram9_checked box27034_10_gram20_checked

private def box27034_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram7_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_10_gram31_run0 : Option (Grid 12) := box27034_10_gram31_run0Rows.map Grid.ofRows
private theorem box27034_10_gram31_run0_eq : (box27034_10_gram7_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_10_gram31_run0 := by decide +kernel

private theorem box27034_10_gram31_run : box27034_10_gram7_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_10_gram31_run0 :=
  box27034_10_gram31_run0_eq

private def box27034_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram31_run0 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box27034_10_gram31_left : Option (Grid 12) := box27034_10_gram31_leftRows.map Grid.ofRows
private theorem box27034_10_gram31_left_eq : splitChild? row27034Orientation.signs box27034_10_gram31_run0 0 0 4 6 (-161990188302143) false = box27034_10_gram31_left := by decide +kernel

private def box27034_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram31_run0 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box27034_10_gram31_right : Option (Grid 12) := box27034_10_gram31_rightRows.map Grid.ofRows
private theorem box27034_10_gram31_right_eq : splitChild? row27034Orientation.signs box27034_10_gram31_run0 0 0 4 6 (-161990188302143) true = box27034_10_gram31_right := by decide +kernel

private def box27034_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram31_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_10_gram32_run0 : Option (Grid 12) := box27034_10_gram32_run0Rows.map Grid.ofRows
private theorem box27034_10_gram32_run0_eq : (box27034_10_gram31_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_10_gram32_run0 := by decide +kernel

private theorem box27034_10_gram32_run : box27034_10_gram31_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_10_gram32_run0 :=
  box27034_10_gram32_run0_eq

private def box27034_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram32_run0 0 0 0 6 (57518962767108) false).map Grid.toRows)
private def box27034_10_gram32_left : Option (Grid 12) := box27034_10_gram32_leftRows.map Grid.ofRows
private theorem box27034_10_gram32_left_eq : splitChild? row27034Orientation.signs box27034_10_gram32_run0 0 0 0 6 (57518962767108) false = box27034_10_gram32_left := by decide +kernel

private def box27034_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram32_run0 0 0 0 6 (57518962767108) true).map Grid.toRows)
private def box27034_10_gram32_right : Option (Grid 12) := box27034_10_gram32_rightRows.map Grid.ofRows
private theorem box27034_10_gram32_right_eq : splitChild? row27034Orientation.signs box27034_10_gram32_run0 0 0 0 6 (57518962767108) true = box27034_10_gram32_right := by decide +kernel

private def box27034_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram32_left.bind (run row27034Orientation.signs 5 0xb496b94090b6b964b460))).map Grid.toRows)
private def box27034_10_gram33_run0 : Option (Grid 12) := box27034_10_gram33_run0Rows.map Grid.ofRows
private theorem box27034_10_gram33_run0_eq : (box27034_10_gram32_left.bind (run row27034Orientation.signs 5 0xb496b94090b6b964b460)) = box27034_10_gram33_run0 := by decide +kernel

private theorem box27034_10_gram33_run : box27034_10_gram32_left.bind (run row27034Orientation.signs 5 0xb496b94090b6b964b460) = box27034_10_gram33_run0 :=
  box27034_10_gram33_run0_eq

def box27034_10_gram33 : Tree 12 := .close 5 0xb496b94090b6b964b460
private theorem box27034_10_gram33_checked : box27034_10_gram33.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram33_run (by decide +kernel)

private def box27034_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram32_right.bind (run row27034Orientation.signs 5 0x904393646310614061b0))).map Grid.toRows)
private def box27034_10_gram34_run0 : Option (Grid 12) := box27034_10_gram34_run0Rows.map Grid.ofRows
private theorem box27034_10_gram34_run0_eq : (box27034_10_gram32_right.bind (run row27034Orientation.signs 5 0x904393646310614061b0)) = box27034_10_gram34_run0 := by decide +kernel

private theorem box27034_10_gram34_run : box27034_10_gram32_right.bind (run row27034Orientation.signs 5 0x904393646310614061b0) = box27034_10_gram34_run0 :=
  box27034_10_gram34_run0_eq

private def box27034_10_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram34_run0 0 0 0 11 (-3154086214724) false).map Grid.toRows)
private def box27034_10_gram34_left : Option (Grid 12) := box27034_10_gram34_leftRows.map Grid.ofRows
private theorem box27034_10_gram34_left_eq : splitChild? row27034Orientation.signs box27034_10_gram34_run0 0 0 0 11 (-3154086214724) false = box27034_10_gram34_left := by decide +kernel

private def box27034_10_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram34_run0 0 0 0 11 (-3154086214724) true).map Grid.toRows)
private def box27034_10_gram34_right : Option (Grid 12) := box27034_10_gram34_rightRows.map Grid.ofRows
private theorem box27034_10_gram34_right_eq : splitChild? row27034Orientation.signs box27034_10_gram34_run0 0 0 0 11 (-3154086214724) true = box27034_10_gram34_right := by decide +kernel

private def box27034_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram34_left.bind (run row27034Orientation.signs 2 0xb260b410))).map Grid.toRows)
private def box27034_10_gram35_run0 : Option (Grid 12) := box27034_10_gram35_run0Rows.map Grid.ofRows
private theorem box27034_10_gram35_run0_eq : (box27034_10_gram34_left.bind (run row27034Orientation.signs 2 0xb260b410)) = box27034_10_gram35_run0 := by decide +kernel

private theorem box27034_10_gram35_run : box27034_10_gram34_left.bind (run row27034Orientation.signs 2 0xb260b410) = box27034_10_gram35_run0 :=
  box27034_10_gram35_run0_eq

private def box27034_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram35_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram35_left : Option (Grid 12) := box27034_10_gram35_leftRows.map Grid.ofRows
private theorem box27034_10_gram35_left_eq : splitChild? row27034Orientation.signs box27034_10_gram35_run0 0 0 4 6 (-184920933208459) false = box27034_10_gram35_left := by decide +kernel

private def box27034_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram35_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram35_right : Option (Grid 12) := box27034_10_gram35_rightRows.map Grid.ofRows
private theorem box27034_10_gram35_right_eq : splitChild? row27034Orientation.signs box27034_10_gram35_run0 0 0 4 6 (-184920933208459) true = box27034_10_gram35_right := by decide +kernel

private def box27034_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram35_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460))).map Grid.toRows)
private def box27034_10_gram36_run0 : Option (Grid 12) := box27034_10_gram36_run0Rows.map Grid.ofRows
private theorem box27034_10_gram36_run0_eq : (box27034_10_gram35_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460)) = box27034_10_gram36_run0 := by decide +kernel

private theorem box27034_10_gram36_run : box27034_10_gram35_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460) = box27034_10_gram36_run0 :=
  box27034_10_gram36_run0_eq

def box27034_10_gram36 : Tree 12 := .close 7 0x9064906292b0b96090b4b964b460
private theorem box27034_10_gram36_checked : box27034_10_gram36.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram36_run (by decide +kernel)

private def box27034_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram35_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460))).map Grid.toRows)
private def box27034_10_gram37_run0 : Option (Grid 12) := box27034_10_gram37_run0Rows.map Grid.ofRows
private theorem box27034_10_gram37_run0_eq : (box27034_10_gram35_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460)) = box27034_10_gram37_run0 := by decide +kernel

private theorem box27034_10_gram37_run : box27034_10_gram35_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460) = box27034_10_gram37_run0 :=
  box27034_10_gram37_run0_eq

def box27034_10_gram37 : Tree 12 := .close 6 0xb960b92092b690b4b964b460
private theorem box27034_10_gram37_checked : box27034_10_gram37.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram35_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram37_run (by decide +kernel)

def box27034_10_gram35 : Tree 12 := .split 2 0xb260b410 4 6 (-184920933208459) box27034_10_gram36 box27034_10_gram37
private theorem box27034_10_gram35_checked : box27034_10_gram35.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram34_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram35_run box27034_10_gram35_left_eq box27034_10_gram35_right_eq box27034_10_gram36_checked box27034_10_gram37_checked

private def box27034_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram34_right.bind (run row27034Orientation.signs 2 0xb460b260))).map Grid.toRows)
private def box27034_10_gram38_run0 : Option (Grid 12) := box27034_10_gram38_run0Rows.map Grid.ofRows
private theorem box27034_10_gram38_run0_eq : (box27034_10_gram34_right.bind (run row27034Orientation.signs 2 0xb460b260)) = box27034_10_gram38_run0 := by decide +kernel

private theorem box27034_10_gram38_run : box27034_10_gram34_right.bind (run row27034Orientation.signs 2 0xb460b260) = box27034_10_gram38_run0 :=
  box27034_10_gram38_run0_eq

private def box27034_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram38_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram38_left : Option (Grid 12) := box27034_10_gram38_leftRows.map Grid.ofRows
private theorem box27034_10_gram38_left_eq : splitChild? row27034Orientation.signs box27034_10_gram38_run0 0 0 4 6 (-184920933208459) false = box27034_10_gram38_left := by decide +kernel

private def box27034_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram38_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram38_right : Option (Grid 12) := box27034_10_gram38_rightRows.map Grid.ofRows
private theorem box27034_10_gram38_right_eq : splitChild? row27034Orientation.signs box27034_10_gram38_run0 0 0 4 6 (-184920933208459) true = box27034_10_gram38_right := by decide +kernel

private def box27034_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram38_left.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b496))).map Grid.toRows)
private def box27034_10_gram39_run0 : Option (Grid 12) := box27034_10_gram39_run0Rows.map Grid.ofRows
private theorem box27034_10_gram39_run0_eq : (box27034_10_gram38_left.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b496)) = box27034_10_gram39_run0 := by decide +kernel

private theorem box27034_10_gram39_run : box27034_10_gram38_left.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b496) = box27034_10_gram39_run0 :=
  box27034_10_gram39_run0_eq

def box27034_10_gram39 : Tree 12 := .close 6 0xb960b92092b690b4b964b496
private theorem box27034_10_gram39_checked : box27034_10_gram39.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram39_run (by decide +kernel)

private def box27034_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram38_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460))).map Grid.toRows)
private def box27034_10_gram40_run0 : Option (Grid 12) := box27034_10_gram40_run0Rows.map Grid.ofRows
private theorem box27034_10_gram40_run0_eq : (box27034_10_gram38_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460)) = box27034_10_gram40_run0 := by decide +kernel

private theorem box27034_10_gram40_run : box27034_10_gram38_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460) = box27034_10_gram40_run0 :=
  box27034_10_gram40_run0_eq

def box27034_10_gram40 : Tree 12 := .close 5 0x429692b4b96442b0b460
private theorem box27034_10_gram40_checked : box27034_10_gram40.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram40_run (by decide +kernel)

def box27034_10_gram38 : Tree 12 := .split 2 0xb460b260 4 6 (-184920933208459) box27034_10_gram39 box27034_10_gram40
private theorem box27034_10_gram38_checked : box27034_10_gram38.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram34_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram38_run box27034_10_gram38_left_eq box27034_10_gram38_right_eq box27034_10_gram39_checked box27034_10_gram40_checked

def box27034_10_gram34 : Tree 12 := .split 5 0x904393646310614061b0 0 11 (-3154086214724) box27034_10_gram35 box27034_10_gram38
private theorem box27034_10_gram34_checked : box27034_10_gram34.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram32_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram34_run box27034_10_gram34_left_eq box27034_10_gram34_right_eq box27034_10_gram35_checked box27034_10_gram38_checked

def box27034_10_gram32 : Tree 12 := .split 1 0xb496 0 6 (57518962767108) box27034_10_gram33 box27034_10_gram34
private theorem box27034_10_gram32_checked : box27034_10_gram32.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram32_run box27034_10_gram32_left_eq box27034_10_gram32_right_eq box27034_10_gram33_checked box27034_10_gram34_checked

private def box27034_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram31_right.bind (run row27034Orientation.signs 1 0x50b1))).map Grid.toRows)
private def box27034_10_gram41_run0 : Option (Grid 12) := box27034_10_gram41_run0Rows.map Grid.ofRows
private theorem box27034_10_gram41_run0_eq : (box27034_10_gram31_right.bind (run row27034Orientation.signs 1 0x50b1)) = box27034_10_gram41_run0 := by decide +kernel

private theorem box27034_10_gram41_run : box27034_10_gram31_right.bind (run row27034Orientation.signs 1 0x50b1) = box27034_10_gram41_run0 :=
  box27034_10_gram41_run0_eq

private def box27034_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram41_run0 0 0 0 6 (57518962767108) false).map Grid.toRows)
private def box27034_10_gram41_left : Option (Grid 12) := box27034_10_gram41_leftRows.map Grid.ofRows
private theorem box27034_10_gram41_left_eq : splitChild? row27034Orientation.signs box27034_10_gram41_run0 0 0 0 6 (57518962767108) false = box27034_10_gram41_left := by decide +kernel

private def box27034_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram41_run0 0 0 0 6 (57518962767108) true).map Grid.toRows)
private def box27034_10_gram41_right : Option (Grid 12) := box27034_10_gram41_rightRows.map Grid.ofRows
private theorem box27034_10_gram41_right_eq : splitChild? row27034Orientation.signs box27034_10_gram41_run0 0 0 0 6 (57518962767108) true = box27034_10_gram41_right := by decide +kernel

private def box27034_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram41_left.bind (run row27034Orientation.signs 10 0xb96464b0b460b94064b990b6b496b94090b6b460))).map Grid.toRows)
private def box27034_10_gram42_run0 : Option (Grid 12) := box27034_10_gram42_run0Rows.map Grid.ofRows
private theorem box27034_10_gram42_run0_eq : (box27034_10_gram41_left.bind (run row27034Orientation.signs 10 0xb96464b0b460b94064b990b6b496b94090b6b460)) = box27034_10_gram42_run0 := by decide +kernel

private theorem box27034_10_gram42_run : box27034_10_gram41_left.bind (run row27034Orientation.signs 10 0xb96464b0b460b94064b990b6b496b94090b6b460) = box27034_10_gram42_run0 :=
  box27034_10_gram42_run0_eq

def box27034_10_gram42 : Tree 12 := .close 10 0xb96464b0b460b94064b990b6b496b94090b6b460
private theorem box27034_10_gram42_checked : box27034_10_gram42.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram42_run (by decide +kernel)

private def box27034_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram41_right.bind (run row27034Orientation.signs 5 0x904393646340631061b0))).map Grid.toRows)
private def box27034_10_gram43_run0 : Option (Grid 12) := box27034_10_gram43_run0Rows.map Grid.ofRows
private theorem box27034_10_gram43_run0_eq : (box27034_10_gram41_right.bind (run row27034Orientation.signs 5 0x904393646340631061b0)) = box27034_10_gram43_run0 := by decide +kernel

private theorem box27034_10_gram43_run : box27034_10_gram41_right.bind (run row27034Orientation.signs 5 0x904393646340631061b0) = box27034_10_gram43_run0 :=
  box27034_10_gram43_run0_eq

private def box27034_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram43_run0 0 0 0 11 (-3154086214724) false).map Grid.toRows)
private def box27034_10_gram43_left : Option (Grid 12) := box27034_10_gram43_leftRows.map Grid.ofRows
private theorem box27034_10_gram43_left_eq : splitChild? row27034Orientation.signs box27034_10_gram43_run0 0 0 0 11 (-3154086214724) false = box27034_10_gram43_left := by decide +kernel

private def box27034_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram43_run0 0 0 0 11 (-3154086214724) true).map Grid.toRows)
private def box27034_10_gram43_right : Option (Grid 12) := box27034_10_gram43_rightRows.map Grid.ofRows
private theorem box27034_10_gram43_right_eq : splitChild? row27034Orientation.signs box27034_10_gram43_run0 0 0 0 11 (-3154086214724) true = box27034_10_gram43_right := by decide +kernel

private def box27034_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram43_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_10_gram44_run0 : Option (Grid 12) := box27034_10_gram44_run0Rows.map Grid.ofRows
private theorem box27034_10_gram44_run0_eq : (box27034_10_gram43_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_10_gram44_run0 := by decide +kernel

private theorem box27034_10_gram44_run : box27034_10_gram43_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_10_gram44_run0 :=
  box27034_10_gram44_run0_eq

private def box27034_10_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram44_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box27034_10_gram44_left : Option (Grid 12) := box27034_10_gram44_leftRows.map Grid.ofRows
private theorem box27034_10_gram44_left_eq : splitChild? row27034Orientation.signs box27034_10_gram44_run0 0 0 4 6 (-139059443395828) false = box27034_10_gram44_left := by decide +kernel

private def box27034_10_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram44_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box27034_10_gram44_right : Option (Grid 12) := box27034_10_gram44_rightRows.map Grid.ofRows
private theorem box27034_10_gram44_right_eq : splitChild? row27034Orientation.signs box27034_10_gram44_run0 0 0 4 6 (-139059443395828) true = box27034_10_gram44_right := by decide +kernel

private def box27034_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram44_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460))).map Grid.toRows)
private def box27034_10_gram45_run0 : Option (Grid 12) := box27034_10_gram45_run0Rows.map Grid.ofRows
private theorem box27034_10_gram45_run0_eq : (box27034_10_gram44_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460)) = box27034_10_gram45_run0 := by decide +kernel

private theorem box27034_10_gram45_run : box27034_10_gram44_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460) = box27034_10_gram45_run0 :=
  box27034_10_gram45_run0_eq

def box27034_10_gram45 : Tree 12 := .close 7 0x9064906292b0b96090b4b964b460
private theorem box27034_10_gram45_checked : box27034_10_gram45.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram44_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram45_run (by decide +kernel)

private def box27034_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram44_right.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460))).map Grid.toRows)
private def box27034_10_gram46_run0 : Option (Grid 12) := box27034_10_gram46_run0Rows.map Grid.ofRows
private theorem box27034_10_gram46_run0_eq : (box27034_10_gram44_right.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460)) = box27034_10_gram46_run0 := by decide +kernel

private theorem box27034_10_gram46_run : box27034_10_gram44_right.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460) = box27034_10_gram46_run0 :=
  box27034_10_gram46_run0_eq

def box27034_10_gram46 : Tree 12 := .close 5 0x906292b090b4b964b460
private theorem box27034_10_gram46_checked : box27034_10_gram46.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram44_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram46_run (by decide +kernel)

def box27034_10_gram44 : Tree 12 := .split 1 0xb260 4 6 (-139059443395828) box27034_10_gram45 box27034_10_gram46
private theorem box27034_10_gram44_checked : box27034_10_gram44.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram43_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram44_run box27034_10_gram44_left_eq box27034_10_gram44_right_eq box27034_10_gram45_checked box27034_10_gram46_checked

private def box27034_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram43_right.bind (run row27034Orientation.signs 29 0x9064905490629532526195415341504165b054b052b0b460b240324061406420429692b3b963504154b032b0b3402140504154b042b0b460b260))).map Grid.toRows)
private def box27034_10_gram47_run0 : Option (Grid 12) := box27034_10_gram47_run0Rows.map Grid.ofRows
private theorem box27034_10_gram47_run0_eq : (box27034_10_gram43_right.bind (run row27034Orientation.signs 29 0x9064905490629532526195415341504165b054b052b0b460b240324061406420429692b3b963504154b032b0b3402140504154b042b0b460b260)) = box27034_10_gram47_run0 := by decide +kernel

private theorem box27034_10_gram47_run : box27034_10_gram43_right.bind (run row27034Orientation.signs 29 0x9064905490629532526195415341504165b054b052b0b460b240324061406420429692b3b963504154b032b0b3402140504154b042b0b460b260) = box27034_10_gram47_run0 :=
  box27034_10_gram47_run0_eq

def box27034_10_gram47 : Tree 12 := .close 29 0x9064905490629532526195415341504165b054b052b0b460b240324061406420429692b3b963504154b032b0b3402140504154b042b0b460b260
private theorem box27034_10_gram47_checked : box27034_10_gram47.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram43_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram47_run (by decide +kernel)

def box27034_10_gram43 : Tree 12 := .split 5 0x904393646340631061b0 0 11 (-3154086214724) box27034_10_gram44 box27034_10_gram47
private theorem box27034_10_gram43_checked : box27034_10_gram43.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram41_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram43_run box27034_10_gram43_left_eq box27034_10_gram43_right_eq box27034_10_gram44_checked box27034_10_gram47_checked

def box27034_10_gram41 : Tree 12 := .split 1 0x50b1 0 6 (57518962767108) box27034_10_gram42 box27034_10_gram43
private theorem box27034_10_gram41_checked : box27034_10_gram41.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram31_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram41_run box27034_10_gram41_left_eq box27034_10_gram41_right_eq box27034_10_gram42_checked box27034_10_gram43_checked

def box27034_10_gram31 : Tree 12 := .split 1 0xb410 4 6 (-161990188302143) box27034_10_gram32 box27034_10_gram41
private theorem box27034_10_gram31_checked : box27034_10_gram31.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram31_run box27034_10_gram31_left_eq box27034_10_gram31_right_eq box27034_10_gram32_checked box27034_10_gram41_checked

def box27034_10_gram7 : Tree 12 := .split 2 0x90626140 0 11 (-26599171140224) box27034_10_gram8 box27034_10_gram31
private theorem box27034_10_gram7_checked : box27034_10_gram7.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram7_run box27034_10_gram7_left_eq box27034_10_gram7_right_eq box27034_10_gram8_checked box27034_10_gram31_checked

private theorem box27034_10_gram48_run : box27034_10_gram6_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram6_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram6_right

private def box27034_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram6_right 0 0 0 11 (-26599171140224) false).map Grid.toRows)
private def box27034_10_gram48_left : Option (Grid 12) := box27034_10_gram48_leftRows.map Grid.ofRows
private theorem box27034_10_gram48_left_eq : splitChild? row27034Orientation.signs box27034_10_gram6_right 0 0 0 11 (-26599171140224) false = box27034_10_gram48_left := by decide +kernel

private def box27034_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram6_right 0 0 0 11 (-26599171140224) true).map Grid.toRows)
private def box27034_10_gram48_right : Option (Grid 12) := box27034_10_gram48_rightRows.map Grid.ofRows
private theorem box27034_10_gram48_right_eq : splitChild? row27034Orientation.signs box27034_10_gram6_right 0 0 0 11 (-26599171140224) true = box27034_10_gram48_right := by decide +kernel

private def box27034_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram48_left.bind (run row27034Orientation.signs 5 0x90b660b261b0b410b210))).map Grid.toRows)
private def box27034_10_gram49_run0 : Option (Grid 12) := box27034_10_gram49_run0Rows.map Grid.ofRows
private theorem box27034_10_gram49_run0_eq : (box27034_10_gram48_left.bind (run row27034Orientation.signs 5 0x90b660b261b0b410b210)) = box27034_10_gram49_run0 := by decide +kernel

private theorem box27034_10_gram49_run : box27034_10_gram48_left.bind (run row27034Orientation.signs 5 0x90b660b261b0b410b210) = box27034_10_gram49_run0 :=
  box27034_10_gram49_run0_eq

private def box27034_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram49_run0 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box27034_10_gram49_left : Option (Grid 12) := box27034_10_gram49_leftRows.map Grid.ofRows
private theorem box27034_10_gram49_left_eq : splitChild? row27034Orientation.signs box27034_10_gram49_run0 0 0 4 6 (-161990188302143) false = box27034_10_gram49_left := by decide +kernel

private def box27034_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram49_run0 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box27034_10_gram49_right : Option (Grid 12) := box27034_10_gram49_rightRows.map Grid.ofRows
private theorem box27034_10_gram49_right_eq : splitChild? row27034Orientation.signs box27034_10_gram49_run0 0 0 4 6 (-161990188302143) true = box27034_10_gram49_right := by decide +kernel

private def box27034_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram49_left.bind (run row27034Orientation.signs 11 0xb094906292b1b26191b02160b140614090b4b964b460))).map Grid.toRows)
private def box27034_10_gram50_run0 : Option (Grid 12) := box27034_10_gram50_run0Rows.map Grid.ofRows
private theorem box27034_10_gram50_run0_eq : (box27034_10_gram49_left.bind (run row27034Orientation.signs 11 0xb094906292b1b26191b02160b140614090b4b964b460)) = box27034_10_gram50_run0 := by decide +kernel

private theorem box27034_10_gram50_run : box27034_10_gram49_left.bind (run row27034Orientation.signs 11 0xb094906292b1b26191b02160b140614090b4b964b460) = box27034_10_gram50_run0 :=
  box27034_10_gram50_run0_eq

def box27034_10_gram50 : Tree 12 := .close 11 0xb094906292b1b26191b02160b140614090b4b964b460
private theorem box27034_10_gram50_checked : box27034_10_gram50.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram49_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram50_run (by decide +kernel)

private def box27034_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram49_right.bind (run row27034Orientation.signs 2 0x63106140))).map Grid.toRows)
private def box27034_10_gram51_run0 : Option (Grid 12) := box27034_10_gram51_run0Rows.map Grid.ofRows
private theorem box27034_10_gram51_run0_eq : (box27034_10_gram49_right.bind (run row27034Orientation.signs 2 0x63106140)) = box27034_10_gram51_run0 := by decide +kernel

private theorem box27034_10_gram51_run : box27034_10_gram49_right.bind (run row27034Orientation.signs 2 0x63106140) = box27034_10_gram51_run0 :=
  box27034_10_gram51_run0_eq

private def box27034_10_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram51_run0 0 0 0 11 (-50044256065724) false).map Grid.toRows)
private def box27034_10_gram51_left : Option (Grid 12) := box27034_10_gram51_leftRows.map Grid.ofRows
private theorem box27034_10_gram51_left_eq : splitChild? row27034Orientation.signs box27034_10_gram51_run0 0 0 0 11 (-50044256065724) false = box27034_10_gram51_left := by decide +kernel

private def box27034_10_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram51_run0 0 0 0 11 (-50044256065724) true).map Grid.toRows)
private def box27034_10_gram51_right : Option (Grid 12) := box27034_10_gram51_rightRows.map Grid.ofRows
private theorem box27034_10_gram51_right_eq : splitChild? row27034Orientation.signs box27034_10_gram51_run0 0 0 0 11 (-50044256065724) true = box27034_10_gram51_right := by decide +kernel

private def box27034_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram51_left.bind (run row27034Orientation.signs 18 0x906460b2906292b1b26191b02160b140614090b4b96460b2b26161b021b0b460b140b410))).map Grid.toRows)
private def box27034_10_gram52_run0 : Option (Grid 12) := box27034_10_gram52_run0Rows.map Grid.ofRows
private theorem box27034_10_gram52_run0_eq : (box27034_10_gram51_left.bind (run row27034Orientation.signs 18 0x906460b2906292b1b26191b02160b140614090b4b96460b2b26161b021b0b460b140b410)) = box27034_10_gram52_run0 := by decide +kernel

private theorem box27034_10_gram52_run : box27034_10_gram51_left.bind (run row27034Orientation.signs 18 0x906460b2906292b1b26191b02160b140614090b4b96460b2b26161b021b0b460b140b410) = box27034_10_gram52_run0 :=
  box27034_10_gram52_run0_eq

def box27034_10_gram52 : Tree 12 := .close 18 0x906460b2906292b1b26191b02160b140614090b4b96460b2b26161b021b0b460b140b410
private theorem box27034_10_gram52_checked : box27034_10_gram52.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram51_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram52_run (by decide +kernel)

private def box27034_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram51_right.bind (run row27034Orientation.signs 7 0x90b6b96460b2b46021b0b260b410))).map Grid.toRows)
private def box27034_10_gram53_run0 : Option (Grid 12) := box27034_10_gram53_run0Rows.map Grid.ofRows
private theorem box27034_10_gram53_run0_eq : (box27034_10_gram51_right.bind (run row27034Orientation.signs 7 0x90b6b96460b2b46021b0b260b410)) = box27034_10_gram53_run0 := by decide +kernel

private theorem box27034_10_gram53_run : box27034_10_gram51_right.bind (run row27034Orientation.signs 7 0x90b6b96460b2b46021b0b260b410) = box27034_10_gram53_run0 :=
  box27034_10_gram53_run0_eq

private def box27034_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram53_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box27034_10_gram53_left : Option (Grid 12) := box27034_10_gram53_leftRows.map Grid.ofRows
private theorem box27034_10_gram53_left_eq : splitChild? row27034Orientation.signs box27034_10_gram53_run0 0 0 4 6 (-139059443395828) false = box27034_10_gram53_left := by decide +kernel

private def box27034_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram53_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box27034_10_gram53_right : Option (Grid 12) := box27034_10_gram53_rightRows.map Grid.ofRows
private theorem box27034_10_gram53_right_eq : splitChild? row27034Orientation.signs box27034_10_gram53_run0 0 0 4 6 (-139059443395828) true = box27034_10_gram53_right := by decide +kernel

private def box27034_10_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram53_left.bind (run row27034Orientation.signs 11 0x9062923191b0321090b4b9649364b460216063406140))).map Grid.toRows)
private def box27034_10_gram54_run0 : Option (Grid 12) := box27034_10_gram54_run0Rows.map Grid.ofRows
private theorem box27034_10_gram54_run0_eq : (box27034_10_gram53_left.bind (run row27034Orientation.signs 11 0x9062923191b0321090b4b9649364b460216063406140)) = box27034_10_gram54_run0 := by decide +kernel

private theorem box27034_10_gram54_run : box27034_10_gram53_left.bind (run row27034Orientation.signs 11 0x9062923191b0321090b4b9649364b460216063406140) = box27034_10_gram54_run0 :=
  box27034_10_gram54_run0_eq

def box27034_10_gram54 : Tree 12 := .close 11 0x9062923191b0321090b4b9649364b460216063406140
private theorem box27034_10_gram54_checked : box27034_10_gram54.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram53_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram54_run (by decide +kernel)

private def box27034_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram53_right.bind (run row27034Orientation.signs 6 0x60949064906292b690b4b964))).map Grid.toRows)
private def box27034_10_gram55_run0 : Option (Grid 12) := box27034_10_gram55_run0Rows.map Grid.ofRows
private theorem box27034_10_gram55_run0_eq : (box27034_10_gram53_right.bind (run row27034Orientation.signs 6 0x60949064906292b690b4b964)) = box27034_10_gram55_run0 := by decide +kernel

private theorem box27034_10_gram55_run : box27034_10_gram53_right.bind (run row27034Orientation.signs 6 0x60949064906292b690b4b964) = box27034_10_gram55_run0 :=
  box27034_10_gram55_run0_eq

def box27034_10_gram55 : Tree 12 := .close 6 0x60949064906292b690b4b964
private theorem box27034_10_gram55_checked : box27034_10_gram55.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram53_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram55_run (by decide +kernel)

def box27034_10_gram53 : Tree 12 := .split 7 0x90b6b96460b2b46021b0b260b410 4 6 (-139059443395828) box27034_10_gram54 box27034_10_gram55
private theorem box27034_10_gram53_checked : box27034_10_gram53.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram51_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram53_run box27034_10_gram53_left_eq box27034_10_gram53_right_eq box27034_10_gram54_checked box27034_10_gram55_checked

def box27034_10_gram51 : Tree 12 := .split 2 0x63106140 0 11 (-50044256065724) box27034_10_gram52 box27034_10_gram53
private theorem box27034_10_gram51_checked : box27034_10_gram51.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram49_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram51_run box27034_10_gram51_left_eq box27034_10_gram51_right_eq box27034_10_gram52_checked box27034_10_gram53_checked

def box27034_10_gram49 : Tree 12 := .split 5 0x90b660b261b0b410b210 4 6 (-161990188302143) box27034_10_gram50 box27034_10_gram51
private theorem box27034_10_gram49_checked : box27034_10_gram49.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram48_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram49_run box27034_10_gram49_left_eq box27034_10_gram49_right_eq box27034_10_gram50_checked box27034_10_gram51_checked

private def box27034_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram48_right.bind (run row27034Orientation.signs 2 0x61b0b410))).map Grid.toRows)
private def box27034_10_gram56_run0 : Option (Grid 12) := box27034_10_gram56_run0Rows.map Grid.ofRows
private theorem box27034_10_gram56_run0_eq : (box27034_10_gram48_right.bind (run row27034Orientation.signs 2 0x61b0b410)) = box27034_10_gram56_run0 := by decide +kernel

private theorem box27034_10_gram56_run : box27034_10_gram48_right.bind (run row27034Orientation.signs 2 0x61b0b410) = box27034_10_gram56_run0 :=
  box27034_10_gram56_run0_eq

private def box27034_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram56_run0 0 0 4 6 (-161990188302143) false).map Grid.toRows)
private def box27034_10_gram56_left : Option (Grid 12) := box27034_10_gram56_leftRows.map Grid.ofRows
private theorem box27034_10_gram56_left_eq : splitChild? row27034Orientation.signs box27034_10_gram56_run0 0 0 4 6 (-161990188302143) false = box27034_10_gram56_left := by decide +kernel

private def box27034_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram56_run0 0 0 4 6 (-161990188302143) true).map Grid.toRows)
private def box27034_10_gram56_right : Option (Grid 12) := box27034_10_gram56_rightRows.map Grid.ofRows
private theorem box27034_10_gram56_right_eq : splitChild? row27034Orientation.signs box27034_10_gram56_run0 0 0 4 6 (-161990188302143) true = box27034_10_gram56_right := by decide +kernel

private def box27034_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram56_left.bind (run row27034Orientation.signs 5 0x936442b6b49663946340))).map Grid.toRows)
private def box27034_10_gram57_run0 : Option (Grid 12) := box27034_10_gram57_run0Rows.map Grid.ofRows
private theorem box27034_10_gram57_run0_eq : (box27034_10_gram56_left.bind (run row27034Orientation.signs 5 0x936442b6b49663946340)) = box27034_10_gram57_run0 := by decide +kernel

private theorem box27034_10_gram57_run : box27034_10_gram56_left.bind (run row27034Orientation.signs 5 0x936442b6b49663946340) = box27034_10_gram57_run0 :=
  box27034_10_gram57_run0_eq

private def box27034_10_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram57_run0 0 0 0 6 (123141551967805) false).map Grid.toRows)
private def box27034_10_gram57_left : Option (Grid 12) := box27034_10_gram57_leftRows.map Grid.ofRows
private theorem box27034_10_gram57_left_eq : splitChild? row27034Orientation.signs box27034_10_gram57_run0 0 0 0 6 (123141551967805) false = box27034_10_gram57_left := by decide +kernel

private def box27034_10_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram57_run0 0 0 0 6 (123141551967805) true).map Grid.toRows)
private def box27034_10_gram57_right : Option (Grid 12) := box27034_10_gram57_rightRows.map Grid.ofRows
private theorem box27034_10_gram57_right_eq : splitChild? row27034Orientation.signs box27034_10_gram57_run0 0 0 0 6 (123141551967805) true = box27034_10_gram57_right := by decide +kernel

private def box27034_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram57_left.bind (run row27034Orientation.signs 4 0x9043936490626340))).map Grid.toRows)
private def box27034_10_gram58_run0 : Option (Grid 12) := box27034_10_gram58_run0Rows.map Grid.ofRows
private theorem box27034_10_gram58_run0_eq : (box27034_10_gram57_left.bind (run row27034Orientation.signs 4 0x9043936490626340)) = box27034_10_gram58_run0 := by decide +kernel

private theorem box27034_10_gram58_run : box27034_10_gram57_left.bind (run row27034Orientation.signs 4 0x9043936490626340) = box27034_10_gram58_run0 :=
  box27034_10_gram58_run0_eq

private def box27034_10_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram58_run0 0 0 0 11 (-3154086214724) false).map Grid.toRows)
private def box27034_10_gram58_left : Option (Grid 12) := box27034_10_gram58_leftRows.map Grid.ofRows
private theorem box27034_10_gram58_left_eq : splitChild? row27034Orientation.signs box27034_10_gram58_run0 0 0 0 11 (-3154086214724) false = box27034_10_gram58_left := by decide +kernel

private def box27034_10_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram58_run0 0 0 0 11 (-3154086214724) true).map Grid.toRows)
private def box27034_10_gram58_right : Option (Grid 12) := box27034_10_gram58_rightRows.map Grid.ofRows
private theorem box27034_10_gram58_right_eq : splitChild? row27034Orientation.signs box27034_10_gram58_run0 0 0 0 11 (-3154086214724) true = box27034_10_gram58_right := by decide +kernel

private def box27034_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram58_left.bind (run row27034Orientation.signs 2 0xb260b410))).map Grid.toRows)
private def box27034_10_gram59_run0 : Option (Grid 12) := box27034_10_gram59_run0Rows.map Grid.ofRows
private theorem box27034_10_gram59_run0_eq : (box27034_10_gram58_left.bind (run row27034Orientation.signs 2 0xb260b410)) = box27034_10_gram59_run0 := by decide +kernel

private theorem box27034_10_gram59_run : box27034_10_gram58_left.bind (run row27034Orientation.signs 2 0xb260b410) = box27034_10_gram59_run0 :=
  box27034_10_gram59_run0_eq

private def box27034_10_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram59_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram59_left : Option (Grid 12) := box27034_10_gram59_leftRows.map Grid.ofRows
private theorem box27034_10_gram59_left_eq : splitChild? row27034Orientation.signs box27034_10_gram59_run0 0 0 4 6 (-184920933208459) false = box27034_10_gram59_left := by decide +kernel

private def box27034_10_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram59_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram59_right : Option (Grid 12) := box27034_10_gram59_rightRows.map Grid.ofRows
private theorem box27034_10_gram59_right_eq : splitChild? row27034Orientation.signs box27034_10_gram59_run0 0 0 4 6 (-184920933208459) true = box27034_10_gram59_right := by decide +kernel

private def box27034_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram59_left.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460))).map Grid.toRows)
private def box27034_10_gram60_run0 : Option (Grid 12) := box27034_10_gram60_run0Rows.map Grid.ofRows
private theorem box27034_10_gram60_run0_eq : (box27034_10_gram59_left.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460)) = box27034_10_gram60_run0 := by decide +kernel

private theorem box27034_10_gram60_run : box27034_10_gram59_left.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460) = box27034_10_gram60_run0 :=
  box27034_10_gram60_run0_eq

def box27034_10_gram60 : Tree 12 := .close 5 0x429692b4b96442b0b460
private theorem box27034_10_gram60_checked : box27034_10_gram60.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram59_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram60_run (by decide +kernel)

private def box27034_10_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram59_right.bind (run row27034Orientation.signs 5 0x906292b0b96090b4b964))).map Grid.toRows)
private def box27034_10_gram61_run0 : Option (Grid 12) := box27034_10_gram61_run0Rows.map Grid.ofRows
private theorem box27034_10_gram61_run0_eq : (box27034_10_gram59_right.bind (run row27034Orientation.signs 5 0x906292b0b96090b4b964)) = box27034_10_gram61_run0 := by decide +kernel

private theorem box27034_10_gram61_run : box27034_10_gram59_right.bind (run row27034Orientation.signs 5 0x906292b0b96090b4b964) = box27034_10_gram61_run0 :=
  box27034_10_gram61_run0_eq

def box27034_10_gram61 : Tree 12 := .close 5 0x906292b0b96090b4b964
private theorem box27034_10_gram61_checked : box27034_10_gram61.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram59_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram61_run (by decide +kernel)

def box27034_10_gram59 : Tree 12 := .split 2 0xb260b410 4 6 (-184920933208459) box27034_10_gram60 box27034_10_gram61
private theorem box27034_10_gram59_checked : box27034_10_gram59.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram58_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram59_run box27034_10_gram59_left_eq box27034_10_gram59_right_eq box27034_10_gram60_checked box27034_10_gram61_checked

private def box27034_10_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram58_right.bind (run row27034Orientation.signs 2 0xb260b410))).map Grid.toRows)
private def box27034_10_gram62_run0 : Option (Grid 12) := box27034_10_gram62_run0Rows.map Grid.ofRows
private theorem box27034_10_gram62_run0_eq : (box27034_10_gram58_right.bind (run row27034Orientation.signs 2 0xb260b410)) = box27034_10_gram62_run0 := by decide +kernel

private theorem box27034_10_gram62_run : box27034_10_gram58_right.bind (run row27034Orientation.signs 2 0xb260b410) = box27034_10_gram62_run0 :=
  box27034_10_gram62_run0_eq

private def box27034_10_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram62_run0 0 0 4 6 (-184920933208459) false).map Grid.toRows)
private def box27034_10_gram62_left : Option (Grid 12) := box27034_10_gram62_leftRows.map Grid.ofRows
private theorem box27034_10_gram62_left_eq : splitChild? row27034Orientation.signs box27034_10_gram62_run0 0 0 4 6 (-184920933208459) false = box27034_10_gram62_left := by decide +kernel

private def box27034_10_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram62_run0 0 0 4 6 (-184920933208459) true).map Grid.toRows)
private def box27034_10_gram62_right : Option (Grid 12) := box27034_10_gram62_rightRows.map Grid.ofRows
private theorem box27034_10_gram62_right_eq : splitChild? row27034Orientation.signs box27034_10_gram62_run0 0 0 4 6 (-184920933208459) true = box27034_10_gram62_right := by decide +kernel

private def box27034_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram62_left.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460))).map Grid.toRows)
private def box27034_10_gram63_run0 : Option (Grid 12) := box27034_10_gram63_run0Rows.map Grid.ofRows
private theorem box27034_10_gram63_run0_eq : (box27034_10_gram62_left.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460)) = box27034_10_gram63_run0 := by decide +kernel

private theorem box27034_10_gram63_run : box27034_10_gram62_left.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460) = box27034_10_gram63_run0 :=
  box27034_10_gram63_run0_eq

def box27034_10_gram63 : Tree 12 := .close 5 0x906292b090b4b964b460
private theorem box27034_10_gram63_checked : box27034_10_gram63.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram62_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram63_run (by decide +kernel)

private def box27034_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram62_right.bind (run row27034Orientation.signs 7 0x906292b090b4b9649063b4606340))).map Grid.toRows)
private def box27034_10_gram64_run0 : Option (Grid 12) := box27034_10_gram64_run0Rows.map Grid.ofRows
private theorem box27034_10_gram64_run0_eq : (box27034_10_gram62_right.bind (run row27034Orientation.signs 7 0x906292b090b4b9649063b4606340)) = box27034_10_gram64_run0 := by decide +kernel

private theorem box27034_10_gram64_run : box27034_10_gram62_right.bind (run row27034Orientation.signs 7 0x906292b090b4b9649063b4606340) = box27034_10_gram64_run0 :=
  box27034_10_gram64_run0_eq

def box27034_10_gram64 : Tree 12 := .close 7 0x906292b090b4b9649063b4606340
private theorem box27034_10_gram64_checked : box27034_10_gram64.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram62_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram64_run (by decide +kernel)

def box27034_10_gram62 : Tree 12 := .split 2 0xb260b410 4 6 (-184920933208459) box27034_10_gram63 box27034_10_gram64
private theorem box27034_10_gram62_checked : box27034_10_gram62.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram58_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram62_run box27034_10_gram62_left_eq box27034_10_gram62_right_eq box27034_10_gram63_checked box27034_10_gram64_checked

def box27034_10_gram58 : Tree 12 := .split 4 0x9043936490626340 0 11 (-3154086214724) box27034_10_gram59 box27034_10_gram62
private theorem box27034_10_gram58_checked : box27034_10_gram58.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram57_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram58_run box27034_10_gram58_left_eq box27034_10_gram58_right_eq box27034_10_gram59_checked box27034_10_gram62_checked

private def box27034_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram57_right.bind (run row27034Orientation.signs 7 0x60b29062b460b260906360b26340))).map Grid.toRows)
private def box27034_10_gram65_run0 : Option (Grid 12) := box27034_10_gram65_run0Rows.map Grid.ofRows
private theorem box27034_10_gram65_run0_eq : (box27034_10_gram57_right.bind (run row27034Orientation.signs 7 0x60b29062b460b260906360b26340)) = box27034_10_gram65_run0 := by decide +kernel

private theorem box27034_10_gram65_run : box27034_10_gram57_right.bind (run row27034Orientation.signs 7 0x60b29062b460b260906360b26340) = box27034_10_gram65_run0 :=
  box27034_10_gram65_run0_eq

private def box27034_10_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram65_run0 0 0 0 11 (-3154086214724) false).map Grid.toRows)
private def box27034_10_gram65_left : Option (Grid 12) := box27034_10_gram65_leftRows.map Grid.ofRows
private theorem box27034_10_gram65_left_eq : splitChild? row27034Orientation.signs box27034_10_gram65_run0 0 0 0 11 (-3154086214724) false = box27034_10_gram65_left := by decide +kernel

private def box27034_10_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram65_run0 0 0 0 11 (-3154086214724) true).map Grid.toRows)
private def box27034_10_gram65_right : Option (Grid 12) := box27034_10_gram65_rightRows.map Grid.ofRows
private theorem box27034_10_gram65_right_eq : splitChild? row27034Orientation.signs box27034_10_gram65_run0 0 0 0 11 (-3154086214724) true = box27034_10_gram65_right := by decide +kernel

private def box27034_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram65_left.bind (run row27034Orientation.signs 9 0x209692b490b4b96464b042b0b460b260b410))).map Grid.toRows)
private def box27034_10_gram66_run0 : Option (Grid 12) := box27034_10_gram66_run0Rows.map Grid.ofRows
private theorem box27034_10_gram66_run0_eq : (box27034_10_gram65_left.bind (run row27034Orientation.signs 9 0x209692b490b4b96464b042b0b460b260b410)) = box27034_10_gram66_run0 := by decide +kernel

private theorem box27034_10_gram66_run : box27034_10_gram65_left.bind (run row27034Orientation.signs 9 0x209692b490b4b96464b042b0b460b260b410) = box27034_10_gram66_run0 :=
  box27034_10_gram66_run0_eq

def box27034_10_gram66 : Tree 12 := .close 9 0x209692b490b4b96464b042b0b460b260b410
private theorem box27034_10_gram66_checked : box27034_10_gram66.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram65_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram66_run (by decide +kernel)

private def box27034_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram65_right.bind (run row27034Orientation.signs 9 0xb0949062b960924090b4b96442b0b260b410))).map Grid.toRows)
private def box27034_10_gram67_run0 : Option (Grid 12) := box27034_10_gram67_run0Rows.map Grid.ofRows
private theorem box27034_10_gram67_run0_eq : (box27034_10_gram65_right.bind (run row27034Orientation.signs 9 0xb0949062b960924090b4b96442b0b260b410)) = box27034_10_gram67_run0 := by decide +kernel

private theorem box27034_10_gram67_run : box27034_10_gram65_right.bind (run row27034Orientation.signs 9 0xb0949062b960924090b4b96442b0b260b410) = box27034_10_gram67_run0 :=
  box27034_10_gram67_run0_eq

def box27034_10_gram67 : Tree 12 := .close 9 0xb0949062b960924090b4b96442b0b260b410
private theorem box27034_10_gram67_checked : box27034_10_gram67.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram65_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram67_run (by decide +kernel)

def box27034_10_gram65 : Tree 12 := .split 7 0x60b29062b460b260906360b26340 0 11 (-3154086214724) box27034_10_gram66 box27034_10_gram67
private theorem box27034_10_gram65_checked : box27034_10_gram65.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram57_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram65_run box27034_10_gram65_left_eq box27034_10_gram65_right_eq box27034_10_gram66_checked box27034_10_gram67_checked

def box27034_10_gram57 : Tree 12 := .split 5 0x936442b6b49663946340 0 6 (123141551967805) box27034_10_gram58 box27034_10_gram65
private theorem box27034_10_gram57_checked : box27034_10_gram57.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram56_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram57_run box27034_10_gram57_left_eq box27034_10_gram57_right_eq box27034_10_gram58_checked box27034_10_gram65_checked

private theorem box27034_10_gram68_run : box27034_10_gram56_right.bind (run row27034Orientation.signs 0 0x0) = box27034_10_gram56_right :=
  run_from_zero row27034Orientation.signs 0 box27034_10_gram56_right

private def box27034_10_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram56_right 0 0 0 6 (123141551967805) false).map Grid.toRows)
private def box27034_10_gram68_left : Option (Grid 12) := box27034_10_gram68_leftRows.map Grid.ofRows
private theorem box27034_10_gram68_left_eq : splitChild? row27034Orientation.signs box27034_10_gram56_right 0 0 0 6 (123141551967805) false = box27034_10_gram68_left := by decide +kernel

private def box27034_10_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram56_right 0 0 0 6 (123141551967805) true).map Grid.toRows)
private def box27034_10_gram68_right : Option (Grid 12) := box27034_10_gram68_rightRows.map Grid.ofRows
private theorem box27034_10_gram68_right_eq : splitChild? row27034Orientation.signs box27034_10_gram56_right 0 0 0 6 (123141551967805) true = box27034_10_gram68_right := by decide +kernel

private def box27034_10_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram68_left.bind (run row27034Orientation.signs 3 0x936463106140))).map Grid.toRows)
private def box27034_10_gram69_run0 : Option (Grid 12) := box27034_10_gram69_run0Rows.map Grid.ofRows
private theorem box27034_10_gram69_run0_eq : (box27034_10_gram68_left.bind (run row27034Orientation.signs 3 0x936463106140)) = box27034_10_gram69_run0 := by decide +kernel

private theorem box27034_10_gram69_run : box27034_10_gram68_left.bind (run row27034Orientation.signs 3 0x936463106140) = box27034_10_gram69_run0 :=
  box27034_10_gram69_run0_eq

private def box27034_10_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram69_run0 0 0 0 11 (-3154086214724) false).map Grid.toRows)
private def box27034_10_gram69_left : Option (Grid 12) := box27034_10_gram69_leftRows.map Grid.ofRows
private theorem box27034_10_gram69_left_eq : splitChild? row27034Orientation.signs box27034_10_gram69_run0 0 0 0 11 (-3154086214724) false = box27034_10_gram69_left := by decide +kernel

private def box27034_10_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram69_run0 0 0 0 11 (-3154086214724) true).map Grid.toRows)
private def box27034_10_gram69_right : Option (Grid 12) := box27034_10_gram69_rightRows.map Grid.ofRows
private theorem box27034_10_gram69_right_eq : splitChild? row27034Orientation.signs box27034_10_gram69_run0 0 0 0 11 (-3154086214724) true = box27034_10_gram69_right := by decide +kernel

private def box27034_10_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram69_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_10_gram70_run0 : Option (Grid 12) := box27034_10_gram70_run0Rows.map Grid.ofRows
private theorem box27034_10_gram70_run0_eq : (box27034_10_gram69_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_10_gram70_run0 := by decide +kernel

private theorem box27034_10_gram70_run : box27034_10_gram69_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_10_gram70_run0 :=
  box27034_10_gram70_run0_eq

private def box27034_10_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram70_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box27034_10_gram70_left : Option (Grid 12) := box27034_10_gram70_leftRows.map Grid.ofRows
private theorem box27034_10_gram70_left_eq : splitChild? row27034Orientation.signs box27034_10_gram70_run0 0 0 4 6 (-139059443395828) false = box27034_10_gram70_left := by decide +kernel

private def box27034_10_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram70_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box27034_10_gram70_right : Option (Grid 12) := box27034_10_gram70_rightRows.map Grid.ofRows
private theorem box27034_10_gram70_right_eq : splitChild? row27034Orientation.signs box27034_10_gram70_run0 0 0 4 6 (-139059443395828) true = box27034_10_gram70_right := by decide +kernel

private def box27034_10_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram70_left.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_10_gram71_run0 : Option (Grid 12) := box27034_10_gram71_run0Rows.map Grid.ofRows
private theorem box27034_10_gram71_run0_eq : (box27034_10_gram70_left.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340)) = box27034_10_gram71_run0 := by decide +kernel

private theorem box27034_10_gram71_run : box27034_10_gram70_left.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340) = box27034_10_gram71_run0 :=
  box27034_10_gram71_run0_eq

def box27034_10_gram71 : Tree 12 := .close 8 0x9064906292b690b4b9649063b4606340
private theorem box27034_10_gram71_checked : box27034_10_gram71.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram70_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram71_run (by decide +kernel)

private def box27034_10_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram70_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_10_gram72_run0 : Option (Grid 12) := box27034_10_gram72_run0Rows.map Grid.ofRows
private theorem box27034_10_gram72_run0_eq : (box27034_10_gram70_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340)) = box27034_10_gram72_run0 := by decide +kernel

private theorem box27034_10_gram72_run : box27034_10_gram70_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340) = box27034_10_gram72_run0 :=
  box27034_10_gram72_run0_eq

def box27034_10_gram72 : Tree 12 := .close 8 0x9064906292b690b4b9649063b4606340
private theorem box27034_10_gram72_checked : box27034_10_gram72.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram70_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram72_run (by decide +kernel)

def box27034_10_gram70 : Tree 12 := .split 1 0xb260 4 6 (-139059443395828) box27034_10_gram71 box27034_10_gram72
private theorem box27034_10_gram70_checked : box27034_10_gram70.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram69_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram70_run box27034_10_gram70_left_eq box27034_10_gram70_right_eq box27034_10_gram71_checked box27034_10_gram72_checked

private def box27034_10_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram69_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_10_gram73_run0 : Option (Grid 12) := box27034_10_gram73_run0Rows.map Grid.ofRows
private theorem box27034_10_gram73_run0_eq : (box27034_10_gram69_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_10_gram73_run0 := by decide +kernel

private theorem box27034_10_gram73_run : box27034_10_gram69_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_10_gram73_run0 :=
  box27034_10_gram73_run0_eq

private def box27034_10_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram73_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box27034_10_gram73_left : Option (Grid 12) := box27034_10_gram73_leftRows.map Grid.ofRows
private theorem box27034_10_gram73_left_eq : splitChild? row27034Orientation.signs box27034_10_gram73_run0 0 0 4 6 (-139059443395828) false = box27034_10_gram73_left := by decide +kernel

private def box27034_10_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram73_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box27034_10_gram73_right : Option (Grid 12) := box27034_10_gram73_rightRows.map Grid.ofRows
private theorem box27034_10_gram73_right_eq : splitChild? row27034Orientation.signs box27034_10_gram73_run0 0 0 4 6 (-139059443395828) true = box27034_10_gram73_right := by decide +kernel

private def box27034_10_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram73_left.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_10_gram74_run0 : Option (Grid 12) := box27034_10_gram74_run0Rows.map Grid.ofRows
private theorem box27034_10_gram74_run0_eq : (box27034_10_gram73_left.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340)) = box27034_10_gram74_run0 := by decide +kernel

private theorem box27034_10_gram74_run : box27034_10_gram73_left.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340) = box27034_10_gram74_run0 :=
  box27034_10_gram74_run0_eq

def box27034_10_gram74 : Tree 12 := .close 8 0x9064906292b690b4b9649063b4606340
private theorem box27034_10_gram74_checked : box27034_10_gram74.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram73_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram74_run (by decide +kernel)

private def box27034_10_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram73_right.bind (run row27034Orientation.signs 8 0x906292b0b96090b4b9649063b4606340))).map Grid.toRows)
private def box27034_10_gram75_run0 : Option (Grid 12) := box27034_10_gram75_run0Rows.map Grid.ofRows
private theorem box27034_10_gram75_run0_eq : (box27034_10_gram73_right.bind (run row27034Orientation.signs 8 0x906292b0b96090b4b9649063b4606340)) = box27034_10_gram75_run0 := by decide +kernel

private theorem box27034_10_gram75_run : box27034_10_gram73_right.bind (run row27034Orientation.signs 8 0x906292b0b96090b4b9649063b4606340) = box27034_10_gram75_run0 :=
  box27034_10_gram75_run0_eq

def box27034_10_gram75 : Tree 12 := .close 8 0x906292b0b96090b4b9649063b4606340
private theorem box27034_10_gram75_checked : box27034_10_gram75.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram73_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram75_run (by decide +kernel)

def box27034_10_gram73 : Tree 12 := .split 1 0xb260 4 6 (-139059443395828) box27034_10_gram74 box27034_10_gram75
private theorem box27034_10_gram73_checked : box27034_10_gram73.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram69_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram73_run box27034_10_gram73_left_eq box27034_10_gram73_right_eq box27034_10_gram74_checked box27034_10_gram75_checked

def box27034_10_gram69 : Tree 12 := .split 3 0x936463106140 0 11 (-3154086214724) box27034_10_gram70 box27034_10_gram73
private theorem box27034_10_gram69_checked : box27034_10_gram69.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram68_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram69_run box27034_10_gram69_left_eq box27034_10_gram69_right_eq box27034_10_gram70_checked box27034_10_gram73_checked

private def box27034_10_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram68_right.bind (run row27034Orientation.signs 3 0x60b2b26060b2))).map Grid.toRows)
private def box27034_10_gram76_run0 : Option (Grid 12) := box27034_10_gram76_run0Rows.map Grid.ofRows
private theorem box27034_10_gram76_run0_eq : (box27034_10_gram68_right.bind (run row27034Orientation.signs 3 0x60b2b26060b2)) = box27034_10_gram76_run0 := by decide +kernel

private theorem box27034_10_gram76_run : box27034_10_gram68_right.bind (run row27034Orientation.signs 3 0x60b2b26060b2) = box27034_10_gram76_run0 :=
  box27034_10_gram76_run0_eq

private def box27034_10_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram76_run0 0 0 0 11 (-3154086214724) false).map Grid.toRows)
private def box27034_10_gram76_left : Option (Grid 12) := box27034_10_gram76_leftRows.map Grid.ofRows
private theorem box27034_10_gram76_left_eq : splitChild? row27034Orientation.signs box27034_10_gram76_run0 0 0 0 11 (-3154086214724) false = box27034_10_gram76_left := by decide +kernel

private def box27034_10_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram76_run0 0 0 0 11 (-3154086214724) true).map Grid.toRows)
private def box27034_10_gram76_right : Option (Grid 12) := box27034_10_gram76_rightRows.map Grid.ofRows
private theorem box27034_10_gram76_right_eq : splitChild? row27034Orientation.signs box27034_10_gram76_run0 0 0 0 11 (-3154086214724) true = box27034_10_gram76_right := by decide +kernel

private def box27034_10_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram76_left.bind (run row27034Orientation.signs 14 0x6094906292b092b690b49062b26092b690b6b96460b2b460b260b410))).map Grid.toRows)
private def box27034_10_gram77_run0 : Option (Grid 12) := box27034_10_gram77_run0Rows.map Grid.ofRows
private theorem box27034_10_gram77_run0_eq : (box27034_10_gram76_left.bind (run row27034Orientation.signs 14 0x6094906292b092b690b49062b26092b690b6b96460b2b460b260b410)) = box27034_10_gram77_run0 := by decide +kernel

private theorem box27034_10_gram77_run : box27034_10_gram76_left.bind (run row27034Orientation.signs 14 0x6094906292b092b690b49062b26092b690b6b96460b2b460b260b410) = box27034_10_gram77_run0 :=
  box27034_10_gram77_run0_eq

def box27034_10_gram77 : Tree 12 := .close 14 0x6094906292b092b690b49062b26092b690b6b96460b2b460b260b410
private theorem box27034_10_gram77_checked : box27034_10_gram77.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram76_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram77_run (by decide +kernel)

private def box27034_10_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram76_right.bind (run row27034Orientation.signs 4 0x90b69062b260b410))).map Grid.toRows)
private def box27034_10_gram78_run0 : Option (Grid 12) := box27034_10_gram78_run0Rows.map Grid.ofRows
private theorem box27034_10_gram78_run0_eq : (box27034_10_gram76_right.bind (run row27034Orientation.signs 4 0x90b69062b260b410)) = box27034_10_gram78_run0 := by decide +kernel

private theorem box27034_10_gram78_run : box27034_10_gram76_right.bind (run row27034Orientation.signs 4 0x90b69062b260b410) = box27034_10_gram78_run0 :=
  box27034_10_gram78_run0_eq

private def box27034_10_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram78_run0 0 0 4 6 (-139059443395828) false).map Grid.toRows)
private def box27034_10_gram78_left : Option (Grid 12) := box27034_10_gram78_leftRows.map Grid.ofRows
private theorem box27034_10_gram78_left_eq : splitChild? row27034Orientation.signs box27034_10_gram78_run0 0 0 4 6 (-139059443395828) false = box27034_10_gram78_left := by decide +kernel

private def box27034_10_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_10_gram78_run0 0 0 4 6 (-139059443395828) true).map Grid.toRows)
private def box27034_10_gram78_right : Option (Grid 12) := box27034_10_gram78_rightRows.map Grid.ofRows
private theorem box27034_10_gram78_right_eq : splitChild? row27034Orientation.signs box27034_10_gram78_run0 0 0 4 6 (-139059443395828) true = box27034_10_gram78_right := by decide +kernel

private def box27034_10_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram78_left.bind (run row27034Orientation.signs 7 0x9064906292b092b690b4b964b460))).map Grid.toRows)
private def box27034_10_gram79_run0 : Option (Grid 12) := box27034_10_gram79_run0Rows.map Grid.ofRows
private theorem box27034_10_gram79_run0_eq : (box27034_10_gram78_left.bind (run row27034Orientation.signs 7 0x9064906292b092b690b4b964b460)) = box27034_10_gram79_run0 := by decide +kernel

private theorem box27034_10_gram79_run : box27034_10_gram78_left.bind (run row27034Orientation.signs 7 0x9064906292b092b690b4b964b460) = box27034_10_gram79_run0 :=
  box27034_10_gram79_run0_eq

def box27034_10_gram79 : Tree 12 := .close 7 0x9064906292b092b690b4b964b460
private theorem box27034_10_gram79_checked : box27034_10_gram79.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram78_left = true :=
  Tree.checkToFrom_close_eq box27034_10_gram79_run (by decide +kernel)

private def box27034_10_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_10_gram78_right.bind (run row27034Orientation.signs 5 0x429692b6b96442b0b460))).map Grid.toRows)
private def box27034_10_gram80_run0 : Option (Grid 12) := box27034_10_gram80_run0Rows.map Grid.ofRows
private theorem box27034_10_gram80_run0_eq : (box27034_10_gram78_right.bind (run row27034Orientation.signs 5 0x429692b6b96442b0b460)) = box27034_10_gram80_run0 := by decide +kernel

private theorem box27034_10_gram80_run : box27034_10_gram78_right.bind (run row27034Orientation.signs 5 0x429692b6b96442b0b460) = box27034_10_gram80_run0 :=
  box27034_10_gram80_run0_eq

def box27034_10_gram80 : Tree 12 := .close 5 0x429692b6b96442b0b460
private theorem box27034_10_gram80_checked : box27034_10_gram80.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram78_right = true :=
  Tree.checkToFrom_close_eq box27034_10_gram80_run (by decide +kernel)

def box27034_10_gram78 : Tree 12 := .split 4 0x90b69062b260b410 4 6 (-139059443395828) box27034_10_gram79 box27034_10_gram80
private theorem box27034_10_gram78_checked : box27034_10_gram78.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram76_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram78_run box27034_10_gram78_left_eq box27034_10_gram78_right_eq box27034_10_gram79_checked box27034_10_gram80_checked

def box27034_10_gram76 : Tree 12 := .split 3 0x60b2b26060b2 0 11 (-3154086214724) box27034_10_gram77 box27034_10_gram78
private theorem box27034_10_gram76_checked : box27034_10_gram76.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram68_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram76_run box27034_10_gram76_left_eq box27034_10_gram76_right_eq box27034_10_gram77_checked box27034_10_gram78_checked

def box27034_10_gram68 : Tree 12 := .split 0 0x0 0 6 (123141551967805) box27034_10_gram69 box27034_10_gram76
private theorem box27034_10_gram68_checked : box27034_10_gram68.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram56_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram68_run box27034_10_gram68_left_eq box27034_10_gram68_right_eq box27034_10_gram69_checked box27034_10_gram76_checked

def box27034_10_gram56 : Tree 12 := .split 2 0x61b0b410 4 6 (-161990188302143) box27034_10_gram57 box27034_10_gram68
private theorem box27034_10_gram56_checked : box27034_10_gram56.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram48_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram56_run box27034_10_gram56_left_eq box27034_10_gram56_right_eq box27034_10_gram57_checked box27034_10_gram68_checked

def box27034_10_gram48 : Tree 12 := .split 0 0x0 0 11 (-26599171140224) box27034_10_gram49 box27034_10_gram56
private theorem box27034_10_gram48_checked : box27034_10_gram48.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box27034_10_gram48_run box27034_10_gram48_left_eq box27034_10_gram48_right_eq box27034_10_gram49_checked box27034_10_gram56_checked

def box27034_10_gram6 : Tree 12 := .split 1 0xb496 0 6 (90632206669966) box27034_10_gram7 box27034_10_gram48
theorem box27034_10_gram6_checked : box27034_10_gram6.checkToFrom row27034Orientation.signs (fun _ => false) box27034_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box27034_10_gram6_run box27034_10_gram6_left_eq box27034_10_gram6_right_eq box27034_10_gram7_checked box27034_10_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
