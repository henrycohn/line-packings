module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box11.Bounds

/-! # Gram checks for row 27034 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram5_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_11_gram6_run0 : Option (Grid 12) := box27034_11_gram6_run0Rows.map Grid.ofRows
private theorem box27034_11_gram6_run0_eq : (box27034_11_gram5_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_11_gram6_run0 := by decide +kernel

private theorem box27034_11_gram6_run : box27034_11_gram5_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_11_gram6_run0 :=
  box27034_11_gram6_run0_eq

private def box27034_11_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram6_run0 0 0 0 6 (91416101798388) false).map Grid.toRows)
private def box27034_11_gram6_left : Option (Grid 12) := box27034_11_gram6_leftRows.map Grid.ofRows
private theorem box27034_11_gram6_left_eq : splitChild? row27034Orientation.signs box27034_11_gram6_run0 0 0 0 6 (91416101798388) false = box27034_11_gram6_left := by decide +kernel

private def box27034_11_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram6_run0 0 0 0 6 (91416101798388) true).map Grid.toRows)
private def box27034_11_gram6_right : Option (Grid 12) := box27034_11_gram6_rightRows.map Grid.ofRows
private theorem box27034_11_gram6_right_eq : splitChild? row27034Orientation.signs box27034_11_gram6_run0 0 0 0 6 (91416101798388) true = box27034_11_gram6_right := by decide +kernel

private def box27034_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram6_left.bind (run row27034Orientation.signs 3 0x906242606140))).map Grid.toRows)
private def box27034_11_gram7_run0 : Option (Grid 12) := box27034_11_gram7_run0Rows.map Grid.ofRows
private theorem box27034_11_gram7_run0_eq : (box27034_11_gram6_left.bind (run row27034Orientation.signs 3 0x906242606140)) = box27034_11_gram7_run0 := by decide +kernel

private theorem box27034_11_gram7_run : box27034_11_gram6_left.bind (run row27034Orientation.signs 3 0x906242606140) = box27034_11_gram7_run0 :=
  box27034_11_gram7_run0_eq

private def box27034_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram7_run0 0 0 0 11 (-25701491096078) false).map Grid.toRows)
private def box27034_11_gram7_left : Option (Grid 12) := box27034_11_gram7_leftRows.map Grid.ofRows
private theorem box27034_11_gram7_left_eq : splitChild? row27034Orientation.signs box27034_11_gram7_run0 0 0 0 11 (-25701491096078) false = box27034_11_gram7_left := by decide +kernel

private def box27034_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram7_run0 0 0 0 11 (-25701491096078) true).map Grid.toRows)
private def box27034_11_gram7_right : Option (Grid 12) := box27034_11_gram7_rightRows.map Grid.ofRows
private theorem box27034_11_gram7_right_eq : splitChild? row27034Orientation.signs box27034_11_gram7_run0 0 0 0 11 (-25701491096078) true = box27034_11_gram7_right := by decide +kernel

private def box27034_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram7_left.bind (run row27034Orientation.signs 2 0x61b0b410))).map Grid.toRows)
private def box27034_11_gram8_run0 : Option (Grid 12) := box27034_11_gram8_run0Rows.map Grid.ofRows
private theorem box27034_11_gram8_run0_eq : (box27034_11_gram7_left.bind (run row27034Orientation.signs 2 0x61b0b410)) = box27034_11_gram8_run0 := by decide +kernel

private theorem box27034_11_gram8_run : box27034_11_gram7_left.bind (run row27034Orientation.signs 2 0x61b0b410) = box27034_11_gram8_run0 :=
  box27034_11_gram8_run0_eq

private def box27034_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram8_run0 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box27034_11_gram8_left : Option (Grid 12) := box27034_11_gram8_leftRows.map Grid.ofRows
private theorem box27034_11_gram8_left_eq : splitChild? row27034Orientation.signs box27034_11_gram8_run0 0 0 4 6 (-162539828117555) false = box27034_11_gram8_left := by decide +kernel

private def box27034_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram8_run0 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box27034_11_gram8_right : Option (Grid 12) := box27034_11_gram8_rightRows.map Grid.ofRows
private theorem box27034_11_gram8_right_eq : splitChild? row27034Orientation.signs box27034_11_gram8_run0 0 0 4 6 (-162539828117555) true = box27034_11_gram8_right := by decide +kernel

private def box27034_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram8_left.bind (run row27034Orientation.signs 3 0x84b3b340b496))).map Grid.toRows)
private def box27034_11_gram9_run0 : Option (Grid 12) := box27034_11_gram9_run0Rows.map Grid.ofRows
private theorem box27034_11_gram9_run0_eq : (box27034_11_gram8_left.bind (run row27034Orientation.signs 3 0x84b3b340b496)) = box27034_11_gram9_run0 := by decide +kernel

private theorem box27034_11_gram9_run : box27034_11_gram8_left.bind (run row27034Orientation.signs 3 0x84b3b340b496) = box27034_11_gram9_run0 :=
  box27034_11_gram9_run0_eq

private def box27034_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram9_run0 0 0 0 6 (58456036101743) false).map Grid.toRows)
private def box27034_11_gram9_left : Option (Grid 12) := box27034_11_gram9_leftRows.map Grid.ofRows
private theorem box27034_11_gram9_left_eq : splitChild? row27034Orientation.signs box27034_11_gram9_run0 0 0 0 6 (58456036101743) false = box27034_11_gram9_left := by decide +kernel

private def box27034_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram9_run0 0 0 0 6 (58456036101743) true).map Grid.toRows)
private def box27034_11_gram9_right : Option (Grid 12) := box27034_11_gram9_rightRows.map Grid.ofRows
private theorem box27034_11_gram9_right_eq : splitChild? row27034Orientation.signs box27034_11_gram9_run0 0 0 0 6 (58456036101743) true = box27034_11_gram9_right := by decide +kernel

private def box27034_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram9_left.bind (run row27034Orientation.signs 10 0x843080b4843080b48430904380b4936490626310))).map Grid.toRows)
private def box27034_11_gram10_run0 : Option (Grid 12) := box27034_11_gram10_run0Rows.map Grid.ofRows
private theorem box27034_11_gram10_run0_eq : (box27034_11_gram9_left.bind (run row27034Orientation.signs 10 0x843080b4843080b48430904380b4936490626310)) = box27034_11_gram10_run0 := by decide +kernel

private theorem box27034_11_gram10_run : box27034_11_gram9_left.bind (run row27034Orientation.signs 10 0x843080b4843080b48430904380b4936490626310) = box27034_11_gram10_run0 :=
  box27034_11_gram10_run0_eq

private def box27034_11_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram10_run0 0 0 0 11 (-49093751607857) false).map Grid.toRows)
private def box27034_11_gram10_left : Option (Grid 12) := box27034_11_gram10_leftRows.map Grid.ofRows
private theorem box27034_11_gram10_left_eq : splitChild? row27034Orientation.signs box27034_11_gram10_run0 0 0 0 11 (-49093751607857) false = box27034_11_gram10_left := by decide +kernel

private def box27034_11_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram10_run0 0 0 0 11 (-49093751607857) true).map Grid.toRows)
private def box27034_11_gram10_right : Option (Grid 12) := box27034_11_gram10_rightRows.map Grid.ofRows
private theorem box27034_11_gram10_right_eq : splitChild? row27034Orientation.signs box27034_11_gram10_run0 0 0 0 11 (-49093751607857) true = box27034_11_gram10_right := by decide +kernel

private def box27034_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram10_left.bind (run row27034Orientation.signs 6 0x40b880b4b08484b0b480b410))).map Grid.toRows)
private def box27034_11_gram11_run0 : Option (Grid 12) := box27034_11_gram11_run0Rows.map Grid.ofRows
private theorem box27034_11_gram11_run0_eq : (box27034_11_gram10_left.bind (run row27034Orientation.signs 6 0x40b880b4b08484b0b480b410)) = box27034_11_gram11_run0 := by decide +kernel

private theorem box27034_11_gram11_run : box27034_11_gram10_left.bind (run row27034Orientation.signs 6 0x40b880b4b08484b0b480b410) = box27034_11_gram11_run0 :=
  box27034_11_gram11_run0_eq

def box27034_11_gram11 : Tree 12 := .close 6 0x40b880b4b08484b0b480b410
private theorem box27034_11_gram11_checked : box27034_11_gram11.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram10_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram11_run (by decide +kernel)

private def box27034_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram10_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_11_gram12_run0 : Option (Grid 12) := box27034_11_gram12_run0Rows.map Grid.ofRows
private theorem box27034_11_gram12_run0_eq : (box27034_11_gram10_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_11_gram12_run0 := by decide +kernel

private theorem box27034_11_gram12_run : box27034_11_gram10_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_11_gram12_run0 :=
  box27034_11_gram12_run0_eq

private def box27034_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram12_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram12_left : Option (Grid 12) := box27034_11_gram12_leftRows.map Grid.ofRows
private theorem box27034_11_gram12_left_eq : splitChild? row27034Orientation.signs box27034_11_gram12_run0 0 0 4 6 (-185380471069631) false = box27034_11_gram12_left := by decide +kernel

private def box27034_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram12_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram12_right : Option (Grid 12) := box27034_11_gram12_rightRows.map Grid.ofRows
private theorem box27034_11_gram12_right_eq : splitChild? row27034Orientation.signs box27034_11_gram12_run0 0 0 4 6 (-185380471069631) true = box27034_11_gram12_right := by decide +kernel

private def box27034_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram12_left.bind (run row27034Orientation.signs 5 0xb960b940b49690b4b964))).map Grid.toRows)
private def box27034_11_gram13_run0 : Option (Grid 12) := box27034_11_gram13_run0Rows.map Grid.ofRows
private theorem box27034_11_gram13_run0_eq : (box27034_11_gram12_left.bind (run row27034Orientation.signs 5 0xb960b940b49690b4b964)) = box27034_11_gram13_run0 := by decide +kernel

private theorem box27034_11_gram13_run : box27034_11_gram12_left.bind (run row27034Orientation.signs 5 0xb960b940b49690b4b964) = box27034_11_gram13_run0 :=
  box27034_11_gram13_run0_eq

def box27034_11_gram13 : Tree 12 := .close 5 0xb960b940b49690b4b964
private theorem box27034_11_gram13_checked : box27034_11_gram13.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram13_run (by decide +kernel)

private def box27034_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram12_right.bind (run row27034Orientation.signs 4 0xb960b94090b4b964))).map Grid.toRows)
private def box27034_11_gram14_run0 : Option (Grid 12) := box27034_11_gram14_run0Rows.map Grid.ofRows
private theorem box27034_11_gram14_run0_eq : (box27034_11_gram12_right.bind (run row27034Orientation.signs 4 0xb960b94090b4b964)) = box27034_11_gram14_run0 := by decide +kernel

private theorem box27034_11_gram14_run : box27034_11_gram12_right.bind (run row27034Orientation.signs 4 0xb960b94090b4b964) = box27034_11_gram14_run0 :=
  box27034_11_gram14_run0_eq

def box27034_11_gram14 : Tree 12 := .close 4 0xb960b94090b4b964
private theorem box27034_11_gram14_checked : box27034_11_gram14.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram12_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram14_run (by decide +kernel)

def box27034_11_gram12 : Tree 12 := .split 1 0xb410 4 6 (-185380471069631) box27034_11_gram13 box27034_11_gram14
private theorem box27034_11_gram12_checked : box27034_11_gram12.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram10_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram12_run box27034_11_gram12_left_eq box27034_11_gram12_right_eq box27034_11_gram13_checked box27034_11_gram14_checked

def box27034_11_gram10 : Tree 12 := .split 10 0x843080b4843080b48430904380b4936490626310 0 11 (-49093751607857) box27034_11_gram11 box27034_11_gram12
private theorem box27034_11_gram10_checked : box27034_11_gram10.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram9_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram10_run box27034_11_gram10_left_eq box27034_11_gram10_right_eq box27034_11_gram11_checked box27034_11_gram12_checked

private def box27034_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram9_right.bind (run row27034Orientation.signs 9 0x843080b4843080b4843080b49364631061b0))).map Grid.toRows)
private def box27034_11_gram15_run0 : Option (Grid 12) := box27034_11_gram15_run0Rows.map Grid.ofRows
private theorem box27034_11_gram15_run0_eq : (box27034_11_gram9_right.bind (run row27034Orientation.signs 9 0x843080b4843080b4843080b49364631061b0)) = box27034_11_gram15_run0 := by decide +kernel

private theorem box27034_11_gram15_run : box27034_11_gram9_right.bind (run row27034Orientation.signs 9 0x843080b4843080b4843080b49364631061b0) = box27034_11_gram15_run0 :=
  box27034_11_gram15_run0_eq

private def box27034_11_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram15_run0 0 0 0 11 (-49093751607857) false).map Grid.toRows)
private def box27034_11_gram15_left : Option (Grid 12) := box27034_11_gram15_leftRows.map Grid.ofRows
private theorem box27034_11_gram15_left_eq : splitChild? row27034Orientation.signs box27034_11_gram15_run0 0 0 0 11 (-49093751607857) false = box27034_11_gram15_left := by decide +kernel

private def box27034_11_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram15_run0 0 0 0 11 (-49093751607857) true).map Grid.toRows)
private def box27034_11_gram15_right : Option (Grid 12) := box27034_11_gram15_rightRows.map Grid.ofRows
private theorem box27034_11_gram15_right_eq : splitChild? row27034Orientation.signs box27034_11_gram15_run0 0 0 0 11 (-49093751607857) true = box27034_11_gram15_right := by decide +kernel

private def box27034_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram15_left.bind (run row27034Orientation.signs 6 0x40b880b4b08484b0b480b410))).map Grid.toRows)
private def box27034_11_gram16_run0 : Option (Grid 12) := box27034_11_gram16_run0Rows.map Grid.ofRows
private theorem box27034_11_gram16_run0_eq : (box27034_11_gram15_left.bind (run row27034Orientation.signs 6 0x40b880b4b08484b0b480b410)) = box27034_11_gram16_run0 := by decide +kernel

private theorem box27034_11_gram16_run : box27034_11_gram15_left.bind (run row27034Orientation.signs 6 0x40b880b4b08484b0b480b410) = box27034_11_gram16_run0 :=
  box27034_11_gram16_run0_eq

def box27034_11_gram16 : Tree 12 := .close 6 0x40b880b4b08484b0b480b410
private theorem box27034_11_gram16_checked : box27034_11_gram16.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram15_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram16_run (by decide +kernel)

private def box27034_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram15_right.bind (run row27034Orientation.signs 5 0x42b021b0b260b140b410))).map Grid.toRows)
private def box27034_11_gram17_run0 : Option (Grid 12) := box27034_11_gram17_run0Rows.map Grid.ofRows
private theorem box27034_11_gram17_run0_eq : (box27034_11_gram15_right.bind (run row27034Orientation.signs 5 0x42b021b0b260b140b410)) = box27034_11_gram17_run0 := by decide +kernel

private theorem box27034_11_gram17_run : box27034_11_gram15_right.bind (run row27034Orientation.signs 5 0x42b021b0b260b140b410) = box27034_11_gram17_run0 :=
  box27034_11_gram17_run0_eq

private def box27034_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram17_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram17_left : Option (Grid 12) := box27034_11_gram17_leftRows.map Grid.ofRows
private theorem box27034_11_gram17_left_eq : splitChild? row27034Orientation.signs box27034_11_gram17_run0 0 0 4 6 (-185380471069631) false = box27034_11_gram17_left := by decide +kernel

private def box27034_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram17_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram17_right : Option (Grid 12) := box27034_11_gram17_rightRows.map Grid.ofRows
private theorem box27034_11_gram17_right_eq : splitChild? row27034Orientation.signs box27034_11_gram17_run0 0 0 4 6 (-185380471069631) true = box27034_11_gram17_right := by decide +kernel

private def box27034_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram17_left.bind (run row27034Orientation.signs 8 0xb420429692b4b9644231b46021606140))).map Grid.toRows)
private def box27034_11_gram18_run0 : Option (Grid 12) := box27034_11_gram18_run0Rows.map Grid.ofRows
private theorem box27034_11_gram18_run0_eq : (box27034_11_gram17_left.bind (run row27034Orientation.signs 8 0xb420429692b4b9644231b46021606140)) = box27034_11_gram18_run0 := by decide +kernel

private theorem box27034_11_gram18_run : box27034_11_gram17_left.bind (run row27034Orientation.signs 8 0xb420429692b4b9644231b46021606140) = box27034_11_gram18_run0 :=
  box27034_11_gram18_run0_eq

def box27034_11_gram18 : Tree 12 := .close 8 0xb420429692b4b9644231b46021606140
private theorem box27034_11_gram18_checked : box27034_11_gram18.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram17_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram18_run (by decide +kernel)

private def box27034_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram17_right.bind (run row27034Orientation.signs 8 0x9062924090b4b9649083986386b16140))).map Grid.toRows)
private def box27034_11_gram19_run0 : Option (Grid 12) := box27034_11_gram19_run0Rows.map Grid.ofRows
private theorem box27034_11_gram19_run0_eq : (box27034_11_gram17_right.bind (run row27034Orientation.signs 8 0x9062924090b4b9649083986386b16140)) = box27034_11_gram19_run0 := by decide +kernel

private theorem box27034_11_gram19_run : box27034_11_gram17_right.bind (run row27034Orientation.signs 8 0x9062924090b4b9649083986386b16140) = box27034_11_gram19_run0 :=
  box27034_11_gram19_run0_eq

def box27034_11_gram19 : Tree 12 := .close 8 0x9062924090b4b9649083986386b16140
private theorem box27034_11_gram19_checked : box27034_11_gram19.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram17_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram19_run (by decide +kernel)

def box27034_11_gram17 : Tree 12 := .split 5 0x42b021b0b260b140b410 4 6 (-185380471069631) box27034_11_gram18 box27034_11_gram19
private theorem box27034_11_gram17_checked : box27034_11_gram17.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram15_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram17_run box27034_11_gram17_left_eq box27034_11_gram17_right_eq box27034_11_gram18_checked box27034_11_gram19_checked

def box27034_11_gram15 : Tree 12 := .split 9 0x843080b4843080b4843080b49364631061b0 0 11 (-49093751607857) box27034_11_gram16 box27034_11_gram17
private theorem box27034_11_gram15_checked : box27034_11_gram15.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram15_run box27034_11_gram15_left_eq box27034_11_gram15_right_eq box27034_11_gram16_checked box27034_11_gram17_checked

def box27034_11_gram9 : Tree 12 := .split 3 0x84b3b340b496 0 6 (58456036101743) box27034_11_gram10 box27034_11_gram15
private theorem box27034_11_gram9_checked : box27034_11_gram9.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram9_run box27034_11_gram9_left_eq box27034_11_gram9_right_eq box27034_11_gram10_checked box27034_11_gram15_checked

private theorem box27034_11_gram20_run : box27034_11_gram8_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram8_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram8_right

private def box27034_11_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram8_right 0 0 0 6 (58456036101743) false).map Grid.toRows)
private def box27034_11_gram20_left : Option (Grid 12) := box27034_11_gram20_leftRows.map Grid.ofRows
private theorem box27034_11_gram20_left_eq : splitChild? row27034Orientation.signs box27034_11_gram8_right 0 0 0 6 (58456036101743) false = box27034_11_gram20_left := by decide +kernel

private def box27034_11_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram8_right 0 0 0 6 (58456036101743) true).map Grid.toRows)
private def box27034_11_gram20_right : Option (Grid 12) := box27034_11_gram20_rightRows.map Grid.ofRows
private theorem box27034_11_gram20_right_eq : splitChild? row27034Orientation.signs box27034_11_gram8_right 0 0 0 6 (58456036101743) true = box27034_11_gram20_right := by decide +kernel

private def box27034_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram20_left.bind (run row27034Orientation.signs 14 0x213032102130321042312130321093648061b4602160634061406310))).map Grid.toRows)
private def box27034_11_gram21_run0 : Option (Grid 12) := box27034_11_gram21_run0Rows.map Grid.ofRows
private theorem box27034_11_gram21_run0_eq : (box27034_11_gram20_left.bind (run row27034Orientation.signs 14 0x213032102130321042312130321093648061b4602160634061406310)) = box27034_11_gram21_run0 := by decide +kernel

private theorem box27034_11_gram21_run : box27034_11_gram20_left.bind (run row27034Orientation.signs 14 0x213032102130321042312130321093648061b4602160634061406310) = box27034_11_gram21_run0 :=
  box27034_11_gram21_run0_eq

private def box27034_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram21_run0 0 0 0 11 (-49093751607857) false).map Grid.toRows)
private def box27034_11_gram21_left : Option (Grid 12) := box27034_11_gram21_leftRows.map Grid.ofRows
private theorem box27034_11_gram21_left_eq : splitChild? row27034Orientation.signs box27034_11_gram21_run0 0 0 0 11 (-49093751607857) false = box27034_11_gram21_left := by decide +kernel

private def box27034_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram21_run0 0 0 0 11 (-49093751607857) true).map Grid.toRows)
private def box27034_11_gram21_right : Option (Grid 12) := box27034_11_gram21_rightRows.map Grid.ofRows
private theorem box27034_11_gram21_right_eq : splitChild? row27034Orientation.signs box27034_11_gram21_run0 0 0 0 11 (-49093751607857) true = box27034_11_gram21_right := by decide +kernel

private def box27034_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram21_left.bind (run row27034Orientation.signs 8 0xb083804384b080b484b3b48384b0b340))).map Grid.toRows)
private def box27034_11_gram22_run0 : Option (Grid 12) := box27034_11_gram22_run0Rows.map Grid.ofRows
private theorem box27034_11_gram22_run0_eq : (box27034_11_gram21_left.bind (run row27034Orientation.signs 8 0xb083804384b080b484b3b48384b0b340)) = box27034_11_gram22_run0 := by decide +kernel

private theorem box27034_11_gram22_run : box27034_11_gram21_left.bind (run row27034Orientation.signs 8 0xb083804384b080b484b3b48384b0b340) = box27034_11_gram22_run0 :=
  box27034_11_gram22_run0_eq

def box27034_11_gram22 : Tree 12 := .close 8 0xb083804384b080b484b3b48384b0b340
private theorem box27034_11_gram22_checked : box27034_11_gram22.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram21_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram22_run (by decide +kernel)

private def box27034_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram21_right.bind (run row27034Orientation.signs 32 0x4210429692b42143b9619231423121b0b960b240324042969184984390419231843098b680b4918498438640843098b680b48640843080b4843080b4843080b4843080b49143843093b480b484b3b340b140b964b460))).map Grid.toRows)
private def box27034_11_gram23_run0 : Option (Grid 12) := box27034_11_gram23_run0Rows.map Grid.ofRows
private theorem box27034_11_gram23_run0_eq : (box27034_11_gram21_right.bind (run row27034Orientation.signs 32 0x4210429692b42143b9619231423121b0b960b240324042969184984390419231843098b680b4918498438640843098b680b48640843080b4843080b4843080b4843080b49143843093b480b484b3b340b140b964b460)) = box27034_11_gram23_run0 := by decide +kernel

private def box27034_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram23_run0.bind (run row27034Orientation.signs 11 0x4210429692b42143b9619231423121b0b960b2403240))).map Grid.toRows)
private def box27034_11_gram23_run32 : Option (Grid 12) := box27034_11_gram23_run32Rows.map Grid.ofRows
private theorem box27034_11_gram23_run32_eq : (box27034_11_gram23_run0.bind (run row27034Orientation.signs 11 0x4210429692b42143b9619231423121b0b960b2403240)) = box27034_11_gram23_run32 := by decide +kernel

private theorem box27034_11_gram23_run : box27034_11_gram21_right.bind (run row27034Orientation.signs 43 0x4210429692b42143b9619231423121b0b960b240324042969184984390419231843098b680b4918498438640843098b680b48640843080b4843080b4843080b4843080b49143843093b480b484b3b340b140b964b460) = box27034_11_gram23_run32 :=
  run_from_eq row27034Orientation.signs 32 11 0x4210429692b42143b9619231423121b0b960b240324042969184984390419231843098b680b4918498438640843098b680b48640843080b4843080b4843080b4843080b49143843093b480b484b3b340b140b964b460 box27034_11_gram23_run0_eq (box27034_11_gram23_run32_eq)

def box27034_11_gram23 : Tree 12 := .close 43 0x4210429692b42143b9619231423121b0b960b240324042969184984390419231843098b680b4918498438640843098b680b48640843080b4843080b4843080b4843080b49143843093b480b484b3b340b140b964b460
private theorem box27034_11_gram23_checked : box27034_11_gram23.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram23_run (by decide +kernel)

def box27034_11_gram21 : Tree 12 := .split 14 0x213032102130321042312130321093648061b4602160634061406310 0 11 (-49093751607857) box27034_11_gram22 box27034_11_gram23
private theorem box27034_11_gram21_checked : box27034_11_gram21.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram20_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram21_run box27034_11_gram21_left_eq box27034_11_gram21_right_eq box27034_11_gram22_checked box27034_11_gram23_checked

private def box27034_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram20_right.bind (run row27034Orientation.signs 4 0x9043936463406310))).map Grid.toRows)
private def box27034_11_gram24_run0 : Option (Grid 12) := box27034_11_gram24_run0Rows.map Grid.ofRows
private theorem box27034_11_gram24_run0_eq : (box27034_11_gram20_right.bind (run row27034Orientation.signs 4 0x9043936463406310)) = box27034_11_gram24_run0 := by decide +kernel

private theorem box27034_11_gram24_run : box27034_11_gram20_right.bind (run row27034Orientation.signs 4 0x9043936463406310) = box27034_11_gram24_run0 :=
  box27034_11_gram24_run0_eq

private def box27034_11_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram24_run0 0 0 0 11 (-49093751607857) false).map Grid.toRows)
private def box27034_11_gram24_left : Option (Grid 12) := box27034_11_gram24_leftRows.map Grid.ofRows
private theorem box27034_11_gram24_left_eq : splitChild? row27034Orientation.signs box27034_11_gram24_run0 0 0 0 11 (-49093751607857) false = box27034_11_gram24_left := by decide +kernel

private def box27034_11_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram24_run0 0 0 0 11 (-49093751607857) true).map Grid.toRows)
private def box27034_11_gram24_right : Option (Grid 12) := box27034_11_gram24_rightRows.map Grid.ofRows
private theorem box27034_11_gram24_right_eq : splitChild? row27034Orientation.signs box27034_11_gram24_run0 0 0 0 11 (-49093751607857) true = box27034_11_gram24_right := by decide +kernel

private def box27034_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram24_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_11_gram25_run0 : Option (Grid 12) := box27034_11_gram25_run0Rows.map Grid.ofRows
private theorem box27034_11_gram25_run0_eq : (box27034_11_gram24_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_11_gram25_run0 := by decide +kernel

private theorem box27034_11_gram25_run : box27034_11_gram24_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_11_gram25_run0 :=
  box27034_11_gram25_run0_eq

private def box27034_11_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram25_run0 0 0 4 6 (-139699185165479) false).map Grid.toRows)
private def box27034_11_gram25_left : Option (Grid 12) := box27034_11_gram25_leftRows.map Grid.ofRows
private theorem box27034_11_gram25_left_eq : splitChild? row27034Orientation.signs box27034_11_gram25_run0 0 0 4 6 (-139699185165479) false = box27034_11_gram25_left := by decide +kernel

private def box27034_11_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram25_run0 0 0 4 6 (-139699185165479) true).map Grid.toRows)
private def box27034_11_gram25_right : Option (Grid 12) := box27034_11_gram25_rightRows.map Grid.ofRows
private theorem box27034_11_gram25_right_eq : splitChild? row27034Orientation.signs box27034_11_gram25_run0 0 0 4 6 (-139699185165479) true = box27034_11_gram25_right := by decide +kernel

private def box27034_11_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram25_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_11_gram26_run0 : Option (Grid 12) := box27034_11_gram26_run0Rows.map Grid.ofRows
private theorem box27034_11_gram26_run0_eq : (box27034_11_gram25_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_11_gram26_run0 := by decide +kernel

private theorem box27034_11_gram26_run : box27034_11_gram25_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_11_gram26_run0 :=
  box27034_11_gram26_run0_eq

def box27034_11_gram26 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_11_gram26_checked : box27034_11_gram26.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram25_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram26_run (by decide +kernel)

private def box27034_11_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram25_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_11_gram27_run0 : Option (Grid 12) := box27034_11_gram27_run0Rows.map Grid.ofRows
private theorem box27034_11_gram27_run0_eq : (box27034_11_gram25_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_11_gram27_run0 := by decide +kernel

private theorem box27034_11_gram27_run : box27034_11_gram25_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_11_gram27_run0 :=
  box27034_11_gram27_run0_eq

def box27034_11_gram27 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_11_gram27_checked : box27034_11_gram27.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram25_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram27_run (by decide +kernel)

def box27034_11_gram25 : Tree 12 := .split 1 0xb260 4 6 (-139699185165479) box27034_11_gram26 box27034_11_gram27
private theorem box27034_11_gram25_checked : box27034_11_gram25.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram24_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram25_run box27034_11_gram25_left_eq box27034_11_gram25_right_eq box27034_11_gram26_checked box27034_11_gram27_checked

private def box27034_11_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram24_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_11_gram28_run0 : Option (Grid 12) := box27034_11_gram28_run0Rows.map Grid.ofRows
private theorem box27034_11_gram28_run0_eq : (box27034_11_gram24_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_11_gram28_run0 := by decide +kernel

private theorem box27034_11_gram28_run : box27034_11_gram24_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_11_gram28_run0 :=
  box27034_11_gram28_run0_eq

private def box27034_11_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram28_run0 0 0 4 6 (-139699185165479) false).map Grid.toRows)
private def box27034_11_gram28_left : Option (Grid 12) := box27034_11_gram28_leftRows.map Grid.ofRows
private theorem box27034_11_gram28_left_eq : splitChild? row27034Orientation.signs box27034_11_gram28_run0 0 0 4 6 (-139699185165479) false = box27034_11_gram28_left := by decide +kernel

private def box27034_11_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram28_run0 0 0 4 6 (-139699185165479) true).map Grid.toRows)
private def box27034_11_gram28_right : Option (Grid 12) := box27034_11_gram28_rightRows.map Grid.ofRows
private theorem box27034_11_gram28_right_eq : splitChild? row27034Orientation.signs box27034_11_gram28_run0 0 0 4 6 (-139699185165479) true = box27034_11_gram28_right := by decide +kernel

private def box27034_11_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram28_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_11_gram29_run0 : Option (Grid 12) := box27034_11_gram29_run0Rows.map Grid.ofRows
private theorem box27034_11_gram29_run0_eq : (box27034_11_gram28_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_11_gram29_run0 := by decide +kernel

private theorem box27034_11_gram29_run : box27034_11_gram28_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_11_gram29_run0 :=
  box27034_11_gram29_run0_eq

def box27034_11_gram29 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_11_gram29_checked : box27034_11_gram29.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram28_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram29_run (by decide +kernel)

private def box27034_11_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram28_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_11_gram30_run0 : Option (Grid 12) := box27034_11_gram30_run0Rows.map Grid.ofRows
private theorem box27034_11_gram30_run0_eq : (box27034_11_gram28_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_11_gram30_run0 := by decide +kernel

private theorem box27034_11_gram30_run : box27034_11_gram28_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_11_gram30_run0 :=
  box27034_11_gram30_run0_eq

def box27034_11_gram30 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_11_gram30_checked : box27034_11_gram30.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram28_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram30_run (by decide +kernel)

def box27034_11_gram28 : Tree 12 := .split 1 0xb260 4 6 (-139699185165479) box27034_11_gram29 box27034_11_gram30
private theorem box27034_11_gram28_checked : box27034_11_gram28.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram24_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram28_run box27034_11_gram28_left_eq box27034_11_gram28_right_eq box27034_11_gram29_checked box27034_11_gram30_checked

def box27034_11_gram24 : Tree 12 := .split 4 0x9043936463406310 0 11 (-49093751607857) box27034_11_gram25 box27034_11_gram28
private theorem box27034_11_gram24_checked : box27034_11_gram24.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram20_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram24_run box27034_11_gram24_left_eq box27034_11_gram24_right_eq box27034_11_gram25_checked box27034_11_gram28_checked

def box27034_11_gram20 : Tree 12 := .split 0 0x0 0 6 (58456036101743) box27034_11_gram21 box27034_11_gram24
private theorem box27034_11_gram20_checked : box27034_11_gram20.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram20_run box27034_11_gram20_left_eq box27034_11_gram20_right_eq box27034_11_gram21_checked box27034_11_gram24_checked

def box27034_11_gram8 : Tree 12 := .split 2 0x61b0b410 4 6 (-162539828117555) box27034_11_gram9 box27034_11_gram20
private theorem box27034_11_gram8_checked : box27034_11_gram8.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram8_run box27034_11_gram8_left_eq box27034_11_gram8_right_eq box27034_11_gram9_checked box27034_11_gram20_checked

private def box27034_11_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram7_right.bind (run row27034Orientation.signs 2 0x61b0b410))).map Grid.toRows)
private def box27034_11_gram31_run0 : Option (Grid 12) := box27034_11_gram31_run0Rows.map Grid.ofRows
private theorem box27034_11_gram31_run0_eq : (box27034_11_gram7_right.bind (run row27034Orientation.signs 2 0x61b0b410)) = box27034_11_gram31_run0 := by decide +kernel

private theorem box27034_11_gram31_run : box27034_11_gram7_right.bind (run row27034Orientation.signs 2 0x61b0b410) = box27034_11_gram31_run0 :=
  box27034_11_gram31_run0_eq

private def box27034_11_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram31_run0 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box27034_11_gram31_left : Option (Grid 12) := box27034_11_gram31_leftRows.map Grid.ofRows
private theorem box27034_11_gram31_left_eq : splitChild? row27034Orientation.signs box27034_11_gram31_run0 0 0 4 6 (-162539828117555) false = box27034_11_gram31_left := by decide +kernel

private def box27034_11_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram31_run0 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box27034_11_gram31_right : Option (Grid 12) := box27034_11_gram31_rightRows.map Grid.ofRows
private theorem box27034_11_gram31_right_eq : splitChild? row27034Orientation.signs box27034_11_gram31_run0 0 0 4 6 (-162539828117555) true = box27034_11_gram31_right := by decide +kernel

private def box27034_11_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram31_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_11_gram32_run0 : Option (Grid 12) := box27034_11_gram32_run0Rows.map Grid.ofRows
private theorem box27034_11_gram32_run0_eq : (box27034_11_gram31_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_11_gram32_run0 := by decide +kernel

private theorem box27034_11_gram32_run : box27034_11_gram31_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_11_gram32_run0 :=
  box27034_11_gram32_run0_eq

private def box27034_11_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram32_run0 0 0 0 6 (58456036101743) false).map Grid.toRows)
private def box27034_11_gram32_left : Option (Grid 12) := box27034_11_gram32_leftRows.map Grid.ofRows
private theorem box27034_11_gram32_left_eq : splitChild? row27034Orientation.signs box27034_11_gram32_run0 0 0 0 6 (58456036101743) false = box27034_11_gram32_left := by decide +kernel

private def box27034_11_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram32_run0 0 0 0 6 (58456036101743) true).map Grid.toRows)
private def box27034_11_gram32_right : Option (Grid 12) := box27034_11_gram32_rightRows.map Grid.ofRows
private theorem box27034_11_gram32_right_eq : splitChild? row27034Orientation.signs box27034_11_gram32_run0 0 0 0 6 (58456036101743) true = box27034_11_gram32_right := by decide +kernel

private def box27034_11_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram32_left.bind (run row27034Orientation.signs 6 0x90439364631090b6b4606140))).map Grid.toRows)
private def box27034_11_gram33_run0 : Option (Grid 12) := box27034_11_gram33_run0Rows.map Grid.ofRows
private theorem box27034_11_gram33_run0_eq : (box27034_11_gram32_left.bind (run row27034Orientation.signs 6 0x90439364631090b6b4606140)) = box27034_11_gram33_run0 := by decide +kernel

private theorem box27034_11_gram33_run : box27034_11_gram32_left.bind (run row27034Orientation.signs 6 0x90439364631090b6b4606140) = box27034_11_gram33_run0 :=
  box27034_11_gram33_run0_eq

private def box27034_11_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram33_run0 0 0 0 11 (-2309230584300) false).map Grid.toRows)
private def box27034_11_gram33_left : Option (Grid 12) := box27034_11_gram33_leftRows.map Grid.ofRows
private theorem box27034_11_gram33_left_eq : splitChild? row27034Orientation.signs box27034_11_gram33_run0 0 0 0 11 (-2309230584300) false = box27034_11_gram33_left := by decide +kernel

private def box27034_11_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram33_run0 0 0 0 11 (-2309230584300) true).map Grid.toRows)
private def box27034_11_gram33_right : Option (Grid 12) := box27034_11_gram33_rightRows.map Grid.ofRows
private theorem box27034_11_gram33_right_eq : splitChild? row27034Orientation.signs box27034_11_gram33_run0 0 0 0 11 (-2309230584300) true = box27034_11_gram33_right := by decide +kernel

private def box27034_11_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram33_left.bind (run row27034Orientation.signs 2 0xb496b940))).map Grid.toRows)
private def box27034_11_gram34_run0 : Option (Grid 12) := box27034_11_gram34_run0Rows.map Grid.ofRows
private theorem box27034_11_gram34_run0_eq : (box27034_11_gram33_left.bind (run row27034Orientation.signs 2 0xb496b940)) = box27034_11_gram34_run0 := by decide +kernel

private theorem box27034_11_gram34_run : box27034_11_gram33_left.bind (run row27034Orientation.signs 2 0xb496b940) = box27034_11_gram34_run0 :=
  box27034_11_gram34_run0_eq

def box27034_11_gram34 : Tree 12 := .close 2 0xb496b940
private theorem box27034_11_gram34_checked : box27034_11_gram34.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram33_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram34_run (by decide +kernel)

private def box27034_11_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram33_right.bind (run row27034Orientation.signs 5 0xb09690b4b964b460b940))).map Grid.toRows)
private def box27034_11_gram35_run0 : Option (Grid 12) := box27034_11_gram35_run0Rows.map Grid.ofRows
private theorem box27034_11_gram35_run0_eq : (box27034_11_gram33_right.bind (run row27034Orientation.signs 5 0xb09690b4b964b460b940)) = box27034_11_gram35_run0 := by decide +kernel

private theorem box27034_11_gram35_run : box27034_11_gram33_right.bind (run row27034Orientation.signs 5 0xb09690b4b964b460b940) = box27034_11_gram35_run0 :=
  box27034_11_gram35_run0_eq

def box27034_11_gram35 : Tree 12 := .close 5 0xb09690b4b964b460b940
private theorem box27034_11_gram35_checked : box27034_11_gram35.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram33_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram35_run (by decide +kernel)

def box27034_11_gram33 : Tree 12 := .split 6 0x90439364631090b6b4606140 0 11 (-2309230584300) box27034_11_gram34 box27034_11_gram35
private theorem box27034_11_gram33_checked : box27034_11_gram33.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram32_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram33_run box27034_11_gram33_left_eq box27034_11_gram33_right_eq box27034_11_gram34_checked box27034_11_gram35_checked

private def box27034_11_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram32_right.bind (run row27034Orientation.signs 5 0x904393646310614061b0))).map Grid.toRows)
private def box27034_11_gram36_run0 : Option (Grid 12) := box27034_11_gram36_run0Rows.map Grid.ofRows
private theorem box27034_11_gram36_run0_eq : (box27034_11_gram32_right.bind (run row27034Orientation.signs 5 0x904393646310614061b0)) = box27034_11_gram36_run0 := by decide +kernel

private theorem box27034_11_gram36_run : box27034_11_gram32_right.bind (run row27034Orientation.signs 5 0x904393646310614061b0) = box27034_11_gram36_run0 :=
  box27034_11_gram36_run0_eq

private def box27034_11_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram36_run0 0 0 0 11 (-2309230584300) false).map Grid.toRows)
private def box27034_11_gram36_left : Option (Grid 12) := box27034_11_gram36_leftRows.map Grid.ofRows
private theorem box27034_11_gram36_left_eq : splitChild? row27034Orientation.signs box27034_11_gram36_run0 0 0 0 11 (-2309230584300) false = box27034_11_gram36_left := by decide +kernel

private def box27034_11_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram36_run0 0 0 0 11 (-2309230584300) true).map Grid.toRows)
private def box27034_11_gram36_right : Option (Grid 12) := box27034_11_gram36_rightRows.map Grid.ofRows
private theorem box27034_11_gram36_right_eq : splitChild? row27034Orientation.signs box27034_11_gram36_run0 0 0 0 11 (-2309230584300) true = box27034_11_gram36_right := by decide +kernel

private def box27034_11_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram36_left.bind (run row27034Orientation.signs 2 0xb260b410))).map Grid.toRows)
private def box27034_11_gram37_run0 : Option (Grid 12) := box27034_11_gram37_run0Rows.map Grid.ofRows
private theorem box27034_11_gram37_run0_eq : (box27034_11_gram36_left.bind (run row27034Orientation.signs 2 0xb260b410)) = box27034_11_gram37_run0 := by decide +kernel

private theorem box27034_11_gram37_run : box27034_11_gram36_left.bind (run row27034Orientation.signs 2 0xb260b410) = box27034_11_gram37_run0 :=
  box27034_11_gram37_run0_eq

private def box27034_11_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram37_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram37_left : Option (Grid 12) := box27034_11_gram37_leftRows.map Grid.ofRows
private theorem box27034_11_gram37_left_eq : splitChild? row27034Orientation.signs box27034_11_gram37_run0 0 0 4 6 (-185380471069631) false = box27034_11_gram37_left := by decide +kernel

private def box27034_11_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram37_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram37_right : Option (Grid 12) := box27034_11_gram37_rightRows.map Grid.ofRows
private theorem box27034_11_gram37_right_eq : splitChild? row27034Orientation.signs box27034_11_gram37_run0 0 0 4 6 (-185380471069631) true = box27034_11_gram37_right := by decide +kernel

private def box27034_11_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram37_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460))).map Grid.toRows)
private def box27034_11_gram38_run0 : Option (Grid 12) := box27034_11_gram38_run0Rows.map Grid.ofRows
private theorem box27034_11_gram38_run0_eq : (box27034_11_gram37_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460)) = box27034_11_gram38_run0 := by decide +kernel

private theorem box27034_11_gram38_run : box27034_11_gram37_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460) = box27034_11_gram38_run0 :=
  box27034_11_gram38_run0_eq

def box27034_11_gram38 : Tree 12 := .close 7 0x9064906292b0b96090b4b964b460
private theorem box27034_11_gram38_checked : box27034_11_gram38.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram37_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram38_run (by decide +kernel)

private def box27034_11_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram37_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460))).map Grid.toRows)
private def box27034_11_gram39_run0 : Option (Grid 12) := box27034_11_gram39_run0Rows.map Grid.ofRows
private theorem box27034_11_gram39_run0_eq : (box27034_11_gram37_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460)) = box27034_11_gram39_run0 := by decide +kernel

private theorem box27034_11_gram39_run : box27034_11_gram37_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460) = box27034_11_gram39_run0 :=
  box27034_11_gram39_run0_eq

def box27034_11_gram39 : Tree 12 := .close 6 0xb960b92092b690b4b964b460
private theorem box27034_11_gram39_checked : box27034_11_gram39.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram37_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram39_run (by decide +kernel)

def box27034_11_gram37 : Tree 12 := .split 2 0xb260b410 4 6 (-185380471069631) box27034_11_gram38 box27034_11_gram39
private theorem box27034_11_gram37_checked : box27034_11_gram37.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram36_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram37_run box27034_11_gram37_left_eq box27034_11_gram37_right_eq box27034_11_gram38_checked box27034_11_gram39_checked

private def box27034_11_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram36_right.bind (run row27034Orientation.signs 2 0xb460b260))).map Grid.toRows)
private def box27034_11_gram40_run0 : Option (Grid 12) := box27034_11_gram40_run0Rows.map Grid.ofRows
private theorem box27034_11_gram40_run0_eq : (box27034_11_gram36_right.bind (run row27034Orientation.signs 2 0xb460b260)) = box27034_11_gram40_run0 := by decide +kernel

private theorem box27034_11_gram40_run : box27034_11_gram36_right.bind (run row27034Orientation.signs 2 0xb460b260) = box27034_11_gram40_run0 :=
  box27034_11_gram40_run0_eq

private def box27034_11_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram40_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram40_left : Option (Grid 12) := box27034_11_gram40_leftRows.map Grid.ofRows
private theorem box27034_11_gram40_left_eq : splitChild? row27034Orientation.signs box27034_11_gram40_run0 0 0 4 6 (-185380471069631) false = box27034_11_gram40_left := by decide +kernel

private def box27034_11_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram40_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram40_right : Option (Grid 12) := box27034_11_gram40_rightRows.map Grid.ofRows
private theorem box27034_11_gram40_right_eq : splitChild? row27034Orientation.signs box27034_11_gram40_run0 0 0 4 6 (-185380471069631) true = box27034_11_gram40_right := by decide +kernel

private def box27034_11_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram40_left.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b496))).map Grid.toRows)
private def box27034_11_gram41_run0 : Option (Grid 12) := box27034_11_gram41_run0Rows.map Grid.ofRows
private theorem box27034_11_gram41_run0_eq : (box27034_11_gram40_left.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b496)) = box27034_11_gram41_run0 := by decide +kernel

private theorem box27034_11_gram41_run : box27034_11_gram40_left.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b496) = box27034_11_gram41_run0 :=
  box27034_11_gram41_run0_eq

def box27034_11_gram41 : Tree 12 := .close 6 0xb960b92092b690b4b964b496
private theorem box27034_11_gram41_checked : box27034_11_gram41.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram40_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram41_run (by decide +kernel)

private def box27034_11_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram40_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460))).map Grid.toRows)
private def box27034_11_gram42_run0 : Option (Grid 12) := box27034_11_gram42_run0Rows.map Grid.ofRows
private theorem box27034_11_gram42_run0_eq : (box27034_11_gram40_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460)) = box27034_11_gram42_run0 := by decide +kernel

private theorem box27034_11_gram42_run : box27034_11_gram40_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460) = box27034_11_gram42_run0 :=
  box27034_11_gram42_run0_eq

def box27034_11_gram42 : Tree 12 := .close 5 0x429692b4b96442b0b460
private theorem box27034_11_gram42_checked : box27034_11_gram42.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram40_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram42_run (by decide +kernel)

def box27034_11_gram40 : Tree 12 := .split 2 0xb460b260 4 6 (-185380471069631) box27034_11_gram41 box27034_11_gram42
private theorem box27034_11_gram40_checked : box27034_11_gram40.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram36_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram40_run box27034_11_gram40_left_eq box27034_11_gram40_right_eq box27034_11_gram41_checked box27034_11_gram42_checked

def box27034_11_gram36 : Tree 12 := .split 5 0x904393646310614061b0 0 11 (-2309230584300) box27034_11_gram37 box27034_11_gram40
private theorem box27034_11_gram36_checked : box27034_11_gram36.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram32_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram36_run box27034_11_gram36_left_eq box27034_11_gram36_right_eq box27034_11_gram37_checked box27034_11_gram40_checked

def box27034_11_gram32 : Tree 12 := .split 1 0xb496 0 6 (58456036101743) box27034_11_gram33 box27034_11_gram36
private theorem box27034_11_gram32_checked : box27034_11_gram32.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram31_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram32_run box27034_11_gram32_left_eq box27034_11_gram32_right_eq box27034_11_gram33_checked box27034_11_gram36_checked

private theorem box27034_11_gram43_run : box27034_11_gram31_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram31_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram31_right

private def box27034_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram31_right 0 0 0 6 (58456036101743) false).map Grid.toRows)
private def box27034_11_gram43_left : Option (Grid 12) := box27034_11_gram43_leftRows.map Grid.ofRows
private theorem box27034_11_gram43_left_eq : splitChild? row27034Orientation.signs box27034_11_gram31_right 0 0 0 6 (58456036101743) false = box27034_11_gram43_left := by decide +kernel

private def box27034_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram31_right 0 0 0 6 (58456036101743) true).map Grid.toRows)
private def box27034_11_gram43_right : Option (Grid 12) := box27034_11_gram43_rightRows.map Grid.ofRows
private theorem box27034_11_gram43_right_eq : splitChild? row27034Orientation.signs box27034_11_gram31_right 0 0 0 6 (58456036101743) true = box27034_11_gram43_right := by decide +kernel

private def box27034_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram43_left.bind (run row27034Orientation.signs 18 0x60b46094649090b6b49690b4b964b460b94064b99043b46064b990b69364b46063406310))).map Grid.toRows)
private def box27034_11_gram44_run0 : Option (Grid 12) := box27034_11_gram44_run0Rows.map Grid.ofRows
private theorem box27034_11_gram44_run0_eq : (box27034_11_gram43_left.bind (run row27034Orientation.signs 18 0x60b46094649090b6b49690b4b964b460b94064b99043b46064b990b69364b46063406310)) = box27034_11_gram44_run0 := by decide +kernel

private theorem box27034_11_gram44_run : box27034_11_gram43_left.bind (run row27034Orientation.signs 18 0x60b46094649090b6b49690b4b964b460b94064b99043b46064b990b69364b46063406310) = box27034_11_gram44_run0 :=
  box27034_11_gram44_run0_eq

def box27034_11_gram44 : Tree 12 := .close 18 0x60b46094649090b6b49690b4b964b460b94064b99043b46064b990b69364b46063406310
private theorem box27034_11_gram44_checked : box27034_11_gram44.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram43_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram44_run (by decide +kernel)

private def box27034_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram43_right.bind (run row27034Orientation.signs 5 0x904393646340631061b0))).map Grid.toRows)
private def box27034_11_gram45_run0 : Option (Grid 12) := box27034_11_gram45_run0Rows.map Grid.ofRows
private theorem box27034_11_gram45_run0_eq : (box27034_11_gram43_right.bind (run row27034Orientation.signs 5 0x904393646340631061b0)) = box27034_11_gram45_run0 := by decide +kernel

private theorem box27034_11_gram45_run : box27034_11_gram43_right.bind (run row27034Orientation.signs 5 0x904393646340631061b0) = box27034_11_gram45_run0 :=
  box27034_11_gram45_run0_eq

private def box27034_11_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram45_run0 0 0 0 11 (-2309230584300) false).map Grid.toRows)
private def box27034_11_gram45_left : Option (Grid 12) := box27034_11_gram45_leftRows.map Grid.ofRows
private theorem box27034_11_gram45_left_eq : splitChild? row27034Orientation.signs box27034_11_gram45_run0 0 0 0 11 (-2309230584300) false = box27034_11_gram45_left := by decide +kernel

private def box27034_11_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram45_run0 0 0 0 11 (-2309230584300) true).map Grid.toRows)
private def box27034_11_gram45_right : Option (Grid 12) := box27034_11_gram45_rightRows.map Grid.ofRows
private theorem box27034_11_gram45_right_eq : splitChild? row27034Orientation.signs box27034_11_gram45_run0 0 0 0 11 (-2309230584300) true = box27034_11_gram45_right := by decide +kernel

private def box27034_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram45_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_11_gram46_run0 : Option (Grid 12) := box27034_11_gram46_run0Rows.map Grid.ofRows
private theorem box27034_11_gram46_run0_eq : (box27034_11_gram45_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_11_gram46_run0 := by decide +kernel

private theorem box27034_11_gram46_run : box27034_11_gram45_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_11_gram46_run0 :=
  box27034_11_gram46_run0_eq

private def box27034_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram46_run0 0 0 4 6 (-139699185165479) false).map Grid.toRows)
private def box27034_11_gram46_left : Option (Grid 12) := box27034_11_gram46_leftRows.map Grid.ofRows
private theorem box27034_11_gram46_left_eq : splitChild? row27034Orientation.signs box27034_11_gram46_run0 0 0 4 6 (-139699185165479) false = box27034_11_gram46_left := by decide +kernel

private def box27034_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram46_run0 0 0 4 6 (-139699185165479) true).map Grid.toRows)
private def box27034_11_gram46_right : Option (Grid 12) := box27034_11_gram46_rightRows.map Grid.ofRows
private theorem box27034_11_gram46_right_eq : splitChild? row27034Orientation.signs box27034_11_gram46_run0 0 0 4 6 (-139699185165479) true = box27034_11_gram46_right := by decide +kernel

private def box27034_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram46_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460))).map Grid.toRows)
private def box27034_11_gram47_run0 : Option (Grid 12) := box27034_11_gram47_run0Rows.map Grid.ofRows
private theorem box27034_11_gram47_run0_eq : (box27034_11_gram46_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460)) = box27034_11_gram47_run0 := by decide +kernel

private theorem box27034_11_gram47_run : box27034_11_gram46_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460) = box27034_11_gram47_run0 :=
  box27034_11_gram47_run0_eq

def box27034_11_gram47 : Tree 12 := .close 7 0x9064906292b0b96090b4b964b460
private theorem box27034_11_gram47_checked : box27034_11_gram47.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram46_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram47_run (by decide +kernel)

private def box27034_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram46_right.bind (run row27034Orientation.signs 6 0x906292b0b96090b4b964b460))).map Grid.toRows)
private def box27034_11_gram48_run0 : Option (Grid 12) := box27034_11_gram48_run0Rows.map Grid.ofRows
private theorem box27034_11_gram48_run0_eq : (box27034_11_gram46_right.bind (run row27034Orientation.signs 6 0x906292b0b96090b4b964b460)) = box27034_11_gram48_run0 := by decide +kernel

private theorem box27034_11_gram48_run : box27034_11_gram46_right.bind (run row27034Orientation.signs 6 0x906292b0b96090b4b964b460) = box27034_11_gram48_run0 :=
  box27034_11_gram48_run0_eq

def box27034_11_gram48 : Tree 12 := .close 6 0x906292b0b96090b4b964b460
private theorem box27034_11_gram48_checked : box27034_11_gram48.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram48_run (by decide +kernel)

def box27034_11_gram46 : Tree 12 := .split 1 0xb260 4 6 (-139699185165479) box27034_11_gram47 box27034_11_gram48
private theorem box27034_11_gram46_checked : box27034_11_gram46.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram45_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram46_run box27034_11_gram46_left_eq box27034_11_gram46_right_eq box27034_11_gram47_checked box27034_11_gram48_checked

private def box27034_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram45_right.bind (run row27034Orientation.signs 18 0x20949264906492b3b96390626042634032406420429692b3b96332b0b34042b0b460b260))).map Grid.toRows)
private def box27034_11_gram49_run0 : Option (Grid 12) := box27034_11_gram49_run0Rows.map Grid.ofRows
private theorem box27034_11_gram49_run0_eq : (box27034_11_gram45_right.bind (run row27034Orientation.signs 18 0x20949264906492b3b96390626042634032406420429692b3b96332b0b34042b0b460b260)) = box27034_11_gram49_run0 := by decide +kernel

private theorem box27034_11_gram49_run : box27034_11_gram45_right.bind (run row27034Orientation.signs 18 0x20949264906492b3b96390626042634032406420429692b3b96332b0b34042b0b460b260) = box27034_11_gram49_run0 :=
  box27034_11_gram49_run0_eq

def box27034_11_gram49 : Tree 12 := .close 18 0x20949264906492b3b96390626042634032406420429692b3b96332b0b34042b0b460b260
private theorem box27034_11_gram49_checked : box27034_11_gram49.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram45_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram49_run (by decide +kernel)

def box27034_11_gram45 : Tree 12 := .split 5 0x904393646340631061b0 0 11 (-2309230584300) box27034_11_gram46 box27034_11_gram49
private theorem box27034_11_gram45_checked : box27034_11_gram45.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram43_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram45_run box27034_11_gram45_left_eq box27034_11_gram45_right_eq box27034_11_gram46_checked box27034_11_gram49_checked

def box27034_11_gram43 : Tree 12 := .split 0 0x0 0 6 (58456036101743) box27034_11_gram44 box27034_11_gram45
private theorem box27034_11_gram43_checked : box27034_11_gram43.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram31_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram43_run box27034_11_gram43_left_eq box27034_11_gram43_right_eq box27034_11_gram44_checked box27034_11_gram45_checked

def box27034_11_gram31 : Tree 12 := .split 2 0x61b0b410 4 6 (-162539828117555) box27034_11_gram32 box27034_11_gram43
private theorem box27034_11_gram31_checked : box27034_11_gram31.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram31_run box27034_11_gram31_left_eq box27034_11_gram31_right_eq box27034_11_gram32_checked box27034_11_gram43_checked

def box27034_11_gram7 : Tree 12 := .split 3 0x906242606140 0 11 (-25701491096078) box27034_11_gram8 box27034_11_gram31
private theorem box27034_11_gram7_checked : box27034_11_gram7.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram7_run box27034_11_gram7_left_eq box27034_11_gram7_right_eq box27034_11_gram8_checked box27034_11_gram31_checked

private theorem box27034_11_gram50_run : box27034_11_gram6_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram6_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram6_right

private def box27034_11_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram6_right 0 0 0 11 (-25701491096078) false).map Grid.toRows)
private def box27034_11_gram50_left : Option (Grid 12) := box27034_11_gram50_leftRows.map Grid.ofRows
private theorem box27034_11_gram50_left_eq : splitChild? row27034Orientation.signs box27034_11_gram6_right 0 0 0 11 (-25701491096078) false = box27034_11_gram50_left := by decide +kernel

private def box27034_11_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram6_right 0 0 0 11 (-25701491096078) true).map Grid.toRows)
private def box27034_11_gram50_right : Option (Grid 12) := box27034_11_gram50_rightRows.map Grid.ofRows
private theorem box27034_11_gram50_right_eq : splitChild? row27034Orientation.signs box27034_11_gram6_right 0 0 0 11 (-25701491096078) true = box27034_11_gram50_right := by decide +kernel

private def box27034_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram50_left.bind (run row27034Orientation.signs 5 0x90b660b261b0b410b210))).map Grid.toRows)
private def box27034_11_gram51_run0 : Option (Grid 12) := box27034_11_gram51_run0Rows.map Grid.ofRows
private theorem box27034_11_gram51_run0_eq : (box27034_11_gram50_left.bind (run row27034Orientation.signs 5 0x90b660b261b0b410b210)) = box27034_11_gram51_run0 := by decide +kernel

private theorem box27034_11_gram51_run : box27034_11_gram50_left.bind (run row27034Orientation.signs 5 0x90b660b261b0b410b210) = box27034_11_gram51_run0 :=
  box27034_11_gram51_run0_eq

private def box27034_11_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram51_run0 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box27034_11_gram51_left : Option (Grid 12) := box27034_11_gram51_leftRows.map Grid.ofRows
private theorem box27034_11_gram51_left_eq : splitChild? row27034Orientation.signs box27034_11_gram51_run0 0 0 4 6 (-162539828117555) false = box27034_11_gram51_left := by decide +kernel

private def box27034_11_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram51_run0 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box27034_11_gram51_right : Option (Grid 12) := box27034_11_gram51_rightRows.map Grid.ofRows
private theorem box27034_11_gram51_right_eq : splitChild? row27034Orientation.signs box27034_11_gram51_run0 0 0 4 6 (-162539828117555) true = box27034_11_gram51_right := by decide +kernel

private def box27034_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram51_left.bind (run row27034Orientation.signs 11 0x906292b1b26191b02160b140614090b4b964b041b460))).map Grid.toRows)
private def box27034_11_gram52_run0 : Option (Grid 12) := box27034_11_gram52_run0Rows.map Grid.ofRows
private theorem box27034_11_gram52_run0_eq : (box27034_11_gram51_left.bind (run row27034Orientation.signs 11 0x906292b1b26191b02160b140614090b4b964b041b460)) = box27034_11_gram52_run0 := by decide +kernel

private theorem box27034_11_gram52_run : box27034_11_gram51_left.bind (run row27034Orientation.signs 11 0x906292b1b26191b02160b140614090b4b964b041b460) = box27034_11_gram52_run0 :=
  box27034_11_gram52_run0_eq

def box27034_11_gram52 : Tree 12 := .close 11 0x906292b1b26191b02160b140614090b4b964b041b460
private theorem box27034_11_gram52_checked : box27034_11_gram52.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram51_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram52_run (by decide +kernel)

private theorem box27034_11_gram53_run : box27034_11_gram51_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram51_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram51_right

private def box27034_11_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram51_right 0 0 0 11 (-49093751607857) false).map Grid.toRows)
private def box27034_11_gram53_left : Option (Grid 12) := box27034_11_gram53_leftRows.map Grid.ofRows
private theorem box27034_11_gram53_left_eq : splitChild? row27034Orientation.signs box27034_11_gram51_right 0 0 0 11 (-49093751607857) false = box27034_11_gram53_left := by decide +kernel

private def box27034_11_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram51_right 0 0 0 11 (-49093751607857) true).map Grid.toRows)
private def box27034_11_gram53_right : Option (Grid 12) := box27034_11_gram53_rightRows.map Grid.ofRows
private theorem box27034_11_gram53_right_eq : splitChild? row27034Orientation.signs box27034_11_gram51_right 0 0 0 11 (-49093751607857) true = box27034_11_gram53_right := by decide +kernel

private def box27034_11_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram53_left.bind (run row27034Orientation.signs 15 0x906460b2906292b1b26191b02160b140614090b4b96460b2b460b260b410))).map Grid.toRows)
private def box27034_11_gram54_run0 : Option (Grid 12) := box27034_11_gram54_run0Rows.map Grid.ofRows
private theorem box27034_11_gram54_run0_eq : (box27034_11_gram53_left.bind (run row27034Orientation.signs 15 0x906460b2906292b1b26191b02160b140614090b4b96460b2b460b260b410)) = box27034_11_gram54_run0 := by decide +kernel

private theorem box27034_11_gram54_run : box27034_11_gram53_left.bind (run row27034Orientation.signs 15 0x906460b2906292b1b26191b02160b140614090b4b96460b2b460b260b410) = box27034_11_gram54_run0 :=
  box27034_11_gram54_run0_eq

def box27034_11_gram54 : Tree 12 := .close 15 0x906460b2906292b1b26191b02160b140614090b4b96460b2b460b260b410
private theorem box27034_11_gram54_checked : box27034_11_gram54.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram53_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram54_run (by decide +kernel)

private def box27034_11_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram53_right.bind (run row27034Orientation.signs 14 0x4231321090b6b96460b2b460b26042602160614060b221b0b260b410))).map Grid.toRows)
private def box27034_11_gram55_run0 : Option (Grid 12) := box27034_11_gram55_run0Rows.map Grid.ofRows
private theorem box27034_11_gram55_run0_eq : (box27034_11_gram53_right.bind (run row27034Orientation.signs 14 0x4231321090b6b96460b2b460b26042602160614060b221b0b260b410)) = box27034_11_gram55_run0 := by decide +kernel

private theorem box27034_11_gram55_run : box27034_11_gram53_right.bind (run row27034Orientation.signs 14 0x4231321090b6b96460b2b460b26042602160614060b221b0b260b410) = box27034_11_gram55_run0 :=
  box27034_11_gram55_run0_eq

private def box27034_11_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram55_run0 0 0 4 6 (-139699185165479) false).map Grid.toRows)
private def box27034_11_gram55_left : Option (Grid 12) := box27034_11_gram55_leftRows.map Grid.ofRows
private theorem box27034_11_gram55_left_eq : splitChild? row27034Orientation.signs box27034_11_gram55_run0 0 0 4 6 (-139699185165479) false = box27034_11_gram55_left := by decide +kernel

private def box27034_11_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram55_run0 0 0 4 6 (-139699185165479) true).map Grid.toRows)
private def box27034_11_gram55_right : Option (Grid 12) := box27034_11_gram55_rightRows.map Grid.ofRows
private theorem box27034_11_gram55_right_eq : splitChild? row27034Orientation.signs box27034_11_gram55_run0 0 0 4 6 (-139699185165479) true = box27034_11_gram55_right := by decide +kernel

private def box27034_11_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram55_left.bind (run row27034Orientation.signs 6 0x9062924090b4b964b4604260))).map Grid.toRows)
private def box27034_11_gram56_run0 : Option (Grid 12) := box27034_11_gram56_run0Rows.map Grid.ofRows
private theorem box27034_11_gram56_run0_eq : (box27034_11_gram55_left.bind (run row27034Orientation.signs 6 0x9062924090b4b964b4604260)) = box27034_11_gram56_run0 := by decide +kernel

private theorem box27034_11_gram56_run : box27034_11_gram55_left.bind (run row27034Orientation.signs 6 0x9062924090b4b964b4604260) = box27034_11_gram56_run0 :=
  box27034_11_gram56_run0_eq

def box27034_11_gram56 : Tree 12 := .close 6 0x9062924090b4b964b4604260
private theorem box27034_11_gram56_checked : box27034_11_gram56.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram55_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram56_run (by decide +kernel)

private def box27034_11_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram55_right.bind (run row27034Orientation.signs 5 0x6094906292b690b4b964))).map Grid.toRows)
private def box27034_11_gram57_run0 : Option (Grid 12) := box27034_11_gram57_run0Rows.map Grid.ofRows
private theorem box27034_11_gram57_run0_eq : (box27034_11_gram55_right.bind (run row27034Orientation.signs 5 0x6094906292b690b4b964)) = box27034_11_gram57_run0 := by decide +kernel

private theorem box27034_11_gram57_run : box27034_11_gram55_right.bind (run row27034Orientation.signs 5 0x6094906292b690b4b964) = box27034_11_gram57_run0 :=
  box27034_11_gram57_run0_eq

def box27034_11_gram57 : Tree 12 := .close 5 0x6094906292b690b4b964
private theorem box27034_11_gram57_checked : box27034_11_gram57.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram55_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram57_run (by decide +kernel)

def box27034_11_gram55 : Tree 12 := .split 14 0x4231321090b6b96460b2b460b26042602160614060b221b0b260b410 4 6 (-139699185165479) box27034_11_gram56 box27034_11_gram57
private theorem box27034_11_gram55_checked : box27034_11_gram55.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram53_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram55_run box27034_11_gram55_left_eq box27034_11_gram55_right_eq box27034_11_gram56_checked box27034_11_gram57_checked

def box27034_11_gram53 : Tree 12 := .split 0 0x0 0 11 (-49093751607857) box27034_11_gram54 box27034_11_gram55
private theorem box27034_11_gram53_checked : box27034_11_gram53.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram51_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram53_run box27034_11_gram53_left_eq box27034_11_gram53_right_eq box27034_11_gram54_checked box27034_11_gram55_checked

def box27034_11_gram51 : Tree 12 := .split 5 0x90b660b261b0b410b210 4 6 (-162539828117555) box27034_11_gram52 box27034_11_gram53
private theorem box27034_11_gram51_checked : box27034_11_gram51.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram50_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram51_run box27034_11_gram51_left_eq box27034_11_gram51_right_eq box27034_11_gram52_checked box27034_11_gram53_checked

private def box27034_11_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram50_right.bind (run row27034Orientation.signs 2 0x61b0b410))).map Grid.toRows)
private def box27034_11_gram58_run0 : Option (Grid 12) := box27034_11_gram58_run0Rows.map Grid.ofRows
private theorem box27034_11_gram58_run0_eq : (box27034_11_gram50_right.bind (run row27034Orientation.signs 2 0x61b0b410)) = box27034_11_gram58_run0 := by decide +kernel

private theorem box27034_11_gram58_run : box27034_11_gram50_right.bind (run row27034Orientation.signs 2 0x61b0b410) = box27034_11_gram58_run0 :=
  box27034_11_gram58_run0_eq

private def box27034_11_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram58_run0 0 0 4 6 (-162539828117555) false).map Grid.toRows)
private def box27034_11_gram58_left : Option (Grid 12) := box27034_11_gram58_leftRows.map Grid.ofRows
private theorem box27034_11_gram58_left_eq : splitChild? row27034Orientation.signs box27034_11_gram58_run0 0 0 4 6 (-162539828117555) false = box27034_11_gram58_left := by decide +kernel

private def box27034_11_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram58_run0 0 0 4 6 (-162539828117555) true).map Grid.toRows)
private def box27034_11_gram58_right : Option (Grid 12) := box27034_11_gram58_rightRows.map Grid.ofRows
private theorem box27034_11_gram58_right_eq : splitChild? row27034Orientation.signs box27034_11_gram58_run0 0 0 4 6 (-162539828117555) true = box27034_11_gram58_right := by decide +kernel

private def box27034_11_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram58_left.bind (run row27034Orientation.signs 5 0x936442b6b49663946340))).map Grid.toRows)
private def box27034_11_gram59_run0 : Option (Grid 12) := box27034_11_gram59_run0Rows.map Grid.ofRows
private theorem box27034_11_gram59_run0_eq : (box27034_11_gram58_left.bind (run row27034Orientation.signs 5 0x936442b6b49663946340)) = box27034_11_gram59_run0 := by decide +kernel

private theorem box27034_11_gram59_run : box27034_11_gram58_left.bind (run row27034Orientation.signs 5 0x936442b6b49663946340) = box27034_11_gram59_run0 :=
  box27034_11_gram59_run0_eq

private def box27034_11_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram59_run0 0 0 0 6 (123788471674505) false).map Grid.toRows)
private def box27034_11_gram59_left : Option (Grid 12) := box27034_11_gram59_leftRows.map Grid.ofRows
private theorem box27034_11_gram59_left_eq : splitChild? row27034Orientation.signs box27034_11_gram59_run0 0 0 0 6 (123788471674505) false = box27034_11_gram59_left := by decide +kernel

private def box27034_11_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram59_run0 0 0 0 6 (123788471674505) true).map Grid.toRows)
private def box27034_11_gram59_right : Option (Grid 12) := box27034_11_gram59_rightRows.map Grid.ofRows
private theorem box27034_11_gram59_right_eq : splitChild? row27034Orientation.signs box27034_11_gram59_run0 0 0 0 6 (123788471674505) true = box27034_11_gram59_right := by decide +kernel

private def box27034_11_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram59_left.bind (run row27034Orientation.signs 3 0x904393646340))).map Grid.toRows)
private def box27034_11_gram60_run0 : Option (Grid 12) := box27034_11_gram60_run0Rows.map Grid.ofRows
private theorem box27034_11_gram60_run0_eq : (box27034_11_gram59_left.bind (run row27034Orientation.signs 3 0x904393646340)) = box27034_11_gram60_run0 := by decide +kernel

private theorem box27034_11_gram60_run : box27034_11_gram59_left.bind (run row27034Orientation.signs 3 0x904393646340) = box27034_11_gram60_run0 :=
  box27034_11_gram60_run0_eq

private def box27034_11_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram60_run0 0 0 0 11 (-2309230584300) false).map Grid.toRows)
private def box27034_11_gram60_left : Option (Grid 12) := box27034_11_gram60_leftRows.map Grid.ofRows
private theorem box27034_11_gram60_left_eq : splitChild? row27034Orientation.signs box27034_11_gram60_run0 0 0 0 11 (-2309230584300) false = box27034_11_gram60_left := by decide +kernel

private def box27034_11_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram60_run0 0 0 0 11 (-2309230584300) true).map Grid.toRows)
private def box27034_11_gram60_right : Option (Grid 12) := box27034_11_gram60_rightRows.map Grid.ofRows
private theorem box27034_11_gram60_right_eq : splitChild? row27034Orientation.signs box27034_11_gram60_run0 0 0 0 11 (-2309230584300) true = box27034_11_gram60_right := by decide +kernel

private def box27034_11_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram60_left.bind (run row27034Orientation.signs 3 0x42b0b260b410))).map Grid.toRows)
private def box27034_11_gram61_run0 : Option (Grid 12) := box27034_11_gram61_run0Rows.map Grid.ofRows
private theorem box27034_11_gram61_run0_eq : (box27034_11_gram60_left.bind (run row27034Orientation.signs 3 0x42b0b260b410)) = box27034_11_gram61_run0 := by decide +kernel

private theorem box27034_11_gram61_run : box27034_11_gram60_left.bind (run row27034Orientation.signs 3 0x42b0b260b410) = box27034_11_gram61_run0 :=
  box27034_11_gram61_run0_eq

private def box27034_11_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram61_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram61_left : Option (Grid 12) := box27034_11_gram61_leftRows.map Grid.ofRows
private theorem box27034_11_gram61_left_eq : splitChild? row27034Orientation.signs box27034_11_gram61_run0 0 0 4 6 (-185380471069631) false = box27034_11_gram61_left := by decide +kernel

private def box27034_11_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram61_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram61_right : Option (Grid 12) := box27034_11_gram61_rightRows.map Grid.ofRows
private theorem box27034_11_gram61_right_eq : splitChild? row27034Orientation.signs box27034_11_gram61_run0 0 0 4 6 (-185380471069631) true = box27034_11_gram61_right := by decide +kernel

private def box27034_11_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram61_left.bind (run row27034Orientation.signs 4 0x429692b4b964b460))).map Grid.toRows)
private def box27034_11_gram62_run0 : Option (Grid 12) := box27034_11_gram62_run0Rows.map Grid.ofRows
private theorem box27034_11_gram62_run0_eq : (box27034_11_gram61_left.bind (run row27034Orientation.signs 4 0x429692b4b964b460)) = box27034_11_gram62_run0 := by decide +kernel

private theorem box27034_11_gram62_run : box27034_11_gram61_left.bind (run row27034Orientation.signs 4 0x429692b4b964b460) = box27034_11_gram62_run0 :=
  box27034_11_gram62_run0_eq

def box27034_11_gram62 : Tree 12 := .close 4 0x429692b4b964b460
private theorem box27034_11_gram62_checked : box27034_11_gram62.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram61_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram62_run (by decide +kernel)

private def box27034_11_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram61_right.bind (run row27034Orientation.signs 4 0x9062924090b4b964))).map Grid.toRows)
private def box27034_11_gram63_run0 : Option (Grid 12) := box27034_11_gram63_run0Rows.map Grid.ofRows
private theorem box27034_11_gram63_run0_eq : (box27034_11_gram61_right.bind (run row27034Orientation.signs 4 0x9062924090b4b964)) = box27034_11_gram63_run0 := by decide +kernel

private theorem box27034_11_gram63_run : box27034_11_gram61_right.bind (run row27034Orientation.signs 4 0x9062924090b4b964) = box27034_11_gram63_run0 :=
  box27034_11_gram63_run0_eq

def box27034_11_gram63 : Tree 12 := .close 4 0x9062924090b4b964
private theorem box27034_11_gram63_checked : box27034_11_gram63.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram61_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram63_run (by decide +kernel)

def box27034_11_gram61 : Tree 12 := .split 3 0x42b0b260b410 4 6 (-185380471069631) box27034_11_gram62 box27034_11_gram63
private theorem box27034_11_gram61_checked : box27034_11_gram61.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram60_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram61_run box27034_11_gram61_left_eq box27034_11_gram61_right_eq box27034_11_gram62_checked box27034_11_gram63_checked

private def box27034_11_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram60_right.bind (run row27034Orientation.signs 2 0xb260b410))).map Grid.toRows)
private def box27034_11_gram64_run0 : Option (Grid 12) := box27034_11_gram64_run0Rows.map Grid.ofRows
private theorem box27034_11_gram64_run0_eq : (box27034_11_gram60_right.bind (run row27034Orientation.signs 2 0xb260b410)) = box27034_11_gram64_run0 := by decide +kernel

private theorem box27034_11_gram64_run : box27034_11_gram60_right.bind (run row27034Orientation.signs 2 0xb260b410) = box27034_11_gram64_run0 :=
  box27034_11_gram64_run0_eq

private def box27034_11_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram64_run0 0 0 4 6 (-185380471069631) false).map Grid.toRows)
private def box27034_11_gram64_left : Option (Grid 12) := box27034_11_gram64_leftRows.map Grid.ofRows
private theorem box27034_11_gram64_left_eq : splitChild? row27034Orientation.signs box27034_11_gram64_run0 0 0 4 6 (-185380471069631) false = box27034_11_gram64_left := by decide +kernel

private def box27034_11_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram64_run0 0 0 4 6 (-185380471069631) true).map Grid.toRows)
private def box27034_11_gram64_right : Option (Grid 12) := box27034_11_gram64_rightRows.map Grid.ofRows
private theorem box27034_11_gram64_right_eq : splitChild? row27034Orientation.signs box27034_11_gram64_run0 0 0 4 6 (-185380471069631) true = box27034_11_gram64_right := by decide +kernel

private def box27034_11_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram64_left.bind (run row27034Orientation.signs 6 0x9062924090b4b96442b0b460))).map Grid.toRows)
private def box27034_11_gram65_run0 : Option (Grid 12) := box27034_11_gram65_run0Rows.map Grid.ofRows
private theorem box27034_11_gram65_run0_eq : (box27034_11_gram64_left.bind (run row27034Orientation.signs 6 0x9062924090b4b96442b0b460)) = box27034_11_gram65_run0 := by decide +kernel

private theorem box27034_11_gram65_run : box27034_11_gram64_left.bind (run row27034Orientation.signs 6 0x9062924090b4b96442b0b460) = box27034_11_gram65_run0 :=
  box27034_11_gram65_run0_eq

def box27034_11_gram65 : Tree 12 := .close 6 0x9062924090b4b96442b0b460
private theorem box27034_11_gram65_checked : box27034_11_gram65.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram64_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram65_run (by decide +kernel)

private def box27034_11_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram64_right.bind (run row27034Orientation.signs 9 0x90649062924090b4b964906342b0b4606340))).map Grid.toRows)
private def box27034_11_gram66_run0 : Option (Grid 12) := box27034_11_gram66_run0Rows.map Grid.ofRows
private theorem box27034_11_gram66_run0_eq : (box27034_11_gram64_right.bind (run row27034Orientation.signs 9 0x90649062924090b4b964906342b0b4606340)) = box27034_11_gram66_run0 := by decide +kernel

private theorem box27034_11_gram66_run : box27034_11_gram64_right.bind (run row27034Orientation.signs 9 0x90649062924090b4b964906342b0b4606340) = box27034_11_gram66_run0 :=
  box27034_11_gram66_run0_eq

def box27034_11_gram66 : Tree 12 := .close 9 0x90649062924090b4b964906342b0b4606340
private theorem box27034_11_gram66_checked : box27034_11_gram66.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram64_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram66_run (by decide +kernel)

def box27034_11_gram64 : Tree 12 := .split 2 0xb260b410 4 6 (-185380471069631) box27034_11_gram65 box27034_11_gram66
private theorem box27034_11_gram64_checked : box27034_11_gram64.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram60_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram64_run box27034_11_gram64_left_eq box27034_11_gram64_right_eq box27034_11_gram65_checked box27034_11_gram66_checked

def box27034_11_gram60 : Tree 12 := .split 3 0x904393646340 0 11 (-2309230584300) box27034_11_gram61 box27034_11_gram64
private theorem box27034_11_gram60_checked : box27034_11_gram60.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram59_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram60_run box27034_11_gram60_left_eq box27034_11_gram60_right_eq box27034_11_gram61_checked box27034_11_gram64_checked

private def box27034_11_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram59_right.bind (run row27034Orientation.signs 6 0xb9649062b460906360b26340))).map Grid.toRows)
private def box27034_11_gram67_run0 : Option (Grid 12) := box27034_11_gram67_run0Rows.map Grid.ofRows
private theorem box27034_11_gram67_run0_eq : (box27034_11_gram59_right.bind (run row27034Orientation.signs 6 0xb9649062b460906360b26340)) = box27034_11_gram67_run0 := by decide +kernel

private theorem box27034_11_gram67_run : box27034_11_gram59_right.bind (run row27034Orientation.signs 6 0xb9649062b460906360b26340) = box27034_11_gram67_run0 :=
  box27034_11_gram67_run0_eq

private def box27034_11_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram67_run0 0 0 0 11 (-2309230584300) false).map Grid.toRows)
private def box27034_11_gram67_left : Option (Grid 12) := box27034_11_gram67_leftRows.map Grid.ofRows
private theorem box27034_11_gram67_left_eq : splitChild? row27034Orientation.signs box27034_11_gram67_run0 0 0 0 11 (-2309230584300) false = box27034_11_gram67_left := by decide +kernel

private def box27034_11_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram67_run0 0 0 0 11 (-2309230584300) true).map Grid.toRows)
private def box27034_11_gram67_right : Option (Grid 12) := box27034_11_gram67_rightRows.map Grid.ofRows
private theorem box27034_11_gram67_right_eq : splitChild? row27034Orientation.signs box27034_11_gram67_run0 0 0 0 11 (-2309230584300) true = box27034_11_gram67_right := by decide +kernel

private def box27034_11_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram67_left.bind (run row27034Orientation.signs 8 0x209692b490b4b96442b0b460b260b410))).map Grid.toRows)
private def box27034_11_gram68_run0 : Option (Grid 12) := box27034_11_gram68_run0Rows.map Grid.ofRows
private theorem box27034_11_gram68_run0_eq : (box27034_11_gram67_left.bind (run row27034Orientation.signs 8 0x209692b490b4b96442b0b460b260b410)) = box27034_11_gram68_run0 := by decide +kernel

private theorem box27034_11_gram68_run : box27034_11_gram67_left.bind (run row27034Orientation.signs 8 0x209692b490b4b96442b0b460b260b410) = box27034_11_gram68_run0 :=
  box27034_11_gram68_run0_eq

def box27034_11_gram68 : Tree 12 := .close 8 0x209692b490b4b96442b0b460b260b410
private theorem box27034_11_gram68_checked : box27034_11_gram68.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram67_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram68_run (by decide +kernel)

private def box27034_11_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram67_right.bind (run row27034Orientation.signs 9 0xb0949062b960924090b460b242b0b260b410))).map Grid.toRows)
private def box27034_11_gram69_run0 : Option (Grid 12) := box27034_11_gram69_run0Rows.map Grid.ofRows
private theorem box27034_11_gram69_run0_eq : (box27034_11_gram67_right.bind (run row27034Orientation.signs 9 0xb0949062b960924090b460b242b0b260b410)) = box27034_11_gram69_run0 := by decide +kernel

private theorem box27034_11_gram69_run : box27034_11_gram67_right.bind (run row27034Orientation.signs 9 0xb0949062b960924090b460b242b0b260b410) = box27034_11_gram69_run0 :=
  box27034_11_gram69_run0_eq

def box27034_11_gram69 : Tree 12 := .close 9 0xb0949062b960924090b460b242b0b260b410
private theorem box27034_11_gram69_checked : box27034_11_gram69.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram67_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram69_run (by decide +kernel)

def box27034_11_gram67 : Tree 12 := .split 6 0xb9649062b460906360b26340 0 11 (-2309230584300) box27034_11_gram68 box27034_11_gram69
private theorem box27034_11_gram67_checked : box27034_11_gram67.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram59_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram67_run box27034_11_gram67_left_eq box27034_11_gram67_right_eq box27034_11_gram68_checked box27034_11_gram69_checked

def box27034_11_gram59 : Tree 12 := .split 5 0x936442b6b49663946340 0 6 (123788471674505) box27034_11_gram60 box27034_11_gram67
private theorem box27034_11_gram59_checked : box27034_11_gram59.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram58_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram59_run box27034_11_gram59_left_eq box27034_11_gram59_right_eq box27034_11_gram60_checked box27034_11_gram67_checked

private theorem box27034_11_gram70_run : box27034_11_gram58_right.bind (run row27034Orientation.signs 0 0x0) = box27034_11_gram58_right :=
  run_from_zero row27034Orientation.signs 0 box27034_11_gram58_right

private def box27034_11_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram58_right 0 0 0 6 (123788471674505) false).map Grid.toRows)
private def box27034_11_gram70_left : Option (Grid 12) := box27034_11_gram70_leftRows.map Grid.ofRows
private theorem box27034_11_gram70_left_eq : splitChild? row27034Orientation.signs box27034_11_gram58_right 0 0 0 6 (123788471674505) false = box27034_11_gram70_left := by decide +kernel

private def box27034_11_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram58_right 0 0 0 6 (123788471674505) true).map Grid.toRows)
private def box27034_11_gram70_right : Option (Grid 12) := box27034_11_gram70_rightRows.map Grid.ofRows
private theorem box27034_11_gram70_right_eq : splitChild? row27034Orientation.signs box27034_11_gram58_right 0 0 0 6 (123788471674505) true = box27034_11_gram70_right := by decide +kernel

private def box27034_11_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram70_left.bind (run row27034Orientation.signs 3 0x936463106140))).map Grid.toRows)
private def box27034_11_gram71_run0 : Option (Grid 12) := box27034_11_gram71_run0Rows.map Grid.ofRows
private theorem box27034_11_gram71_run0_eq : (box27034_11_gram70_left.bind (run row27034Orientation.signs 3 0x936463106140)) = box27034_11_gram71_run0 := by decide +kernel

private theorem box27034_11_gram71_run : box27034_11_gram70_left.bind (run row27034Orientation.signs 3 0x936463106140) = box27034_11_gram71_run0 :=
  box27034_11_gram71_run0_eq

private def box27034_11_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram71_run0 0 0 0 11 (-2309230584300) false).map Grid.toRows)
private def box27034_11_gram71_left : Option (Grid 12) := box27034_11_gram71_leftRows.map Grid.ofRows
private theorem box27034_11_gram71_left_eq : splitChild? row27034Orientation.signs box27034_11_gram71_run0 0 0 0 11 (-2309230584300) false = box27034_11_gram71_left := by decide +kernel

private def box27034_11_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram71_run0 0 0 0 11 (-2309230584300) true).map Grid.toRows)
private def box27034_11_gram71_right : Option (Grid 12) := box27034_11_gram71_rightRows.map Grid.ofRows
private theorem box27034_11_gram71_right_eq : splitChild? row27034Orientation.signs box27034_11_gram71_run0 0 0 0 11 (-2309230584300) true = box27034_11_gram71_right := by decide +kernel

private def box27034_11_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram71_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_11_gram72_run0 : Option (Grid 12) := box27034_11_gram72_run0Rows.map Grid.ofRows
private theorem box27034_11_gram72_run0_eq : (box27034_11_gram71_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_11_gram72_run0 := by decide +kernel

private theorem box27034_11_gram72_run : box27034_11_gram71_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_11_gram72_run0 :=
  box27034_11_gram72_run0_eq

private def box27034_11_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram72_run0 0 0 4 6 (-139699185165479) false).map Grid.toRows)
private def box27034_11_gram72_left : Option (Grid 12) := box27034_11_gram72_leftRows.map Grid.ofRows
private theorem box27034_11_gram72_left_eq : splitChild? row27034Orientation.signs box27034_11_gram72_run0 0 0 4 6 (-139699185165479) false = box27034_11_gram72_left := by decide +kernel

private def box27034_11_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram72_run0 0 0 4 6 (-139699185165479) true).map Grid.toRows)
private def box27034_11_gram72_right : Option (Grid 12) := box27034_11_gram72_rightRows.map Grid.ofRows
private theorem box27034_11_gram72_right_eq : splitChild? row27034Orientation.signs box27034_11_gram72_run0 0 0 4 6 (-139699185165479) true = box27034_11_gram72_right := by decide +kernel

private def box27034_11_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram72_left.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_11_gram73_run0 : Option (Grid 12) := box27034_11_gram73_run0Rows.map Grid.ofRows
private theorem box27034_11_gram73_run0_eq : (box27034_11_gram72_left.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340)) = box27034_11_gram73_run0 := by decide +kernel

private theorem box27034_11_gram73_run : box27034_11_gram72_left.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340) = box27034_11_gram73_run0 :=
  box27034_11_gram73_run0_eq

def box27034_11_gram73 : Tree 12 := .close 8 0x9064906292b690b4b9649063b4606340
private theorem box27034_11_gram73_checked : box27034_11_gram73.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram72_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram73_run (by decide +kernel)

private def box27034_11_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram72_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_11_gram74_run0 : Option (Grid 12) := box27034_11_gram74_run0Rows.map Grid.ofRows
private theorem box27034_11_gram74_run0_eq : (box27034_11_gram72_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340)) = box27034_11_gram74_run0 := by decide +kernel

private theorem box27034_11_gram74_run : box27034_11_gram72_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340) = box27034_11_gram74_run0 :=
  box27034_11_gram74_run0_eq

def box27034_11_gram74 : Tree 12 := .close 8 0x9064906292b690b4b9649063b4606340
private theorem box27034_11_gram74_checked : box27034_11_gram74.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram72_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram74_run (by decide +kernel)

def box27034_11_gram72 : Tree 12 := .split 1 0xb260 4 6 (-139699185165479) box27034_11_gram73 box27034_11_gram74
private theorem box27034_11_gram72_checked : box27034_11_gram72.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram71_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram72_run box27034_11_gram72_left_eq box27034_11_gram72_right_eq box27034_11_gram73_checked box27034_11_gram74_checked

private def box27034_11_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram71_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_11_gram75_run0 : Option (Grid 12) := box27034_11_gram75_run0Rows.map Grid.ofRows
private theorem box27034_11_gram75_run0_eq : (box27034_11_gram71_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_11_gram75_run0 := by decide +kernel

private theorem box27034_11_gram75_run : box27034_11_gram71_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_11_gram75_run0 :=
  box27034_11_gram75_run0_eq

private def box27034_11_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram75_run0 0 0 4 6 (-139699185165479) false).map Grid.toRows)
private def box27034_11_gram75_left : Option (Grid 12) := box27034_11_gram75_leftRows.map Grid.ofRows
private theorem box27034_11_gram75_left_eq : splitChild? row27034Orientation.signs box27034_11_gram75_run0 0 0 4 6 (-139699185165479) false = box27034_11_gram75_left := by decide +kernel

private def box27034_11_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram75_run0 0 0 4 6 (-139699185165479) true).map Grid.toRows)
private def box27034_11_gram75_right : Option (Grid 12) := box27034_11_gram75_rightRows.map Grid.ofRows
private theorem box27034_11_gram75_right_eq : splitChild? row27034Orientation.signs box27034_11_gram75_run0 0 0 4 6 (-139699185165479) true = box27034_11_gram75_right := by decide +kernel

private def box27034_11_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram75_left.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_11_gram76_run0 : Option (Grid 12) := box27034_11_gram76_run0Rows.map Grid.ofRows
private theorem box27034_11_gram76_run0_eq : (box27034_11_gram75_left.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340)) = box27034_11_gram76_run0 := by decide +kernel

private theorem box27034_11_gram76_run : box27034_11_gram75_left.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340) = box27034_11_gram76_run0 :=
  box27034_11_gram76_run0_eq

def box27034_11_gram76 : Tree 12 := .close 8 0x9064906292b690b4b9649063b4606340
private theorem box27034_11_gram76_checked : box27034_11_gram76.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram75_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram76_run (by decide +kernel)

private def box27034_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram75_right.bind (run row27034Orientation.signs 8 0x906292b0b96090b4b9649063b4606340))).map Grid.toRows)
private def box27034_11_gram77_run0 : Option (Grid 12) := box27034_11_gram77_run0Rows.map Grid.ofRows
private theorem box27034_11_gram77_run0_eq : (box27034_11_gram75_right.bind (run row27034Orientation.signs 8 0x906292b0b96090b4b9649063b4606340)) = box27034_11_gram77_run0 := by decide +kernel

private theorem box27034_11_gram77_run : box27034_11_gram75_right.bind (run row27034Orientation.signs 8 0x906292b0b96090b4b9649063b4606340) = box27034_11_gram77_run0 :=
  box27034_11_gram77_run0_eq

def box27034_11_gram77 : Tree 12 := .close 8 0x906292b0b96090b4b9649063b4606340
private theorem box27034_11_gram77_checked : box27034_11_gram77.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram75_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram77_run (by decide +kernel)

def box27034_11_gram75 : Tree 12 := .split 1 0xb260 4 6 (-139699185165479) box27034_11_gram76 box27034_11_gram77
private theorem box27034_11_gram75_checked : box27034_11_gram75.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram71_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram75_run box27034_11_gram75_left_eq box27034_11_gram75_right_eq box27034_11_gram76_checked box27034_11_gram77_checked

def box27034_11_gram71 : Tree 12 := .split 3 0x936463106140 0 11 (-2309230584300) box27034_11_gram72 box27034_11_gram75
private theorem box27034_11_gram71_checked : box27034_11_gram71.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram70_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram71_run box27034_11_gram71_left_eq box27034_11_gram71_right_eq box27034_11_gram72_checked box27034_11_gram75_checked

private def box27034_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram70_right.bind (run row27034Orientation.signs 1 0x60b2))).map Grid.toRows)
private def box27034_11_gram78_run0 : Option (Grid 12) := box27034_11_gram78_run0Rows.map Grid.ofRows
private theorem box27034_11_gram78_run0_eq : (box27034_11_gram70_right.bind (run row27034Orientation.signs 1 0x60b2)) = box27034_11_gram78_run0 := by decide +kernel

private theorem box27034_11_gram78_run : box27034_11_gram70_right.bind (run row27034Orientation.signs 1 0x60b2) = box27034_11_gram78_run0 :=
  box27034_11_gram78_run0_eq

private def box27034_11_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram78_run0 0 0 0 11 (-2309230584300) false).map Grid.toRows)
private def box27034_11_gram78_left : Option (Grid 12) := box27034_11_gram78_leftRows.map Grid.ofRows
private theorem box27034_11_gram78_left_eq : splitChild? row27034Orientation.signs box27034_11_gram78_run0 0 0 0 11 (-2309230584300) false = box27034_11_gram78_left := by decide +kernel

private def box27034_11_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram78_run0 0 0 0 11 (-2309230584300) true).map Grid.toRows)
private def box27034_11_gram78_right : Option (Grid 12) := box27034_11_gram78_rightRows.map Grid.ofRows
private theorem box27034_11_gram78_right_eq : splitChild? row27034Orientation.signs box27034_11_gram78_run0 0 0 0 11 (-2309230584300) true = box27034_11_gram78_right := by decide +kernel

private def box27034_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram78_left.bind (run row27034Orientation.signs 15 0x906460b2906292b092b690b49062b26092b690b6b96460b2b460b260b410))).map Grid.toRows)
private def box27034_11_gram79_run0 : Option (Grid 12) := box27034_11_gram79_run0Rows.map Grid.ofRows
private theorem box27034_11_gram79_run0_eq : (box27034_11_gram78_left.bind (run row27034Orientation.signs 15 0x906460b2906292b092b690b49062b26092b690b6b96460b2b460b260b410)) = box27034_11_gram79_run0 := by decide +kernel

private theorem box27034_11_gram79_run : box27034_11_gram78_left.bind (run row27034Orientation.signs 15 0x906460b2906292b092b690b49062b26092b690b6b96460b2b460b260b410) = box27034_11_gram79_run0 :=
  box27034_11_gram79_run0_eq

def box27034_11_gram79 : Tree 12 := .close 15 0x906460b2906292b092b690b49062b26092b690b6b96460b2b460b260b410
private theorem box27034_11_gram79_checked : box27034_11_gram79.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram78_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram79_run (by decide +kernel)

private def box27034_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram78_right.bind (run row27034Orientation.signs 7 0x9062b26090b6b96460b2b460b260))).map Grid.toRows)
private def box27034_11_gram80_run0 : Option (Grid 12) := box27034_11_gram80_run0Rows.map Grid.ofRows
private theorem box27034_11_gram80_run0_eq : (box27034_11_gram78_right.bind (run row27034Orientation.signs 7 0x9062b26090b6b96460b2b460b260)) = box27034_11_gram80_run0 := by decide +kernel

private theorem box27034_11_gram80_run : box27034_11_gram78_right.bind (run row27034Orientation.signs 7 0x9062b26090b6b96460b2b460b260) = box27034_11_gram80_run0 :=
  box27034_11_gram80_run0_eq

private def box27034_11_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram80_run0 0 0 4 6 (-139699185165479) false).map Grid.toRows)
private def box27034_11_gram80_left : Option (Grid 12) := box27034_11_gram80_leftRows.map Grid.ofRows
private theorem box27034_11_gram80_left_eq : splitChild? row27034Orientation.signs box27034_11_gram80_run0 0 0 4 6 (-139699185165479) false = box27034_11_gram80_left := by decide +kernel

private def box27034_11_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_11_gram80_run0 0 0 4 6 (-139699185165479) true).map Grid.toRows)
private def box27034_11_gram80_right : Option (Grid 12) := box27034_11_gram80_rightRows.map Grid.ofRows
private theorem box27034_11_gram80_right_eq : splitChild? row27034Orientation.signs box27034_11_gram80_run0 0 0 4 6 (-139699185165479) true = box27034_11_gram80_right := by decide +kernel

private def box27034_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram80_left.bind (run row27034Orientation.signs 7 0x9064906292b092b690b4b964b460))).map Grid.toRows)
private def box27034_11_gram81_run0 : Option (Grid 12) := box27034_11_gram81_run0Rows.map Grid.ofRows
private theorem box27034_11_gram81_run0_eq : (box27034_11_gram80_left.bind (run row27034Orientation.signs 7 0x9064906292b092b690b4b964b460)) = box27034_11_gram81_run0 := by decide +kernel

private theorem box27034_11_gram81_run : box27034_11_gram80_left.bind (run row27034Orientation.signs 7 0x9064906292b092b690b4b964b460) = box27034_11_gram81_run0 :=
  box27034_11_gram81_run0_eq

def box27034_11_gram81 : Tree 12 := .close 7 0x9064906292b092b690b4b964b460
private theorem box27034_11_gram81_checked : box27034_11_gram81.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram80_left = true :=
  Tree.checkToFrom_close_eq box27034_11_gram81_run (by decide +kernel)

private def box27034_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_11_gram80_right.bind (run row27034Orientation.signs 6 0x6420429692b6b96442b0b460))).map Grid.toRows)
private def box27034_11_gram82_run0 : Option (Grid 12) := box27034_11_gram82_run0Rows.map Grid.ofRows
private theorem box27034_11_gram82_run0_eq : (box27034_11_gram80_right.bind (run row27034Orientation.signs 6 0x6420429692b6b96442b0b460)) = box27034_11_gram82_run0 := by decide +kernel

private theorem box27034_11_gram82_run : box27034_11_gram80_right.bind (run row27034Orientation.signs 6 0x6420429692b6b96442b0b460) = box27034_11_gram82_run0 :=
  box27034_11_gram82_run0_eq

def box27034_11_gram82 : Tree 12 := .close 6 0x6420429692b6b96442b0b460
private theorem box27034_11_gram82_checked : box27034_11_gram82.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram80_right = true :=
  Tree.checkToFrom_close_eq box27034_11_gram82_run (by decide +kernel)

def box27034_11_gram80 : Tree 12 := .split 7 0x9062b26090b6b96460b2b460b260 4 6 (-139699185165479) box27034_11_gram81 box27034_11_gram82
private theorem box27034_11_gram80_checked : box27034_11_gram80.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram78_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram80_run box27034_11_gram80_left_eq box27034_11_gram80_right_eq box27034_11_gram81_checked box27034_11_gram82_checked

def box27034_11_gram78 : Tree 12 := .split 1 0x60b2 0 11 (-2309230584300) box27034_11_gram79 box27034_11_gram80
private theorem box27034_11_gram78_checked : box27034_11_gram78.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram70_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram78_run box27034_11_gram78_left_eq box27034_11_gram78_right_eq box27034_11_gram79_checked box27034_11_gram80_checked

def box27034_11_gram70 : Tree 12 := .split 0 0x0 0 6 (123788471674505) box27034_11_gram71 box27034_11_gram78
private theorem box27034_11_gram70_checked : box27034_11_gram70.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram58_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram70_run box27034_11_gram70_left_eq box27034_11_gram70_right_eq box27034_11_gram71_checked box27034_11_gram78_checked

def box27034_11_gram58 : Tree 12 := .split 2 0x61b0b410 4 6 (-162539828117555) box27034_11_gram59 box27034_11_gram70
private theorem box27034_11_gram58_checked : box27034_11_gram58.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram50_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram58_run box27034_11_gram58_left_eq box27034_11_gram58_right_eq box27034_11_gram59_checked box27034_11_gram70_checked

def box27034_11_gram50 : Tree 12 := .split 0 0x0 0 11 (-25701491096078) box27034_11_gram51 box27034_11_gram58
private theorem box27034_11_gram50_checked : box27034_11_gram50.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram6_right = true :=
  Tree.checkToFrom_split_eq box27034_11_gram50_run box27034_11_gram50_left_eq box27034_11_gram50_right_eq box27034_11_gram51_checked box27034_11_gram58_checked

def box27034_11_gram6 : Tree 12 := .split 1 0xb496 0 6 (91416101798388) box27034_11_gram7 box27034_11_gram50
theorem box27034_11_gram6_checked : box27034_11_gram6.checkToFrom row27034Orientation.signs (fun _ => false) box27034_11_gram5_left = true :=
  Tree.checkToFrom_split_eq box27034_11_gram6_run box27034_11_gram6_left_eq box27034_11_gram6_right_eq box27034_11_gram7_checked box27034_11_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
