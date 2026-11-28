module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box04.Bounds

/-! # Gram checks for row 27034 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram7_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_4_gram8_run0 : Option (Grid 12) := box27034_4_gram8_run0Rows.map Grid.ofRows
private theorem box27034_4_gram8_run0_eq : (box27034_4_gram7_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_4_gram8_run0 := by decide +kernel

private theorem box27034_4_gram8_run : box27034_4_gram7_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_4_gram8_run0 :=
  box27034_4_gram8_run0_eq

private def box27034_4_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram8_run0 0 0 0 6 (85958733782075) false).map Grid.toRows)
private def box27034_4_gram8_left : Option (Grid 12) := box27034_4_gram8_leftRows.map Grid.ofRows
private theorem box27034_4_gram8_left_eq : splitChild? row27034Orientation.signs box27034_4_gram8_run0 0 0 0 6 (85958733782075) false = box27034_4_gram8_left := by decide +kernel

private def box27034_4_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram8_run0 0 0 0 6 (85958733782075) true).map Grid.toRows)
private def box27034_4_gram8_right : Option (Grid 12) := box27034_4_gram8_rightRows.map Grid.ofRows
private theorem box27034_4_gram8_right_eq : splitChild? row27034Orientation.signs box27034_4_gram8_run0 0 0 0 6 (85958733782075) true = box27034_4_gram8_right := by decide +kernel

private def box27034_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram8_left.bind (run row27034Orientation.signs 2 0x90626140))).map Grid.toRows)
private def box27034_4_gram9_run0 : Option (Grid 12) := box27034_4_gram9_run0Rows.map Grid.ofRows
private theorem box27034_4_gram9_run0_eq : (box27034_4_gram8_left.bind (run row27034Orientation.signs 2 0x90626140)) = box27034_4_gram9_run0 := by decide +kernel

private theorem box27034_4_gram9_run : box27034_4_gram8_left.bind (run row27034Orientation.signs 2 0x90626140) = box27034_4_gram9_run0 :=
  box27034_4_gram9_run0_eq

private def box27034_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram9_run0 0 0 0 11 (-31864332070739) false).map Grid.toRows)
private def box27034_4_gram9_left : Option (Grid 12) := box27034_4_gram9_leftRows.map Grid.ofRows
private theorem box27034_4_gram9_left_eq : splitChild? row27034Orientation.signs box27034_4_gram9_run0 0 0 0 11 (-31864332070739) false = box27034_4_gram9_left := by decide +kernel

private def box27034_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram9_run0 0 0 0 11 (-31864332070739) true).map Grid.toRows)
private def box27034_4_gram9_right : Option (Grid 12) := box27034_4_gram9_rightRows.map Grid.ofRows
private theorem box27034_4_gram9_right_eq : splitChild? row27034Orientation.signs box27034_4_gram9_run0 0 0 0 11 (-31864332070739) true = box27034_4_gram9_right := by decide +kernel

private def box27034_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram9_left.bind (run row27034Orientation.signs 2 0x61b0b410))).map Grid.toRows)
private def box27034_4_gram10_run0 : Option (Grid 12) := box27034_4_gram10_run0Rows.map Grid.ofRows
private theorem box27034_4_gram10_run0_eq : (box27034_4_gram9_left.bind (run row27034Orientation.signs 2 0x61b0b410)) = box27034_4_gram10_run0 := by decide +kernel

private theorem box27034_4_gram10_run : box27034_4_gram9_left.bind (run row27034Orientation.signs 2 0x61b0b410) = box27034_4_gram10_run0 :=
  box27034_4_gram10_run0_eq

private def box27034_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram10_run0 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box27034_4_gram10_left : Option (Grid 12) := box27034_4_gram10_leftRows.map Grid.ofRows
private theorem box27034_4_gram10_left_eq : splitChild? row27034Orientation.signs box27034_4_gram10_run0 0 0 4 6 (-158702531986861) false = box27034_4_gram10_left := by decide +kernel

private def box27034_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram10_run0 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box27034_4_gram10_right : Option (Grid 12) := box27034_4_gram10_rightRows.map Grid.ofRows
private theorem box27034_4_gram10_right_eq : splitChild? row27034Orientation.signs box27034_4_gram10_run0 0 0 4 6 (-158702531986861) true = box27034_4_gram10_right := by decide +kernel

private def box27034_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram10_left.bind (run row27034Orientation.signs 14 0x80b4b084b480843080b4843080b4843080b484b3b340b310b140b496))).map Grid.toRows)
private def box27034_4_gram11_run0 : Option (Grid 12) := box27034_4_gram11_run0Rows.map Grid.ofRows
private theorem box27034_4_gram11_run0_eq : (box27034_4_gram10_left.bind (run row27034Orientation.signs 14 0x80b4b084b480843080b4843080b4843080b484b3b340b310b140b496)) = box27034_4_gram11_run0 := by decide +kernel

private theorem box27034_4_gram11_run : box27034_4_gram10_left.bind (run row27034Orientation.signs 14 0x80b4b084b480843080b4843080b4843080b484b3b340b310b140b496) = box27034_4_gram11_run0 :=
  box27034_4_gram11_run0_eq

private def box27034_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram11_run0 0 0 0 6 (51931836854992) false).map Grid.toRows)
private def box27034_4_gram11_left : Option (Grid 12) := box27034_4_gram11_leftRows.map Grid.ofRows
private theorem box27034_4_gram11_left_eq : splitChild? row27034Orientation.signs box27034_4_gram11_run0 0 0 0 6 (51931836854992) false = box27034_4_gram11_left := by decide +kernel

private def box27034_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram11_run0 0 0 0 6 (51931836854992) true).map Grid.toRows)
private def box27034_4_gram11_right : Option (Grid 12) := box27034_4_gram11_rightRows.map Grid.ofRows
private theorem box27034_4_gram11_right_eq : splitChild? row27034Orientation.signs box27034_4_gram11_run0 0 0 0 6 (51931836854992) true = box27034_4_gram11_right := by decide +kernel

private def box27034_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram11_left.bind (run row27034Orientation.signs 18 0xb960b94090b4b0849043b480b460843080b4b084b96493649062b480b460634084306310))).map Grid.toRows)
private def box27034_4_gram12_run0 : Option (Grid 12) := box27034_4_gram12_run0Rows.map Grid.ofRows
private theorem box27034_4_gram12_run0_eq : (box27034_4_gram11_left.bind (run row27034Orientation.signs 18 0xb960b94090b4b0849043b480b460843080b4b084b96493649062b480b460634084306310)) = box27034_4_gram12_run0 := by decide +kernel

private theorem box27034_4_gram12_run : box27034_4_gram11_left.bind (run row27034Orientation.signs 18 0xb960b94090b4b0849043b480b460843080b4b084b96493649062b480b460634084306310) = box27034_4_gram12_run0 :=
  box27034_4_gram12_run0_eq

def box27034_4_gram12 : Tree 12 := .close 18 0xb960b94090b4b0849043b480b460843080b4b084b96493649062b480b460634084306310
private theorem box27034_4_gram12_checked : box27034_4_gram12.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram12_run (by decide +kernel)

private def box27034_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram11_right.bind (run row27034Orientation.signs 19 0x6094906292b1b960b26090b4b08491439043b9649364631061b0b4802160634061408430b410))).map Grid.toRows)
private def box27034_4_gram13_run0 : Option (Grid 12) := box27034_4_gram13_run0Rows.map Grid.ofRows
private theorem box27034_4_gram13_run0_eq : (box27034_4_gram11_right.bind (run row27034Orientation.signs 19 0x6094906292b1b960b26090b4b08491439043b9649364631061b0b4802160634061408430b410)) = box27034_4_gram13_run0 := by decide +kernel

private theorem box27034_4_gram13_run : box27034_4_gram11_right.bind (run row27034Orientation.signs 19 0x6094906292b1b960b26090b4b08491439043b9649364631061b0b4802160634061408430b410) = box27034_4_gram13_run0 :=
  box27034_4_gram13_run0_eq

def box27034_4_gram13 : Tree 12 := .close 19 0x6094906292b1b960b26090b4b08491439043b9649364631061b0b4802160634061408430b410
private theorem box27034_4_gram13_checked : box27034_4_gram13.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram13_run (by decide +kernel)

def box27034_4_gram11 : Tree 12 := .split 14 0x80b4b084b480843080b4843080b4843080b484b3b340b310b140b496 0 6 (51931836854992) box27034_4_gram12 box27034_4_gram13
private theorem box27034_4_gram11_checked : box27034_4_gram11.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram11_run box27034_4_gram11_left_eq box27034_4_gram11_right_eq box27034_4_gram12_checked box27034_4_gram13_checked

private theorem box27034_4_gram14_run : box27034_4_gram10_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram10_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram10_right

private def box27034_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram10_right 0 0 0 6 (51931836854992) false).map Grid.toRows)
private def box27034_4_gram14_left : Option (Grid 12) := box27034_4_gram14_leftRows.map Grid.ofRows
private theorem box27034_4_gram14_left_eq : splitChild? row27034Orientation.signs box27034_4_gram10_right 0 0 0 6 (51931836854992) false = box27034_4_gram14_left := by decide +kernel

private def box27034_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram10_right 0 0 0 6 (51931836854992) true).map Grid.toRows)
private def box27034_4_gram14_right : Option (Grid 12) := box27034_4_gram14_rightRows.map Grid.ofRows
private theorem box27034_4_gram14_right_eq : splitChild? row27034Orientation.signs box27034_4_gram10_right 0 0 0 6 (51931836854992) true = box27034_4_gram14_right := by decide +kernel

private def box27034_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram14_left.bind (run row27034Orientation.signs 23 0xb48384b0b480b460b340843080b4b084843080b4843080b4843080b4843080b4843080b484b3b3408061b4606140))).map Grid.toRows)
private def box27034_4_gram15_run0 : Option (Grid 12) := box27034_4_gram15_run0Rows.map Grid.ofRows
private theorem box27034_4_gram15_run0_eq : (box27034_4_gram14_left.bind (run row27034Orientation.signs 23 0xb48384b0b480b460b340843080b4b084843080b4843080b4843080b4843080b4843080b484b3b3408061b4606140)) = box27034_4_gram15_run0 := by decide +kernel

private theorem box27034_4_gram15_run : box27034_4_gram14_left.bind (run row27034Orientation.signs 23 0xb48384b0b480b460b340843080b4b084843080b4843080b4843080b4843080b4843080b484b3b3408061b4606140) = box27034_4_gram15_run0 :=
  box27034_4_gram15_run0_eq

def box27034_4_gram15 : Tree 12 := .close 23 0xb48384b0b480b460b340843080b4b084843080b4843080b4843080b4843080b4843080b484b3b3408061b4606140
private theorem box27034_4_gram15_checked : box27034_4_gram15.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram14_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram15_run (by decide +kernel)

private def box27034_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram14_right.bind (run row27034Orientation.signs 4 0x9043936463406310))).map Grid.toRows)
private def box27034_4_gram16_run0 : Option (Grid 12) := box27034_4_gram16_run0Rows.map Grid.ofRows
private theorem box27034_4_gram16_run0_eq : (box27034_4_gram14_right.bind (run row27034Orientation.signs 4 0x9043936463406310)) = box27034_4_gram16_run0 := by decide +kernel

private theorem box27034_4_gram16_run : box27034_4_gram14_right.bind (run row27034Orientation.signs 4 0x9043936463406310) = box27034_4_gram16_run0 :=
  box27034_4_gram16_run0_eq

private def box27034_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram16_run0 0 0 0 11 (-55614271545131) false).map Grid.toRows)
private def box27034_4_gram16_left : Option (Grid 12) := box27034_4_gram16_leftRows.map Grid.ofRows
private theorem box27034_4_gram16_left_eq : splitChild? row27034Orientation.signs box27034_4_gram16_run0 0 0 0 11 (-55614271545131) false = box27034_4_gram16_left := by decide +kernel

private def box27034_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram16_run0 0 0 0 11 (-55614271545131) true).map Grid.toRows)
private def box27034_4_gram16_right : Option (Grid 12) := box27034_4_gram16_rightRows.map Grid.ofRows
private theorem box27034_4_gram16_right_eq : splitChild? row27034Orientation.signs box27034_4_gram16_run0 0 0 0 11 (-55614271545131) true = box27034_4_gram16_right := by decide +kernel

private def box27034_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram16_left.bind (run row27034Orientation.signs 21 0x409690b4b964b4839062b940b34092b6b964b4839062b34092b6b964b483b340b483b260b340b410b310))).map Grid.toRows)
private def box27034_4_gram17_run0 : Option (Grid 12) := box27034_4_gram17_run0Rows.map Grid.ofRows
private theorem box27034_4_gram17_run0_eq : (box27034_4_gram16_left.bind (run row27034Orientation.signs 21 0x409690b4b964b4839062b940b34092b6b964b4839062b34092b6b964b483b340b483b260b340b410b310)) = box27034_4_gram17_run0 := by decide +kernel

private theorem box27034_4_gram17_run : box27034_4_gram16_left.bind (run row27034Orientation.signs 21 0x409690b4b964b4839062b940b34092b6b964b4839062b34092b6b964b483b340b483b260b340b410b310) = box27034_4_gram17_run0 :=
  box27034_4_gram17_run0_eq

def box27034_4_gram17 : Tree 12 := .close 21 0x409690b4b964b4839062b940b34092b6b964b4839062b34092b6b964b483b340b483b260b340b410b310
private theorem box27034_4_gram17_checked : box27034_4_gram17.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram17_run (by decide +kernel)

private def box27034_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram16_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_4_gram18_run0 : Option (Grid 12) := box27034_4_gram18_run0Rows.map Grid.ofRows
private theorem box27034_4_gram18_run0_eq : (box27034_4_gram16_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_4_gram18_run0 := by decide +kernel

private theorem box27034_4_gram18_run : box27034_4_gram16_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_4_gram18_run0 :=
  box27034_4_gram18_run0_eq

private def box27034_4_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram18_run0 0 0 4 6 (-135236266643703) false).map Grid.toRows)
private def box27034_4_gram18_left : Option (Grid 12) := box27034_4_gram18_leftRows.map Grid.ofRows
private theorem box27034_4_gram18_left_eq : splitChild? row27034Orientation.signs box27034_4_gram18_run0 0 0 4 6 (-135236266643703) false = box27034_4_gram18_left := by decide +kernel

private def box27034_4_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram18_run0 0 0 4 6 (-135236266643703) true).map Grid.toRows)
private def box27034_4_gram18_right : Option (Grid 12) := box27034_4_gram18_rightRows.map Grid.ofRows
private theorem box27034_4_gram18_right_eq : splitChild? row27034Orientation.signs box27034_4_gram18_run0 0 0 4 6 (-135236266643703) true = box27034_4_gram18_right := by decide +kernel

private def box27034_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram18_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_4_gram19_run0 : Option (Grid 12) := box27034_4_gram19_run0Rows.map Grid.ofRows
private theorem box27034_4_gram19_run0_eq : (box27034_4_gram18_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_4_gram19_run0 := by decide +kernel

private theorem box27034_4_gram19_run : box27034_4_gram18_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_4_gram19_run0 :=
  box27034_4_gram19_run0_eq

def box27034_4_gram19 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_4_gram19_checked : box27034_4_gram19.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram18_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram19_run (by decide +kernel)

private def box27034_4_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram18_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_4_gram20_run0 : Option (Grid 12) := box27034_4_gram20_run0Rows.map Grid.ofRows
private theorem box27034_4_gram20_run0_eq : (box27034_4_gram18_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_4_gram20_run0 := by decide +kernel

private theorem box27034_4_gram20_run : box27034_4_gram18_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_4_gram20_run0 :=
  box27034_4_gram20_run0_eq

def box27034_4_gram20 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_4_gram20_checked : box27034_4_gram20.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram18_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram20_run (by decide +kernel)

def box27034_4_gram18 : Tree 12 := .split 1 0xb260 4 6 (-135236266643703) box27034_4_gram19 box27034_4_gram20
private theorem box27034_4_gram18_checked : box27034_4_gram18.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram16_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram18_run box27034_4_gram18_left_eq box27034_4_gram18_right_eq box27034_4_gram19_checked box27034_4_gram20_checked

def box27034_4_gram16 : Tree 12 := .split 4 0x9043936463406310 0 11 (-55614271545131) box27034_4_gram17 box27034_4_gram18
private theorem box27034_4_gram16_checked : box27034_4_gram16.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram14_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram16_run box27034_4_gram16_left_eq box27034_4_gram16_right_eq box27034_4_gram17_checked box27034_4_gram18_checked

def box27034_4_gram14 : Tree 12 := .split 0 0x0 0 6 (51931836854992) box27034_4_gram15 box27034_4_gram16
private theorem box27034_4_gram14_checked : box27034_4_gram14.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram14_run box27034_4_gram14_left_eq box27034_4_gram14_right_eq box27034_4_gram15_checked box27034_4_gram16_checked

def box27034_4_gram10 : Tree 12 := .split 2 0x61b0b410 4 6 (-158702531986861) box27034_4_gram11 box27034_4_gram14
private theorem box27034_4_gram10_checked : box27034_4_gram10.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram10_run box27034_4_gram10_left_eq box27034_4_gram10_right_eq box27034_4_gram11_checked box27034_4_gram14_checked

private def box27034_4_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram9_right.bind (run row27034Orientation.signs 2 0x61b0b410))).map Grid.toRows)
private def box27034_4_gram21_run0 : Option (Grid 12) := box27034_4_gram21_run0Rows.map Grid.ofRows
private theorem box27034_4_gram21_run0_eq : (box27034_4_gram9_right.bind (run row27034Orientation.signs 2 0x61b0b410)) = box27034_4_gram21_run0 := by decide +kernel

private theorem box27034_4_gram21_run : box27034_4_gram9_right.bind (run row27034Orientation.signs 2 0x61b0b410) = box27034_4_gram21_run0 :=
  box27034_4_gram21_run0_eq

private def box27034_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram21_run0 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box27034_4_gram21_left : Option (Grid 12) := box27034_4_gram21_leftRows.map Grid.ofRows
private theorem box27034_4_gram21_left_eq : splitChild? row27034Orientation.signs box27034_4_gram21_run0 0 0 4 6 (-158702531986861) false = box27034_4_gram21_left := by decide +kernel

private def box27034_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram21_run0 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box27034_4_gram21_right : Option (Grid 12) := box27034_4_gram21_rightRows.map Grid.ofRows
private theorem box27034_4_gram21_right_eq : splitChild? row27034Orientation.signs box27034_4_gram21_run0 0 0 4 6 (-158702531986861) true = box27034_4_gram21_right := by decide +kernel

private def box27034_4_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram21_left.bind (run row27034Orientation.signs 2 0xb496b460))).map Grid.toRows)
private def box27034_4_gram22_run0 : Option (Grid 12) := box27034_4_gram22_run0Rows.map Grid.ofRows
private theorem box27034_4_gram22_run0_eq : (box27034_4_gram21_left.bind (run row27034Orientation.signs 2 0xb496b460)) = box27034_4_gram22_run0 := by decide +kernel

private theorem box27034_4_gram22_run : box27034_4_gram21_left.bind (run row27034Orientation.signs 2 0xb496b460) = box27034_4_gram22_run0 :=
  box27034_4_gram22_run0_eq

private def box27034_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram22_run0 0 0 0 6 (51931836854992) false).map Grid.toRows)
private def box27034_4_gram22_left : Option (Grid 12) := box27034_4_gram22_leftRows.map Grid.ofRows
private theorem box27034_4_gram22_left_eq : splitChild? row27034Orientation.signs box27034_4_gram22_run0 0 0 0 6 (51931836854992) false = box27034_4_gram22_left := by decide +kernel

private def box27034_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram22_run0 0 0 0 6 (51931836854992) true).map Grid.toRows)
private def box27034_4_gram22_right : Option (Grid 12) := box27034_4_gram22_rightRows.map Grid.ofRows
private theorem box27034_4_gram22_right_eq : splitChild? row27034Orientation.signs box27034_4_gram22_run0 0 0 0 6 (51931836854992) true = box27034_4_gram22_right := by decide +kernel

private def box27034_4_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram22_left.bind (run row27034Orientation.signs 12 0xb09690b4b964904364b0b94090b6b496936464b0b4606310))).map Grid.toRows)
private def box27034_4_gram23_run0 : Option (Grid 12) := box27034_4_gram23_run0Rows.map Grid.ofRows
private theorem box27034_4_gram23_run0_eq : (box27034_4_gram22_left.bind (run row27034Orientation.signs 12 0xb09690b4b964904364b0b94090b6b496936464b0b4606310)) = box27034_4_gram23_run0 := by decide +kernel

private theorem box27034_4_gram23_run : box27034_4_gram22_left.bind (run row27034Orientation.signs 12 0xb09690b4b964904364b0b94090b6b496936464b0b4606310) = box27034_4_gram23_run0 :=
  box27034_4_gram23_run0_eq

def box27034_4_gram23 : Tree 12 := .close 12 0xb09690b4b964904364b0b94090b6b496936464b0b4606310
private theorem box27034_4_gram23_checked : box27034_4_gram23.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram22_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram23_run (by decide +kernel)

private def box27034_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram22_right.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_4_gram24_run0 : Option (Grid 12) := box27034_4_gram24_run0Rows.map Grid.ofRows
private theorem box27034_4_gram24_run0_eq : (box27034_4_gram22_right.bind (run row27034Orientation.signs 1 0x6140)) = box27034_4_gram24_run0 := by decide +kernel

private theorem box27034_4_gram24_run : box27034_4_gram22_right.bind (run row27034Orientation.signs 1 0x6140) = box27034_4_gram24_run0 :=
  box27034_4_gram24_run0_eq

private def box27034_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram24_run0 0 0 0 11 (-8114392596348) false).map Grid.toRows)
private def box27034_4_gram24_left : Option (Grid 12) := box27034_4_gram24_leftRows.map Grid.ofRows
private theorem box27034_4_gram24_left_eq : splitChild? row27034Orientation.signs box27034_4_gram24_run0 0 0 0 11 (-8114392596348) false = box27034_4_gram24_left := by decide +kernel

private def box27034_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram24_run0 0 0 0 11 (-8114392596348) true).map Grid.toRows)
private def box27034_4_gram24_right : Option (Grid 12) := box27034_4_gram24_rightRows.map Grid.ofRows
private theorem box27034_4_gram24_right_eq : splitChild? row27034Orientation.signs box27034_4_gram24_run0 0 0 0 11 (-8114392596348) true = box27034_4_gram24_right := by decide +kernel

private def box27034_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram24_left.bind (run row27034Orientation.signs 6 0x904393646340631061b0b260))).map Grid.toRows)
private def box27034_4_gram25_run0 : Option (Grid 12) := box27034_4_gram25_run0Rows.map Grid.ofRows
private theorem box27034_4_gram25_run0_eq : (box27034_4_gram24_left.bind (run row27034Orientation.signs 6 0x904393646340631061b0b260)) = box27034_4_gram25_run0 := by decide +kernel

private theorem box27034_4_gram25_run : box27034_4_gram24_left.bind (run row27034Orientation.signs 6 0x904393646340631061b0b260) = box27034_4_gram25_run0 :=
  box27034_4_gram25_run0_eq

private def box27034_4_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram25_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box27034_4_gram25_left : Option (Grid 12) := box27034_4_gram25_leftRows.map Grid.ofRows
private theorem box27034_4_gram25_left_eq : splitChild? row27034Orientation.signs box27034_4_gram25_run0 0 0 4 6 (-182168797330019) false = box27034_4_gram25_left := by decide +kernel

private def box27034_4_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram25_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box27034_4_gram25_right : Option (Grid 12) := box27034_4_gram25_rightRows.map Grid.ofRows
private theorem box27034_4_gram25_right_eq : splitChild? row27034Orientation.signs box27034_4_gram25_run0 0 0 4 6 (-182168797330019) true = box27034_4_gram25_right := by decide +kernel

private def box27034_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram25_left.bind (run row27034Orientation.signs 6 0x9064906292b0b96090b4b964))).map Grid.toRows)
private def box27034_4_gram26_run0 : Option (Grid 12) := box27034_4_gram26_run0Rows.map Grid.ofRows
private theorem box27034_4_gram26_run0_eq : (box27034_4_gram25_left.bind (run row27034Orientation.signs 6 0x9064906292b0b96090b4b964)) = box27034_4_gram26_run0 := by decide +kernel

private theorem box27034_4_gram26_run : box27034_4_gram25_left.bind (run row27034Orientation.signs 6 0x9064906292b0b96090b4b964) = box27034_4_gram26_run0 :=
  box27034_4_gram26_run0_eq

def box27034_4_gram26 : Tree 12 := .close 6 0x9064906292b0b96090b4b964
private theorem box27034_4_gram26_checked : box27034_4_gram26.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram25_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram26_run (by decide +kernel)

private def box27034_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram25_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460))).map Grid.toRows)
private def box27034_4_gram27_run0 : Option (Grid 12) := box27034_4_gram27_run0Rows.map Grid.ofRows
private theorem box27034_4_gram27_run0_eq : (box27034_4_gram25_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460)) = box27034_4_gram27_run0 := by decide +kernel

private theorem box27034_4_gram27_run : box27034_4_gram25_right.bind (run row27034Orientation.signs 5 0xb92092b690b4b964b460) = box27034_4_gram27_run0 :=
  box27034_4_gram27_run0_eq

def box27034_4_gram27 : Tree 12 := .close 5 0xb92092b690b4b964b460
private theorem box27034_4_gram27_checked : box27034_4_gram27.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram25_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram27_run (by decide +kernel)

def box27034_4_gram25 : Tree 12 := .split 6 0x904393646340631061b0b260 4 6 (-182168797330019) box27034_4_gram26 box27034_4_gram27
private theorem box27034_4_gram25_checked : box27034_4_gram25.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram24_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram25_run box27034_4_gram25_left_eq box27034_4_gram25_right_eq box27034_4_gram26_checked box27034_4_gram27_checked

private def box27034_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram24_right.bind (run row27034Orientation.signs 7 0x904393646340631061b0b140b460))).map Grid.toRows)
private def box27034_4_gram28_run0 : Option (Grid 12) := box27034_4_gram28_run0Rows.map Grid.ofRows
private theorem box27034_4_gram28_run0_eq : (box27034_4_gram24_right.bind (run row27034Orientation.signs 7 0x904393646340631061b0b140b460)) = box27034_4_gram28_run0 := by decide +kernel

private theorem box27034_4_gram28_run : box27034_4_gram24_right.bind (run row27034Orientation.signs 7 0x904393646340631061b0b140b460) = box27034_4_gram28_run0 :=
  box27034_4_gram28_run0_eq

private def box27034_4_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram28_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box27034_4_gram28_left : Option (Grid 12) := box27034_4_gram28_leftRows.map Grid.ofRows
private theorem box27034_4_gram28_left_eq : splitChild? row27034Orientation.signs box27034_4_gram28_run0 0 0 4 6 (-182168797330019) false = box27034_4_gram28_left := by decide +kernel

private def box27034_4_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram28_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box27034_4_gram28_right : Option (Grid 12) := box27034_4_gram28_rightRows.map Grid.ofRows
private theorem box27034_4_gram28_right_eq : splitChild? row27034Orientation.signs box27034_4_gram28_run0 0 0 4 6 (-182168797330019) true = box27034_4_gram28_right := by decide +kernel

private def box27034_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram28_left.bind (run row27034Orientation.signs 3 0x964090b4b964))).map Grid.toRows)
private def box27034_4_gram29_run0 : Option (Grid 12) := box27034_4_gram29_run0Rows.map Grid.ofRows
private theorem box27034_4_gram29_run0_eq : (box27034_4_gram28_left.bind (run row27034Orientation.signs 3 0x964090b4b964)) = box27034_4_gram29_run0 := by decide +kernel

private theorem box27034_4_gram29_run : box27034_4_gram28_left.bind (run row27034Orientation.signs 3 0x964090b4b964) = box27034_4_gram29_run0 :=
  box27034_4_gram29_run0_eq

def box27034_4_gram29 : Tree 12 := .close 3 0x964090b4b964
private theorem box27034_4_gram29_checked : box27034_4_gram29.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram28_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram29_run (by decide +kernel)

private def box27034_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram28_right.bind (run row27034Orientation.signs 3 0xb094b964b460))).map Grid.toRows)
private def box27034_4_gram30_run0 : Option (Grid 12) := box27034_4_gram30_run0Rows.map Grid.ofRows
private theorem box27034_4_gram30_run0_eq : (box27034_4_gram28_right.bind (run row27034Orientation.signs 3 0xb094b964b460)) = box27034_4_gram30_run0 := by decide +kernel

private theorem box27034_4_gram30_run : box27034_4_gram28_right.bind (run row27034Orientation.signs 3 0xb094b964b460) = box27034_4_gram30_run0 :=
  box27034_4_gram30_run0_eq

def box27034_4_gram30 : Tree 12 := .close 3 0xb094b964b460
private theorem box27034_4_gram30_checked : box27034_4_gram30.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram28_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram30_run (by decide +kernel)

def box27034_4_gram28 : Tree 12 := .split 7 0x904393646340631061b0b140b460 4 6 (-182168797330019) box27034_4_gram29 box27034_4_gram30
private theorem box27034_4_gram28_checked : box27034_4_gram28.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram24_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram28_run box27034_4_gram28_left_eq box27034_4_gram28_right_eq box27034_4_gram29_checked box27034_4_gram30_checked

def box27034_4_gram24 : Tree 12 := .split 1 0x6140 0 11 (-8114392596348) box27034_4_gram25 box27034_4_gram28
private theorem box27034_4_gram24_checked : box27034_4_gram24.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram22_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram24_run box27034_4_gram24_left_eq box27034_4_gram24_right_eq box27034_4_gram25_checked box27034_4_gram28_checked

def box27034_4_gram22 : Tree 12 := .split 2 0xb496b460 0 6 (51931836854992) box27034_4_gram23 box27034_4_gram24
private theorem box27034_4_gram22_checked : box27034_4_gram22.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram22_run box27034_4_gram22_left_eq box27034_4_gram22_right_eq box27034_4_gram23_checked box27034_4_gram24_checked

private def box27034_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram21_right.bind (run row27034Orientation.signs 8 0x504154b0504154b050b161b0b140b460))).map Grid.toRows)
private def box27034_4_gram31_run0 : Option (Grid 12) := box27034_4_gram31_run0Rows.map Grid.ofRows
private theorem box27034_4_gram31_run0_eq : (box27034_4_gram21_right.bind (run row27034Orientation.signs 8 0x504154b0504154b050b161b0b140b460)) = box27034_4_gram31_run0 := by decide +kernel

private theorem box27034_4_gram31_run : box27034_4_gram21_right.bind (run row27034Orientation.signs 8 0x504154b0504154b050b161b0b140b460) = box27034_4_gram31_run0 :=
  box27034_4_gram31_run0_eq

private def box27034_4_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram31_run0 0 0 0 6 (51931836854992) false).map Grid.toRows)
private def box27034_4_gram31_left : Option (Grid 12) := box27034_4_gram31_leftRows.map Grid.ofRows
private theorem box27034_4_gram31_left_eq : splitChild? row27034Orientation.signs box27034_4_gram31_run0 0 0 0 6 (51931836854992) false = box27034_4_gram31_left := by decide +kernel

private def box27034_4_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram31_run0 0 0 0 6 (51931836854992) true).map Grid.toRows)
private def box27034_4_gram31_right : Option (Grid 12) := box27034_4_gram31_rightRows.map Grid.ofRows
private theorem box27034_4_gram31_right_eq : splitChild? row27034Orientation.signs box27034_4_gram31_run0 0 0 0 6 (51931836854992) true = box27034_4_gram31_right := by decide +kernel

private def box27034_4_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram31_left.bind (run row27034Orientation.signs 11 0xb09690b4b964b460b94064b990b6b496b96464b0b460))).map Grid.toRows)
private def box27034_4_gram32_run0 : Option (Grid 12) := box27034_4_gram32_run0Rows.map Grid.ofRows
private theorem box27034_4_gram32_run0_eq : (box27034_4_gram31_left.bind (run row27034Orientation.signs 11 0xb09690b4b964b460b94064b990b6b496b96464b0b460)) = box27034_4_gram32_run0 := by decide +kernel

private theorem box27034_4_gram32_run : box27034_4_gram31_left.bind (run row27034Orientation.signs 11 0xb09690b4b964b460b94064b990b6b496b96464b0b460) = box27034_4_gram32_run0 :=
  box27034_4_gram32_run0_eq

def box27034_4_gram32 : Tree 12 := .close 11 0xb09690b4b964b460b94064b990b6b496b96464b0b460
private theorem box27034_4_gram32_checked : box27034_4_gram32.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram31_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram32_run (by decide +kernel)

private def box27034_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram31_right.bind (run row27034Orientation.signs 23 0x504165b054b0504154b052b0504154b0504154b0504154b0504154b09043504154b09364504154b0b26063406310))).map Grid.toRows)
private def box27034_4_gram33_run0 : Option (Grid 12) := box27034_4_gram33_run0Rows.map Grid.ofRows
private theorem box27034_4_gram33_run0_eq : (box27034_4_gram31_right.bind (run row27034Orientation.signs 23 0x504165b054b0504154b052b0504154b0504154b0504154b0504154b09043504154b09364504154b0b26063406310)) = box27034_4_gram33_run0 := by decide +kernel

private theorem box27034_4_gram33_run : box27034_4_gram31_right.bind (run row27034Orientation.signs 23 0x504165b054b0504154b052b0504154b0504154b0504154b0504154b09043504154b09364504154b0b26063406310) = box27034_4_gram33_run0 :=
  box27034_4_gram33_run0_eq

private def box27034_4_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram33_run0 0 0 0 11 (-8114392596348) false).map Grid.toRows)
private def box27034_4_gram33_left : Option (Grid 12) := box27034_4_gram33_leftRows.map Grid.ofRows
private theorem box27034_4_gram33_left_eq : splitChild? row27034Orientation.signs box27034_4_gram33_run0 0 0 0 11 (-8114392596348) false = box27034_4_gram33_left := by decide +kernel

private def box27034_4_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram33_run0 0 0 0 11 (-8114392596348) true).map Grid.toRows)
private def box27034_4_gram33_right : Option (Grid 12) := box27034_4_gram33_rightRows.map Grid.ofRows
private theorem box27034_4_gram33_right_eq : splitChild? row27034Orientation.signs box27034_4_gram33_run0 0 0 0 11 (-8114392596348) true = box27034_4_gram33_right := by decide +kernel

private def box27034_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram33_left.bind (run row27034Orientation.signs 30 0x9064905490629532526195415341504165b054b052b021b0b460b24032406140213064204296925395415341504154b052b042b032b0b2605260b340))).map Grid.toRows)
private def box27034_4_gram34_run0 : Option (Grid 12) := box27034_4_gram34_run0Rows.map Grid.ofRows
private theorem box27034_4_gram34_run0_eq : (box27034_4_gram33_left.bind (run row27034Orientation.signs 30 0x9064905490629532526195415341504165b054b052b021b0b460b24032406140213064204296925395415341504154b052b042b032b0b2605260b340)) = box27034_4_gram34_run0 := by decide +kernel

private theorem box27034_4_gram34_run : box27034_4_gram33_left.bind (run row27034Orientation.signs 30 0x9064905490629532526195415341504165b054b052b021b0b460b24032406140213064204296925395415341504154b052b042b032b0b2605260b340) = box27034_4_gram34_run0 :=
  box27034_4_gram34_run0_eq

def box27034_4_gram34 : Tree 12 := .close 30 0x9064905490629532526195415341504165b054b052b021b0b460b24032406140213064204296925395415341504154b052b042b032b0b2605260b340
private theorem box27034_4_gram34_checked : box27034_4_gram34.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram33_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram34_run (by decide +kernel)

private def box27034_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram33_right.bind (run row27034Orientation.signs 9 0x642042969253954152b042b032b0b260b340))).map Grid.toRows)
private def box27034_4_gram35_run0 : Option (Grid 12) := box27034_4_gram35_run0Rows.map Grid.ofRows
private theorem box27034_4_gram35_run0_eq : (box27034_4_gram33_right.bind (run row27034Orientation.signs 9 0x642042969253954152b042b032b0b260b340)) = box27034_4_gram35_run0 := by decide +kernel

private theorem box27034_4_gram35_run : box27034_4_gram33_right.bind (run row27034Orientation.signs 9 0x642042969253954152b042b032b0b260b340) = box27034_4_gram35_run0 :=
  box27034_4_gram35_run0_eq

def box27034_4_gram35 : Tree 12 := .close 9 0x642042969253954152b042b032b0b260b340
private theorem box27034_4_gram35_checked : box27034_4_gram35.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram33_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram35_run (by decide +kernel)

def box27034_4_gram33 : Tree 12 := .split 23 0x504165b054b0504154b052b0504154b0504154b0504154b0504154b09043504154b09364504154b0b26063406310 0 11 (-8114392596348) box27034_4_gram34 box27034_4_gram35
private theorem box27034_4_gram33_checked : box27034_4_gram33.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram31_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram33_run box27034_4_gram33_left_eq box27034_4_gram33_right_eq box27034_4_gram34_checked box27034_4_gram35_checked

def box27034_4_gram31 : Tree 12 := .split 8 0x504154b0504154b050b161b0b140b460 0 6 (51931836854992) box27034_4_gram32 box27034_4_gram33
private theorem box27034_4_gram31_checked : box27034_4_gram31.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram21_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram31_run box27034_4_gram31_left_eq box27034_4_gram31_right_eq box27034_4_gram32_checked box27034_4_gram33_checked

def box27034_4_gram21 : Tree 12 := .split 2 0x61b0b410 4 6 (-158702531986861) box27034_4_gram22 box27034_4_gram31
private theorem box27034_4_gram21_checked : box27034_4_gram21.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram9_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram21_run box27034_4_gram21_left_eq box27034_4_gram21_right_eq box27034_4_gram22_checked box27034_4_gram31_checked

def box27034_4_gram9 : Tree 12 := .split 2 0x90626140 0 11 (-31864332070739) box27034_4_gram10 box27034_4_gram21
private theorem box27034_4_gram9_checked : box27034_4_gram9.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram8_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram9_run box27034_4_gram9_left_eq box27034_4_gram9_right_eq box27034_4_gram10_checked box27034_4_gram21_checked

private theorem box27034_4_gram36_run : box27034_4_gram8_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram8_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram8_right

private def box27034_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram8_right 0 0 0 11 (-31864332070739) false).map Grid.toRows)
private def box27034_4_gram36_left : Option (Grid 12) := box27034_4_gram36_leftRows.map Grid.ofRows
private theorem box27034_4_gram36_left_eq : splitChild? row27034Orientation.signs box27034_4_gram8_right 0 0 0 11 (-31864332070739) false = box27034_4_gram36_left := by decide +kernel

private def box27034_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram8_right 0 0 0 11 (-31864332070739) true).map Grid.toRows)
private def box27034_4_gram36_right : Option (Grid 12) := box27034_4_gram36_rightRows.map Grid.ofRows
private theorem box27034_4_gram36_right_eq : splitChild? row27034Orientation.signs box27034_4_gram8_right 0 0 0 11 (-31864332070739) true = box27034_4_gram36_right := by decide +kernel

private def box27034_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram36_left.bind (run row27034Orientation.signs 5 0xb46060b261b0b410b210))).map Grid.toRows)
private def box27034_4_gram37_run0 : Option (Grid 12) := box27034_4_gram37_run0Rows.map Grid.ofRows
private theorem box27034_4_gram37_run0_eq : (box27034_4_gram36_left.bind (run row27034Orientation.signs 5 0xb46060b261b0b410b210)) = box27034_4_gram37_run0 := by decide +kernel

private theorem box27034_4_gram37_run : box27034_4_gram36_left.bind (run row27034Orientation.signs 5 0xb46060b261b0b410b210) = box27034_4_gram37_run0 :=
  box27034_4_gram37_run0_eq

private def box27034_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram37_run0 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box27034_4_gram37_left : Option (Grid 12) := box27034_4_gram37_leftRows.map Grid.ofRows
private theorem box27034_4_gram37_left_eq : splitChild? row27034Orientation.signs box27034_4_gram37_run0 0 0 4 6 (-158702531986861) false = box27034_4_gram37_left := by decide +kernel

private def box27034_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram37_run0 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box27034_4_gram37_right : Option (Grid 12) := box27034_4_gram37_rightRows.map Grid.ofRows
private theorem box27034_4_gram37_right_eq : splitChild? row27034Orientation.signs box27034_4_gram37_run0 0 0 4 6 (-158702531986861) true = box27034_4_gram37_right := by decide +kernel

private def box27034_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram37_left.bind (run row27034Orientation.signs 16 0xb496b94090b4906292b6b2612160614060b2b2612160b140614090b6b964b460))).map Grid.toRows)
private def box27034_4_gram38_run0 : Option (Grid 12) := box27034_4_gram38_run0Rows.map Grid.ofRows
private theorem box27034_4_gram38_run0_eq : (box27034_4_gram37_left.bind (run row27034Orientation.signs 16 0xb496b94090b4906292b6b2612160614060b2b2612160b140614090b6b964b460)) = box27034_4_gram38_run0 := by decide +kernel

private theorem box27034_4_gram38_run : box27034_4_gram37_left.bind (run row27034Orientation.signs 16 0xb496b94090b4906292b6b2612160614060b2b2612160b140614090b6b964b460) = box27034_4_gram38_run0 :=
  box27034_4_gram38_run0_eq

def box27034_4_gram38 : Tree 12 := .close 16 0xb496b94090b4906292b6b2612160614060b2b2612160b140614090b6b964b460
private theorem box27034_4_gram38_checked : box27034_4_gram38.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram37_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram38_run (by decide +kernel)

private def box27034_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram37_right.bind (run row27034Orientation.signs 2 0x90b6b964))).map Grid.toRows)
private def box27034_4_gram39_run0 : Option (Grid 12) := box27034_4_gram39_run0Rows.map Grid.ofRows
private theorem box27034_4_gram39_run0_eq : (box27034_4_gram37_right.bind (run row27034Orientation.signs 2 0x90b6b964)) = box27034_4_gram39_run0 := by decide +kernel

private theorem box27034_4_gram39_run : box27034_4_gram37_right.bind (run row27034Orientation.signs 2 0x90b6b964) = box27034_4_gram39_run0 :=
  box27034_4_gram39_run0_eq

private def box27034_4_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram39_run0 0 0 0 11 (-55614271545131) false).map Grid.toRows)
private def box27034_4_gram39_left : Option (Grid 12) := box27034_4_gram39_leftRows.map Grid.ofRows
private theorem box27034_4_gram39_left_eq : splitChild? row27034Orientation.signs box27034_4_gram39_run0 0 0 0 11 (-55614271545131) false = box27034_4_gram39_left := by decide +kernel

private def box27034_4_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram39_run0 0 0 0 11 (-55614271545131) true).map Grid.toRows)
private def box27034_4_gram39_right : Option (Grid 12) := box27034_4_gram39_rightRows.map Grid.ofRows
private theorem box27034_4_gram39_right_eq : splitChild? row27034Orientation.signs box27034_4_gram39_run0 0 0 0 11 (-55614271545131) true = box27034_4_gram39_right := by decide +kernel

private def box27034_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram39_left.bind (run row27034Orientation.signs 8 0x804384b080b484b3b460b340b410b310))).map Grid.toRows)
private def box27034_4_gram40_run0 : Option (Grid 12) := box27034_4_gram40_run0Rows.map Grid.ofRows
private theorem box27034_4_gram40_run0_eq : (box27034_4_gram39_left.bind (run row27034Orientation.signs 8 0x804384b080b484b3b460b340b410b310)) = box27034_4_gram40_run0 := by decide +kernel

private theorem box27034_4_gram40_run : box27034_4_gram39_left.bind (run row27034Orientation.signs 8 0x804384b080b484b3b460b340b410b310) = box27034_4_gram40_run0 :=
  box27034_4_gram40_run0_eq

def box27034_4_gram40 : Tree 12 := .close 8 0x804384b080b484b3b460b340b410b310
private theorem box27034_4_gram40_checked : box27034_4_gram40.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram39_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram40_run (by decide +kernel)

private def box27034_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram39_right.bind (run row27034Orientation.signs 6 0xb26060b2b26060b2b260b410))).map Grid.toRows)
private def box27034_4_gram41_run0 : Option (Grid 12) := box27034_4_gram41_run0Rows.map Grid.ofRows
private theorem box27034_4_gram41_run0_eq : (box27034_4_gram39_right.bind (run row27034Orientation.signs 6 0xb26060b2b26060b2b260b410)) = box27034_4_gram41_run0 := by decide +kernel

private theorem box27034_4_gram41_run : box27034_4_gram39_right.bind (run row27034Orientation.signs 6 0xb26060b2b26060b2b260b410) = box27034_4_gram41_run0 :=
  box27034_4_gram41_run0_eq

private def box27034_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram41_run0 0 0 4 6 (-135236266643703) false).map Grid.toRows)
private def box27034_4_gram41_left : Option (Grid 12) := box27034_4_gram41_leftRows.map Grid.ofRows
private theorem box27034_4_gram41_left_eq : splitChild? row27034Orientation.signs box27034_4_gram41_run0 0 0 4 6 (-135236266643703) false = box27034_4_gram41_left := by decide +kernel

private def box27034_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram41_run0 0 0 4 6 (-135236266643703) true).map Grid.toRows)
private def box27034_4_gram41_right : Option (Grid 12) := box27034_4_gram41_rightRows.map Grid.ofRows
private theorem box27034_4_gram41_right_eq : splitChild? row27034Orientation.signs box27034_4_gram41_run0 0 0 4 6 (-135236266643703) true = box27034_4_gram41_right := by decide +kernel

private def box27034_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram41_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_4_gram42_run0 : Option (Grid 12) := box27034_4_gram42_run0Rows.map Grid.ofRows
private theorem box27034_4_gram42_run0_eq : (box27034_4_gram41_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_4_gram42_run0 := by decide +kernel

private theorem box27034_4_gram42_run : box27034_4_gram41_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_4_gram42_run0 :=
  box27034_4_gram42_run0_eq

def box27034_4_gram42 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_4_gram42_checked : box27034_4_gram42.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram41_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram42_run (by decide +kernel)

private def box27034_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram41_right.bind (run row27034Orientation.signs 5 0xb0949064906292b6b964))).map Grid.toRows)
private def box27034_4_gram43_run0 : Option (Grid 12) := box27034_4_gram43_run0Rows.map Grid.ofRows
private theorem box27034_4_gram43_run0_eq : (box27034_4_gram41_right.bind (run row27034Orientation.signs 5 0xb0949064906292b6b964)) = box27034_4_gram43_run0 := by decide +kernel

private theorem box27034_4_gram43_run : box27034_4_gram41_right.bind (run row27034Orientation.signs 5 0xb0949064906292b6b964) = box27034_4_gram43_run0 :=
  box27034_4_gram43_run0_eq

def box27034_4_gram43 : Tree 12 := .close 5 0xb0949064906292b6b964
private theorem box27034_4_gram43_checked : box27034_4_gram43.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram41_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram43_run (by decide +kernel)

def box27034_4_gram41 : Tree 12 := .split 6 0xb26060b2b26060b2b260b410 4 6 (-135236266643703) box27034_4_gram42 box27034_4_gram43
private theorem box27034_4_gram41_checked : box27034_4_gram41.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram39_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram41_run box27034_4_gram41_left_eq box27034_4_gram41_right_eq box27034_4_gram42_checked box27034_4_gram43_checked

def box27034_4_gram39 : Tree 12 := .split 2 0x90b6b964 0 11 (-55614271545131) box27034_4_gram40 box27034_4_gram41
private theorem box27034_4_gram39_checked : box27034_4_gram39.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram37_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram39_run box27034_4_gram39_left_eq box27034_4_gram39_right_eq box27034_4_gram40_checked box27034_4_gram41_checked

def box27034_4_gram37 : Tree 12 := .split 5 0xb46060b261b0b410b210 4 6 (-158702531986861) box27034_4_gram38 box27034_4_gram39
private theorem box27034_4_gram37_checked : box27034_4_gram37.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram36_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram37_run box27034_4_gram37_left_eq box27034_4_gram37_right_eq box27034_4_gram38_checked box27034_4_gram39_checked

private def box27034_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram36_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_4_gram44_run0 : Option (Grid 12) := box27034_4_gram44_run0Rows.map Grid.ofRows
private theorem box27034_4_gram44_run0_eq : (box27034_4_gram36_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_4_gram44_run0 := by decide +kernel

private theorem box27034_4_gram44_run : box27034_4_gram36_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_4_gram44_run0 :=
  box27034_4_gram44_run0_eq

private def box27034_4_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram44_run0 0 0 4 6 (-158702531986861) false).map Grid.toRows)
private def box27034_4_gram44_left : Option (Grid 12) := box27034_4_gram44_leftRows.map Grid.ofRows
private theorem box27034_4_gram44_left_eq : splitChild? row27034Orientation.signs box27034_4_gram44_run0 0 0 4 6 (-158702531986861) false = box27034_4_gram44_left := by decide +kernel

private def box27034_4_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram44_run0 0 0 4 6 (-158702531986861) true).map Grid.toRows)
private def box27034_4_gram44_right : Option (Grid 12) := box27034_4_gram44_rightRows.map Grid.ofRows
private theorem box27034_4_gram44_right_eq : splitChild? row27034Orientation.signs box27034_4_gram44_run0 0 0 4 6 (-158702531986861) true = box27034_4_gram44_right := by decide +kernel

private def box27034_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram44_left.bind (run row27034Orientation.signs 2 0xb4966394))).map Grid.toRows)
private def box27034_4_gram45_run0 : Option (Grid 12) := box27034_4_gram45_run0Rows.map Grid.ofRows
private theorem box27034_4_gram45_run0_eq : (box27034_4_gram44_left.bind (run row27034Orientation.signs 2 0xb4966394)) = box27034_4_gram45_run0 := by decide +kernel

private theorem box27034_4_gram45_run : box27034_4_gram44_left.bind (run row27034Orientation.signs 2 0xb4966394) = box27034_4_gram45_run0 :=
  box27034_4_gram45_run0_eq

private def box27034_4_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram45_run0 0 0 0 6 (119286636049816) false).map Grid.toRows)
private def box27034_4_gram45_left : Option (Grid 12) := box27034_4_gram45_leftRows.map Grid.ofRows
private theorem box27034_4_gram45_left_eq : splitChild? row27034Orientation.signs box27034_4_gram45_run0 0 0 0 6 (119286636049816) false = box27034_4_gram45_left := by decide +kernel

private def box27034_4_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram45_run0 0 0 0 6 (119286636049816) true).map Grid.toRows)
private def box27034_4_gram45_right : Option (Grid 12) := box27034_4_gram45_rightRows.map Grid.ofRows
private theorem box27034_4_gram45_right_eq : splitChild? row27034Orientation.signs box27034_4_gram45_run0 0 0 0 6 (119286636049816) true = box27034_4_gram45_right := by decide +kernel

private def box27034_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram45_left.bind (run row27034Orientation.signs 3 0x936490626340))).map Grid.toRows)
private def box27034_4_gram46_run0 : Option (Grid 12) := box27034_4_gram46_run0Rows.map Grid.ofRows
private theorem box27034_4_gram46_run0_eq : (box27034_4_gram45_left.bind (run row27034Orientation.signs 3 0x936490626340)) = box27034_4_gram46_run0 := by decide +kernel

private theorem box27034_4_gram46_run : box27034_4_gram45_left.bind (run row27034Orientation.signs 3 0x936490626340) = box27034_4_gram46_run0 :=
  box27034_4_gram46_run0_eq

private def box27034_4_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram46_run0 0 0 0 11 (-8114392596348) false).map Grid.toRows)
private def box27034_4_gram46_left : Option (Grid 12) := box27034_4_gram46_leftRows.map Grid.ofRows
private theorem box27034_4_gram46_left_eq : splitChild? row27034Orientation.signs box27034_4_gram46_run0 0 0 0 11 (-8114392596348) false = box27034_4_gram46_left := by decide +kernel

private def box27034_4_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram46_run0 0 0 0 11 (-8114392596348) true).map Grid.toRows)
private def box27034_4_gram46_right : Option (Grid 12) := box27034_4_gram46_rightRows.map Grid.ofRows
private theorem box27034_4_gram46_right_eq : splitChild? row27034Orientation.signs box27034_4_gram46_run0 0 0 0 11 (-8114392596348) true = box27034_4_gram46_right := by decide +kernel

private def box27034_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram46_left.bind (run row27034Orientation.signs 3 0x9043b260b410))).map Grid.toRows)
private def box27034_4_gram47_run0 : Option (Grid 12) := box27034_4_gram47_run0Rows.map Grid.ofRows
private theorem box27034_4_gram47_run0_eq : (box27034_4_gram46_left.bind (run row27034Orientation.signs 3 0x9043b260b410)) = box27034_4_gram47_run0 := by decide +kernel

private theorem box27034_4_gram47_run : box27034_4_gram46_left.bind (run row27034Orientation.signs 3 0x9043b260b410) = box27034_4_gram47_run0 :=
  box27034_4_gram47_run0_eq

private def box27034_4_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram47_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box27034_4_gram47_left : Option (Grid 12) := box27034_4_gram47_leftRows.map Grid.ofRows
private theorem box27034_4_gram47_left_eq : splitChild? row27034Orientation.signs box27034_4_gram47_run0 0 0 4 6 (-182168797330019) false = box27034_4_gram47_left := by decide +kernel

private def box27034_4_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram47_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box27034_4_gram47_right : Option (Grid 12) := box27034_4_gram47_rightRows.map Grid.ofRows
private theorem box27034_4_gram47_right_eq : splitChild? row27034Orientation.signs box27034_4_gram47_run0 0 0 4 6 (-182168797330019) true = box27034_4_gram47_right := by decide +kernel

private def box27034_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram47_left.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460))).map Grid.toRows)
private def box27034_4_gram48_run0 : Option (Grid 12) := box27034_4_gram48_run0Rows.map Grid.ofRows
private theorem box27034_4_gram48_run0_eq : (box27034_4_gram47_left.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460)) = box27034_4_gram48_run0 := by decide +kernel

private theorem box27034_4_gram48_run : box27034_4_gram47_left.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460) = box27034_4_gram48_run0 :=
  box27034_4_gram48_run0_eq

def box27034_4_gram48 : Tree 12 := .close 6 0xb960b92092b690b4b964b460
private theorem box27034_4_gram48_checked : box27034_4_gram48.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram47_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram48_run (by decide +kernel)

private def box27034_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram47_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964))).map Grid.toRows)
private def box27034_4_gram49_run0 : Option (Grid 12) := box27034_4_gram49_run0Rows.map Grid.ofRows
private theorem box27034_4_gram49_run0_eq : (box27034_4_gram47_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964)) = box27034_4_gram49_run0 := by decide +kernel

private theorem box27034_4_gram49_run : box27034_4_gram47_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964) = box27034_4_gram49_run0 :=
  box27034_4_gram49_run0_eq

def box27034_4_gram49 : Tree 12 := .close 5 0x906292b092b690b4b964
private theorem box27034_4_gram49_checked : box27034_4_gram49.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram47_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram49_run (by decide +kernel)

def box27034_4_gram47 : Tree 12 := .split 3 0x9043b260b410 4 6 (-182168797330019) box27034_4_gram48 box27034_4_gram49
private theorem box27034_4_gram47_checked : box27034_4_gram47.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram46_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram47_run box27034_4_gram47_left_eq box27034_4_gram47_right_eq box27034_4_gram48_checked box27034_4_gram49_checked

private def box27034_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram46_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_4_gram50_run0 : Option (Grid 12) := box27034_4_gram50_run0Rows.map Grid.ofRows
private theorem box27034_4_gram50_run0_eq : (box27034_4_gram46_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_4_gram50_run0 := by decide +kernel

private theorem box27034_4_gram50_run : box27034_4_gram46_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_4_gram50_run0 :=
  box27034_4_gram50_run0_eq

private def box27034_4_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram50_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box27034_4_gram50_left : Option (Grid 12) := box27034_4_gram50_leftRows.map Grid.ofRows
private theorem box27034_4_gram50_left_eq : splitChild? row27034Orientation.signs box27034_4_gram50_run0 0 0 4 6 (-182168797330019) false = box27034_4_gram50_left := by decide +kernel

private def box27034_4_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram50_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box27034_4_gram50_right : Option (Grid 12) := box27034_4_gram50_rightRows.map Grid.ofRows
private theorem box27034_4_gram50_right_eq : splitChild? row27034Orientation.signs box27034_4_gram50_run0 0 0 4 6 (-182168797330019) true = box27034_4_gram50_right := by decide +kernel

private def box27034_4_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram50_left.bind (run row27034Orientation.signs 8 0xb094b964906292b690b6b496b964b460))).map Grid.toRows)
private def box27034_4_gram51_run0 : Option (Grid 12) := box27034_4_gram51_run0Rows.map Grid.ofRows
private theorem box27034_4_gram51_run0_eq : (box27034_4_gram50_left.bind (run row27034Orientation.signs 8 0xb094b964906292b690b6b496b964b460)) = box27034_4_gram51_run0 := by decide +kernel

private theorem box27034_4_gram51_run : box27034_4_gram50_left.bind (run row27034Orientation.signs 8 0xb094b964906292b690b6b496b964b460) = box27034_4_gram51_run0 :=
  box27034_4_gram51_run0_eq

def box27034_4_gram51 : Tree 12 := .close 8 0xb094b964906292b690b6b496b964b460
private theorem box27034_4_gram51_checked : box27034_4_gram51.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram50_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram51_run (by decide +kernel)

private def box27034_4_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram50_right.bind (run row27034Orientation.signs 8 0xb960b92092b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_4_gram52_run0 : Option (Grid 12) := box27034_4_gram52_run0Rows.map Grid.ofRows
private theorem box27034_4_gram52_run0_eq : (box27034_4_gram50_right.bind (run row27034Orientation.signs 8 0xb960b92092b690b4b9649063b4606340)) = box27034_4_gram52_run0 := by decide +kernel

private theorem box27034_4_gram52_run : box27034_4_gram50_right.bind (run row27034Orientation.signs 8 0xb960b92092b690b4b9649063b4606340) = box27034_4_gram52_run0 :=
  box27034_4_gram52_run0_eq

def box27034_4_gram52 : Tree 12 := .close 8 0xb960b92092b690b4b9649063b4606340
private theorem box27034_4_gram52_checked : box27034_4_gram52.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram50_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram52_run (by decide +kernel)

def box27034_4_gram50 : Tree 12 := .split 1 0xb260 4 6 (-182168797330019) box27034_4_gram51 box27034_4_gram52
private theorem box27034_4_gram50_checked : box27034_4_gram50.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram46_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram50_run box27034_4_gram50_left_eq box27034_4_gram50_right_eq box27034_4_gram51_checked box27034_4_gram52_checked

def box27034_4_gram46 : Tree 12 := .split 3 0x936490626340 0 11 (-8114392596348) box27034_4_gram47 box27034_4_gram50
private theorem box27034_4_gram46_checked : box27034_4_gram46.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram45_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram46_run box27034_4_gram46_left_eq box27034_4_gram46_right_eq box27034_4_gram47_checked box27034_4_gram50_checked

private def box27034_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram45_right.bind (run row27034Orientation.signs 2 0x60b29062))).map Grid.toRows)
private def box27034_4_gram53_run0 : Option (Grid 12) := box27034_4_gram53_run0Rows.map Grid.ofRows
private theorem box27034_4_gram53_run0_eq : (box27034_4_gram45_right.bind (run row27034Orientation.signs 2 0x60b29062)) = box27034_4_gram53_run0 := by decide +kernel

private theorem box27034_4_gram53_run : box27034_4_gram45_right.bind (run row27034Orientation.signs 2 0x60b29062) = box27034_4_gram53_run0 :=
  box27034_4_gram53_run0_eq

private def box27034_4_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram53_run0 0 0 0 11 (-8114392596348) false).map Grid.toRows)
private def box27034_4_gram53_left : Option (Grid 12) := box27034_4_gram53_leftRows.map Grid.ofRows
private theorem box27034_4_gram53_left_eq : splitChild? row27034Orientation.signs box27034_4_gram53_run0 0 0 0 11 (-8114392596348) false = box27034_4_gram53_left := by decide +kernel

private def box27034_4_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram53_run0 0 0 0 11 (-8114392596348) true).map Grid.toRows)
private def box27034_4_gram53_right : Option (Grid 12) := box27034_4_gram53_rightRows.map Grid.ofRows
private theorem box27034_4_gram53_right_eq : splitChild? row27034Orientation.signs box27034_4_gram53_run0 0 0 0 11 (-8114392596348) true = box27034_4_gram53_right := by decide +kernel

private def box27034_4_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram53_left.bind (run row27034Orientation.signs 8 0x906292b690b4b96460b2b460b260b410))).map Grid.toRows)
private def box27034_4_gram54_run0 : Option (Grid 12) := box27034_4_gram54_run0Rows.map Grid.ofRows
private theorem box27034_4_gram54_run0_eq : (box27034_4_gram53_left.bind (run row27034Orientation.signs 8 0x906292b690b4b96460b2b460b260b410)) = box27034_4_gram54_run0 := by decide +kernel

private theorem box27034_4_gram54_run : box27034_4_gram53_left.bind (run row27034Orientation.signs 8 0x906292b690b4b96460b2b460b260b410) = box27034_4_gram54_run0 :=
  box27034_4_gram54_run0_eq

def box27034_4_gram54 : Tree 12 := .close 8 0x906292b690b4b96460b2b460b260b410
private theorem box27034_4_gram54_checked : box27034_4_gram54.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram53_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram54_run (by decide +kernel)

private def box27034_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram53_right.bind (run row27034Orientation.signs 4 0x9062b460b26090b6))).map Grid.toRows)
private def box27034_4_gram55_run0 : Option (Grid 12) := box27034_4_gram55_run0Rows.map Grid.ofRows
private theorem box27034_4_gram55_run0_eq : (box27034_4_gram53_right.bind (run row27034Orientation.signs 4 0x9062b460b26090b6)) = box27034_4_gram55_run0 := by decide +kernel

private theorem box27034_4_gram55_run : box27034_4_gram53_right.bind (run row27034Orientation.signs 4 0x9062b460b26090b6) = box27034_4_gram55_run0 :=
  box27034_4_gram55_run0_eq

private def box27034_4_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram55_run0 0 0 4 6 (-182168797330019) false).map Grid.toRows)
private def box27034_4_gram55_left : Option (Grid 12) := box27034_4_gram55_leftRows.map Grid.ofRows
private theorem box27034_4_gram55_left_eq : splitChild? row27034Orientation.signs box27034_4_gram55_run0 0 0 4 6 (-182168797330019) false = box27034_4_gram55_left := by decide +kernel

private def box27034_4_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram55_run0 0 0 4 6 (-182168797330019) true).map Grid.toRows)
private def box27034_4_gram55_right : Option (Grid 12) := box27034_4_gram55_rightRows.map Grid.ofRows
private theorem box27034_4_gram55_right_eq : splitChild? row27034Orientation.signs box27034_4_gram55_run0 0 0 4 6 (-182168797330019) true = box27034_4_gram55_right := by decide +kernel

private def box27034_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram55_left.bind (run row27034Orientation.signs 5 0x906292b690b4b964b460))).map Grid.toRows)
private def box27034_4_gram56_run0 : Option (Grid 12) := box27034_4_gram56_run0Rows.map Grid.ofRows
private theorem box27034_4_gram56_run0_eq : (box27034_4_gram55_left.bind (run row27034Orientation.signs 5 0x906292b690b4b964b460)) = box27034_4_gram56_run0 := by decide +kernel

private theorem box27034_4_gram56_run : box27034_4_gram55_left.bind (run row27034Orientation.signs 5 0x906292b690b4b964b460) = box27034_4_gram56_run0 :=
  box27034_4_gram56_run0_eq

def box27034_4_gram56 : Tree 12 := .close 5 0x906292b690b4b964b460
private theorem box27034_4_gram56_checked : box27034_4_gram56.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram55_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram56_run (by decide +kernel)

private def box27034_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram55_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964))).map Grid.toRows)
private def box27034_4_gram57_run0 : Option (Grid 12) := box27034_4_gram57_run0Rows.map Grid.ofRows
private theorem box27034_4_gram57_run0_eq : (box27034_4_gram55_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964)) = box27034_4_gram57_run0 := by decide +kernel

private theorem box27034_4_gram57_run : box27034_4_gram55_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964) = box27034_4_gram57_run0 :=
  box27034_4_gram57_run0_eq

def box27034_4_gram57 : Tree 12 := .close 5 0x906292b092b690b4b964
private theorem box27034_4_gram57_checked : box27034_4_gram57.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram55_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram57_run (by decide +kernel)

def box27034_4_gram55 : Tree 12 := .split 4 0x9062b460b26090b6 4 6 (-182168797330019) box27034_4_gram56 box27034_4_gram57
private theorem box27034_4_gram55_checked : box27034_4_gram55.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram53_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram55_run box27034_4_gram55_left_eq box27034_4_gram55_right_eq box27034_4_gram56_checked box27034_4_gram57_checked

def box27034_4_gram53 : Tree 12 := .split 2 0x60b29062 0 11 (-8114392596348) box27034_4_gram54 box27034_4_gram55
private theorem box27034_4_gram53_checked : box27034_4_gram53.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram45_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram53_run box27034_4_gram53_left_eq box27034_4_gram53_right_eq box27034_4_gram54_checked box27034_4_gram55_checked

def box27034_4_gram45 : Tree 12 := .split 2 0xb4966394 0 6 (119286636049816) box27034_4_gram46 box27034_4_gram53
private theorem box27034_4_gram45_checked : box27034_4_gram45.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram44_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram45_run box27034_4_gram45_left_eq box27034_4_gram45_right_eq box27034_4_gram46_checked box27034_4_gram53_checked

private theorem box27034_4_gram58_run : box27034_4_gram44_right.bind (run row27034Orientation.signs 0 0x0) = box27034_4_gram44_right :=
  run_from_zero row27034Orientation.signs 0 box27034_4_gram44_right

private def box27034_4_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram44_right 0 0 0 6 (119286636049816) false).map Grid.toRows)
private def box27034_4_gram58_left : Option (Grid 12) := box27034_4_gram58_leftRows.map Grid.ofRows
private theorem box27034_4_gram58_left_eq : splitChild? row27034Orientation.signs box27034_4_gram44_right 0 0 0 6 (119286636049816) false = box27034_4_gram58_left := by decide +kernel

private def box27034_4_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram44_right 0 0 0 6 (119286636049816) true).map Grid.toRows)
private def box27034_4_gram58_right : Option (Grid 12) := box27034_4_gram58_rightRows.map Grid.ofRows
private theorem box27034_4_gram58_right_eq : splitChild? row27034Orientation.signs box27034_4_gram44_right 0 0 0 6 (119286636049816) true = box27034_4_gram58_right := by decide +kernel

private def box27034_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram58_left.bind (run row27034Orientation.signs 6 0x904393646340631061b06140))).map Grid.toRows)
private def box27034_4_gram59_run0 : Option (Grid 12) := box27034_4_gram59_run0Rows.map Grid.ofRows
private theorem box27034_4_gram59_run0_eq : (box27034_4_gram58_left.bind (run row27034Orientation.signs 6 0x904393646340631061b06140)) = box27034_4_gram59_run0 := by decide +kernel

private theorem box27034_4_gram59_run : box27034_4_gram58_left.bind (run row27034Orientation.signs 6 0x904393646340631061b06140) = box27034_4_gram59_run0 :=
  box27034_4_gram59_run0_eq

private def box27034_4_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram59_run0 0 0 0 11 (-8114392596348) false).map Grid.toRows)
private def box27034_4_gram59_left : Option (Grid 12) := box27034_4_gram59_leftRows.map Grid.ofRows
private theorem box27034_4_gram59_left_eq : splitChild? row27034Orientation.signs box27034_4_gram59_run0 0 0 0 11 (-8114392596348) false = box27034_4_gram59_left := by decide +kernel

private def box27034_4_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram59_run0 0 0 0 11 (-8114392596348) true).map Grid.toRows)
private def box27034_4_gram59_right : Option (Grid 12) := box27034_4_gram59_rightRows.map Grid.ofRows
private theorem box27034_4_gram59_right_eq : splitChild? row27034Orientation.signs box27034_4_gram59_run0 0 0 0 11 (-8114392596348) true = box27034_4_gram59_right := by decide +kernel

private def box27034_4_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram59_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_4_gram60_run0 : Option (Grid 12) := box27034_4_gram60_run0Rows.map Grid.ofRows
private theorem box27034_4_gram60_run0_eq : (box27034_4_gram59_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_4_gram60_run0 := by decide +kernel

private theorem box27034_4_gram60_run : box27034_4_gram59_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_4_gram60_run0 :=
  box27034_4_gram60_run0_eq

private def box27034_4_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram60_run0 0 0 4 6 (-135236266643703) false).map Grid.toRows)
private def box27034_4_gram60_left : Option (Grid 12) := box27034_4_gram60_leftRows.map Grid.ofRows
private theorem box27034_4_gram60_left_eq : splitChild? row27034Orientation.signs box27034_4_gram60_run0 0 0 4 6 (-135236266643703) false = box27034_4_gram60_left := by decide +kernel

private def box27034_4_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram60_run0 0 0 4 6 (-135236266643703) true).map Grid.toRows)
private def box27034_4_gram60_right : Option (Grid 12) := box27034_4_gram60_rightRows.map Grid.ofRows
private theorem box27034_4_gram60_right_eq : splitChild? row27034Orientation.signs box27034_4_gram60_run0 0 0 4 6 (-135236266643703) true = box27034_4_gram60_right := by decide +kernel

private def box27034_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram60_left.bind (run row27034Orientation.signs 8 0x906292b0b960924090b4b96442b0b460))).map Grid.toRows)
private def box27034_4_gram61_run0 : Option (Grid 12) := box27034_4_gram61_run0Rows.map Grid.ofRows
private theorem box27034_4_gram61_run0_eq : (box27034_4_gram60_left.bind (run row27034Orientation.signs 8 0x906292b0b960924090b4b96442b0b460)) = box27034_4_gram61_run0 := by decide +kernel

private theorem box27034_4_gram61_run : box27034_4_gram60_left.bind (run row27034Orientation.signs 8 0x906292b0b960924090b4b96442b0b460) = box27034_4_gram61_run0 :=
  box27034_4_gram61_run0_eq

def box27034_4_gram61 : Tree 12 := .close 8 0x906292b0b960924090b4b96442b0b460
private theorem box27034_4_gram61_checked : box27034_4_gram61.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram60_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram61_run (by decide +kernel)

private def box27034_4_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram60_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_4_gram62_run0 : Option (Grid 12) := box27034_4_gram62_run0Rows.map Grid.ofRows
private theorem box27034_4_gram62_run0_eq : (box27034_4_gram60_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_4_gram62_run0 := by decide +kernel

private theorem box27034_4_gram62_run : box27034_4_gram60_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_4_gram62_run0 :=
  box27034_4_gram62_run0_eq

def box27034_4_gram62 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_4_gram62_checked : box27034_4_gram62.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram60_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram62_run (by decide +kernel)

def box27034_4_gram60 : Tree 12 := .split 1 0xb260 4 6 (-135236266643703) box27034_4_gram61 box27034_4_gram62
private theorem box27034_4_gram60_checked : box27034_4_gram60.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram59_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram60_run box27034_4_gram60_left_eq box27034_4_gram60_right_eq box27034_4_gram61_checked box27034_4_gram62_checked

private def box27034_4_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram59_right.bind (run row27034Orientation.signs 8 0x429692b3b96332b0b34042b0b460b260))).map Grid.toRows)
private def box27034_4_gram63_run0 : Option (Grid 12) := box27034_4_gram63_run0Rows.map Grid.ofRows
private theorem box27034_4_gram63_run0_eq : (box27034_4_gram59_right.bind (run row27034Orientation.signs 8 0x429692b3b96332b0b34042b0b460b260)) = box27034_4_gram63_run0 := by decide +kernel

private theorem box27034_4_gram63_run : box27034_4_gram59_right.bind (run row27034Orientation.signs 8 0x429692b3b96332b0b34042b0b460b260) = box27034_4_gram63_run0 :=
  box27034_4_gram63_run0_eq

def box27034_4_gram63 : Tree 12 := .close 8 0x429692b3b96332b0b34042b0b460b260
private theorem box27034_4_gram63_checked : box27034_4_gram63.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram59_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram63_run (by decide +kernel)

def box27034_4_gram59 : Tree 12 := .split 6 0x904393646340631061b06140 0 11 (-8114392596348) box27034_4_gram60 box27034_4_gram63
private theorem box27034_4_gram59_checked : box27034_4_gram59.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram58_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram59_run box27034_4_gram59_left_eq box27034_4_gram59_right_eq box27034_4_gram60_checked box27034_4_gram63_checked

private def box27034_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram58_right.bind (run row27034Orientation.signs 1 0x60b2))).map Grid.toRows)
private def box27034_4_gram64_run0 : Option (Grid 12) := box27034_4_gram64_run0Rows.map Grid.ofRows
private theorem box27034_4_gram64_run0_eq : (box27034_4_gram58_right.bind (run row27034Orientation.signs 1 0x60b2)) = box27034_4_gram64_run0 := by decide +kernel

private theorem box27034_4_gram64_run : box27034_4_gram58_right.bind (run row27034Orientation.signs 1 0x60b2) = box27034_4_gram64_run0 :=
  box27034_4_gram64_run0_eq

private def box27034_4_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram64_run0 0 0 0 11 (-8114392596348) false).map Grid.toRows)
private def box27034_4_gram64_left : Option (Grid 12) := box27034_4_gram64_leftRows.map Grid.ofRows
private theorem box27034_4_gram64_left_eq : splitChild? row27034Orientation.signs box27034_4_gram64_run0 0 0 0 11 (-8114392596348) false = box27034_4_gram64_left := by decide +kernel

private def box27034_4_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram64_run0 0 0 0 11 (-8114392596348) true).map Grid.toRows)
private def box27034_4_gram64_right : Option (Grid 12) := box27034_4_gram64_rightRows.map Grid.ofRows
private theorem box27034_4_gram64_right_eq : splitChild? row27034Orientation.signs box27034_4_gram64_run0 0 0 0 11 (-8114392596348) true = box27034_4_gram64_right := by decide +kernel

private def box27034_4_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram64_left.bind (run row27034Orientation.signs 11 0x62406420429692b6b96442b0b460b26060b2b260b410))).map Grid.toRows)
private def box27034_4_gram65_run0 : Option (Grid 12) := box27034_4_gram65_run0Rows.map Grid.ofRows
private theorem box27034_4_gram65_run0_eq : (box27034_4_gram64_left.bind (run row27034Orientation.signs 11 0x62406420429692b6b96442b0b460b26060b2b260b410)) = box27034_4_gram65_run0 := by decide +kernel

private theorem box27034_4_gram65_run : box27034_4_gram64_left.bind (run row27034Orientation.signs 11 0x62406420429692b6b96442b0b460b26060b2b260b410) = box27034_4_gram65_run0 :=
  box27034_4_gram65_run0_eq

def box27034_4_gram65 : Tree 12 := .close 11 0x62406420429692b6b96442b0b460b26060b2b260b410
private theorem box27034_4_gram65_checked : box27034_4_gram65.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram64_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram65_run (by decide +kernel)

private def box27034_4_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram64_right.bind (run row27034Orientation.signs 3 0xb26060b2b260))).map Grid.toRows)
private def box27034_4_gram66_run0 : Option (Grid 12) := box27034_4_gram66_run0Rows.map Grid.ofRows
private theorem box27034_4_gram66_run0_eq : (box27034_4_gram64_right.bind (run row27034Orientation.signs 3 0xb26060b2b260)) = box27034_4_gram66_run0 := by decide +kernel

private theorem box27034_4_gram66_run : box27034_4_gram64_right.bind (run row27034Orientation.signs 3 0xb26060b2b260) = box27034_4_gram66_run0 :=
  box27034_4_gram66_run0_eq

private def box27034_4_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram66_run0 0 0 4 6 (-135236266643703) false).map Grid.toRows)
private def box27034_4_gram66_left : Option (Grid 12) := box27034_4_gram66_leftRows.map Grid.ofRows
private theorem box27034_4_gram66_left_eq : splitChild? row27034Orientation.signs box27034_4_gram66_run0 0 0 4 6 (-135236266643703) false = box27034_4_gram66_left := by decide +kernel

private def box27034_4_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_4_gram66_run0 0 0 4 6 (-135236266643703) true).map Grid.toRows)
private def box27034_4_gram66_right : Option (Grid 12) := box27034_4_gram66_rightRows.map Grid.ofRows
private theorem box27034_4_gram66_right_eq : splitChild? row27034Orientation.signs box27034_4_gram66_run0 0 0 4 6 (-135236266643703) true = box27034_4_gram66_right := by decide +kernel

private def box27034_4_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram66_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460))).map Grid.toRows)
private def box27034_4_gram67_run0 : Option (Grid 12) := box27034_4_gram67_run0Rows.map Grid.ofRows
private theorem box27034_4_gram67_run0_eq : (box27034_4_gram66_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460)) = box27034_4_gram67_run0 := by decide +kernel

private theorem box27034_4_gram67_run : box27034_4_gram66_left.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460) = box27034_4_gram67_run0 :=
  box27034_4_gram67_run0_eq

def box27034_4_gram67 : Tree 12 := .close 6 0xb0949064906292b6b964b460
private theorem box27034_4_gram67_checked : box27034_4_gram67.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram66_left = true :=
  Tree.checkToFrom_close_eq box27034_4_gram67_run (by decide +kernel)

private def box27034_4_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_4_gram66_right.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460))).map Grid.toRows)
private def box27034_4_gram68_run0 : Option (Grid 12) := box27034_4_gram68_run0Rows.map Grid.ofRows
private theorem box27034_4_gram68_run0_eq : (box27034_4_gram66_right.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460)) = box27034_4_gram68_run0 := by decide +kernel

private theorem box27034_4_gram68_run : box27034_4_gram66_right.bind (run row27034Orientation.signs 6 0xb0949064906292b6b964b460) = box27034_4_gram68_run0 :=
  box27034_4_gram68_run0_eq

def box27034_4_gram68 : Tree 12 := .close 6 0xb0949064906292b6b964b460
private theorem box27034_4_gram68_checked : box27034_4_gram68.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram66_right = true :=
  Tree.checkToFrom_close_eq box27034_4_gram68_run (by decide +kernel)

def box27034_4_gram66 : Tree 12 := .split 3 0xb26060b2b260 4 6 (-135236266643703) box27034_4_gram67 box27034_4_gram68
private theorem box27034_4_gram66_checked : box27034_4_gram66.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram64_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram66_run box27034_4_gram66_left_eq box27034_4_gram66_right_eq box27034_4_gram67_checked box27034_4_gram68_checked

def box27034_4_gram64 : Tree 12 := .split 1 0x60b2 0 11 (-8114392596348) box27034_4_gram65 box27034_4_gram66
private theorem box27034_4_gram64_checked : box27034_4_gram64.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram58_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram64_run box27034_4_gram64_left_eq box27034_4_gram64_right_eq box27034_4_gram65_checked box27034_4_gram66_checked

def box27034_4_gram58 : Tree 12 := .split 0 0x0 0 6 (119286636049816) box27034_4_gram59 box27034_4_gram64
private theorem box27034_4_gram58_checked : box27034_4_gram58.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram44_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram58_run box27034_4_gram58_left_eq box27034_4_gram58_right_eq box27034_4_gram59_checked box27034_4_gram64_checked

def box27034_4_gram44 : Tree 12 := .split 1 0xb410 4 6 (-158702531986861) box27034_4_gram45 box27034_4_gram58
private theorem box27034_4_gram44_checked : box27034_4_gram44.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram36_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram44_run box27034_4_gram44_left_eq box27034_4_gram44_right_eq box27034_4_gram45_checked box27034_4_gram58_checked

def box27034_4_gram36 : Tree 12 := .split 0 0x0 0 11 (-31864332070739) box27034_4_gram37 box27034_4_gram44
private theorem box27034_4_gram36_checked : box27034_4_gram36.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram8_right = true :=
  Tree.checkToFrom_split_eq box27034_4_gram36_run box27034_4_gram36_left_eq box27034_4_gram36_right_eq box27034_4_gram37_checked box27034_4_gram44_checked

def box27034_4_gram8 : Tree 12 := .split 1 0xb496 0 6 (85958733782075) box27034_4_gram9 box27034_4_gram36
theorem box27034_4_gram8_checked : box27034_4_gram8.checkToFrom row27034Orientation.signs (fun _ => false) box27034_4_gram7_left = true :=
  Tree.checkToFrom_split_eq box27034_4_gram8_run box27034_4_gram8_left_eq box27034_4_gram8_right_eq box27034_4_gram9_checked box27034_4_gram36_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
