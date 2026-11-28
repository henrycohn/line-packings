module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box09.Bounds

/-! # Gram checks for row 27034 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram5_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_9_gram6_run0 : Option (Grid 12) := box27034_9_gram6_run0Rows.map Grid.ofRows
private theorem box27034_9_gram6_run0_eq : (box27034_9_gram5_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_9_gram6_run0 := by decide +kernel

private theorem box27034_9_gram6_run : box27034_9_gram5_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_9_gram6_run0 :=
  box27034_9_gram6_run0_eq

private def box27034_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram6_run0 0 0 0 6 (89850038450362) false).map Grid.toRows)
private def box27034_9_gram6_left : Option (Grid 12) := box27034_9_gram6_leftRows.map Grid.ofRows
private theorem box27034_9_gram6_left_eq : splitChild? row27034Orientation.signs box27034_9_gram6_run0 0 0 0 6 (89850038450362) false = box27034_9_gram6_left := by decide +kernel

private def box27034_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram6_run0 0 0 0 6 (89850038450362) true).map Grid.toRows)
private def box27034_9_gram6_right : Option (Grid 12) := box27034_9_gram6_rightRows.map Grid.ofRows
private theorem box27034_9_gram6_right_eq : splitChild? row27034Orientation.signs box27034_9_gram6_run0 0 0 0 6 (89850038450362) true = box27034_9_gram6_right := by decide +kernel

private def box27034_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram6_left.bind (run row27034Orientation.signs 2 0x90626140))).map Grid.toRows)
private def box27034_9_gram7_run0 : Option (Grid 12) := box27034_9_gram7_run0Rows.map Grid.ofRows
private theorem box27034_9_gram7_run0_eq : (box27034_9_gram6_left.bind (run row27034Orientation.signs 2 0x90626140)) = box27034_9_gram7_run0 := by decide +kernel

private theorem box27034_9_gram7_run : box27034_9_gram6_left.bind (run row27034Orientation.signs 2 0x90626140) = box27034_9_gram7_run0 :=
  box27034_9_gram7_run0_eq

private def box27034_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram7_run0 0 0 0 11 (-27491077719767) false).map Grid.toRows)
private def box27034_9_gram7_left : Option (Grid 12) := box27034_9_gram7_leftRows.map Grid.ofRows
private theorem box27034_9_gram7_left_eq : splitChild? row27034Orientation.signs box27034_9_gram7_run0 0 0 0 11 (-27491077719767) false = box27034_9_gram7_left := by decide +kernel

private def box27034_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram7_run0 0 0 0 11 (-27491077719767) true).map Grid.toRows)
private def box27034_9_gram7_right : Option (Grid 12) := box27034_9_gram7_rightRows.map Grid.ofRows
private theorem box27034_9_gram7_right_eq : splitChild? row27034Orientation.signs box27034_9_gram7_run0 0 0 0 11 (-27491077719767) true = box27034_9_gram7_right := by decide +kernel

private def box27034_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram7_left.bind (run row27034Orientation.signs 5 0xb320321061b021b0b410))).map Grid.toRows)
private def box27034_9_gram8_run0 : Option (Grid 12) := box27034_9_gram8_run0Rows.map Grid.ofRows
private theorem box27034_9_gram8_run0_eq : (box27034_9_gram7_left.bind (run row27034Orientation.signs 5 0xb320321061b021b0b410)) = box27034_9_gram8_run0 := by decide +kernel

private theorem box27034_9_gram8_run : box27034_9_gram7_left.bind (run row27034Orientation.signs 5 0xb320321061b021b0b410) = box27034_9_gram8_run0 :=
  box27034_9_gram8_run0_eq

private def box27034_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram8_run0 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box27034_9_gram8_left : Option (Grid 12) := box27034_9_gram8_leftRows.map Grid.ofRows
private theorem box27034_9_gram8_left_eq : splitChild? row27034Orientation.signs box27034_9_gram8_run0 0 0 4 6 (-161441033371360) false = box27034_9_gram8_left := by decide +kernel

private def box27034_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram8_run0 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box27034_9_gram8_right : Option (Grid 12) := box27034_9_gram8_rightRows.map Grid.ofRows
private theorem box27034_9_gram8_right_eq : splitChild? row27034Orientation.signs box27034_9_gram8_run0 0 0 4 6 (-161441033371360) true = box27034_9_gram8_right := by decide +kernel

private def box27034_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram8_left.bind (run row27034Orientation.signs 3 0x84b3b340b496))).map Grid.toRows)
private def box27034_9_gram9_run0 : Option (Grid 12) := box27034_9_gram9_run0Rows.map Grid.ofRows
private theorem box27034_9_gram9_run0_eq : (box27034_9_gram8_left.bind (run row27034Orientation.signs 3 0x84b3b340b496)) = box27034_9_gram9_run0 := by decide +kernel

private theorem box27034_9_gram9_run : box27034_9_gram8_left.bind (run row27034Orientation.signs 3 0x84b3b340b496) = box27034_9_gram9_run0 :=
  box27034_9_gram9_run0_eq

private def box27034_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram9_run0 0 0 0 6 (56583722656138) false).map Grid.toRows)
private def box27034_9_gram9_left : Option (Grid 12) := box27034_9_gram9_leftRows.map Grid.ofRows
private theorem box27034_9_gram9_left_eq : splitChild? row27034Orientation.signs box27034_9_gram9_run0 0 0 0 6 (56583722656138) false = box27034_9_gram9_left := by decide +kernel

private def box27034_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram9_run0 0 0 0 6 (56583722656138) true).map Grid.toRows)
private def box27034_9_gram9_right : Option (Grid 12) := box27034_9_gram9_rightRows.map Grid.ofRows
private theorem box27034_9_gram9_right_eq : splitChild? row27034Orientation.signs box27034_9_gram9_run0 0 0 0 6 (56583722656138) true = box27034_9_gram9_right := by decide +kernel

private def box27034_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram9_left.bind (run row27034Orientation.signs 10 0x80b4843080b49043843080b49364906263406310))).map Grid.toRows)
private def box27034_9_gram10_run0 : Option (Grid 12) := box27034_9_gram10_run0Rows.map Grid.ofRows
private theorem box27034_9_gram10_run0_eq : (box27034_9_gram9_left.bind (run row27034Orientation.signs 10 0x80b4843080b49043843080b49364906263406310)) = box27034_9_gram10_run0 := by decide +kernel

private theorem box27034_9_gram10_run : box27034_9_gram9_left.bind (run row27034Orientation.signs 10 0x80b4843080b49043843080b49364906263406310) = box27034_9_gram10_run0 :=
  box27034_9_gram10_run0_eq

private def box27034_9_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram10_run0 0 0 0 11 (-50988409712528) false).map Grid.toRows)
private def box27034_9_gram10_left : Option (Grid 12) := box27034_9_gram10_leftRows.map Grid.ofRows
private theorem box27034_9_gram10_left_eq : splitChild? row27034Orientation.signs box27034_9_gram10_run0 0 0 0 11 (-50988409712528) false = box27034_9_gram10_left := by decide +kernel

private def box27034_9_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram10_run0 0 0 0 11 (-50988409712528) true).map Grid.toRows)
private def box27034_9_gram10_right : Option (Grid 12) := box27034_9_gram10_rightRows.map Grid.ofRows
private theorem box27034_9_gram10_right_eq : splitChild? row27034Orientation.signs box27034_9_gram10_run0 0 0 0 11 (-50988409712528) true = box27034_9_gram10_right := by decide +kernel

private def box27034_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram10_left.bind (run row27034Orientation.signs 4 0xb08484b0b480b410))).map Grid.toRows)
private def box27034_9_gram11_run0 : Option (Grid 12) := box27034_9_gram11_run0Rows.map Grid.ofRows
private theorem box27034_9_gram11_run0_eq : (box27034_9_gram10_left.bind (run row27034Orientation.signs 4 0xb08484b0b480b410)) = box27034_9_gram11_run0 := by decide +kernel

private theorem box27034_9_gram11_run : box27034_9_gram10_left.bind (run row27034Orientation.signs 4 0xb08484b0b480b410) = box27034_9_gram11_run0 :=
  box27034_9_gram11_run0_eq

def box27034_9_gram11 : Tree 12 := .close 4 0xb08484b0b480b410
private theorem box27034_9_gram11_checked : box27034_9_gram11.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram10_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram11_run (by decide +kernel)

private def box27034_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram10_right.bind (run row27034Orientation.signs 1 0xb460))).map Grid.toRows)
private def box27034_9_gram12_run0 : Option (Grid 12) := box27034_9_gram12_run0Rows.map Grid.ofRows
private theorem box27034_9_gram12_run0_eq : (box27034_9_gram10_right.bind (run row27034Orientation.signs 1 0xb460)) = box27034_9_gram12_run0 := by decide +kernel

private theorem box27034_9_gram12_run : box27034_9_gram10_right.bind (run row27034Orientation.signs 1 0xb460) = box27034_9_gram12_run0 :=
  box27034_9_gram12_run0_eq

private def box27034_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram12_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27034_9_gram12_left : Option (Grid 12) := box27034_9_gram12_leftRows.map Grid.ofRows
private theorem box27034_9_gram12_left_eq : splitChild? row27034Orientation.signs box27034_9_gram12_run0 0 0 4 6 (-184461637789601) false = box27034_9_gram12_left := by decide +kernel

private def box27034_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram12_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27034_9_gram12_right : Option (Grid 12) := box27034_9_gram12_rightRows.map Grid.ofRows
private theorem box27034_9_gram12_right_eq : splitChild? row27034Orientation.signs box27034_9_gram12_run0 0 0 4 6 (-184461637789601) true = box27034_9_gram12_right := by decide +kernel

private def box27034_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram12_left.bind (run row27034Orientation.signs 4 0xb960b94090b4b964))).map Grid.toRows)
private def box27034_9_gram13_run0 : Option (Grid 12) := box27034_9_gram13_run0Rows.map Grid.ofRows
private theorem box27034_9_gram13_run0_eq : (box27034_9_gram12_left.bind (run row27034Orientation.signs 4 0xb960b94090b4b964)) = box27034_9_gram13_run0 := by decide +kernel

private theorem box27034_9_gram13_run : box27034_9_gram12_left.bind (run row27034Orientation.signs 4 0xb960b94090b4b964) = box27034_9_gram13_run0 :=
  box27034_9_gram13_run0_eq

def box27034_9_gram13 : Tree 12 := .close 4 0xb960b94090b4b964
private theorem box27034_9_gram13_checked : box27034_9_gram13.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram13_run (by decide +kernel)

private def box27034_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram12_right.bind (run row27034Orientation.signs 4 0x964090b4b964b460))).map Grid.toRows)
private def box27034_9_gram14_run0 : Option (Grid 12) := box27034_9_gram14_run0Rows.map Grid.ofRows
private theorem box27034_9_gram14_run0_eq : (box27034_9_gram12_right.bind (run row27034Orientation.signs 4 0x964090b4b964b460)) = box27034_9_gram14_run0 := by decide +kernel

private theorem box27034_9_gram14_run : box27034_9_gram12_right.bind (run row27034Orientation.signs 4 0x964090b4b964b460) = box27034_9_gram14_run0 :=
  box27034_9_gram14_run0_eq

def box27034_9_gram14 : Tree 12 := .close 4 0x964090b4b964b460
private theorem box27034_9_gram14_checked : box27034_9_gram14.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram12_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram14_run (by decide +kernel)

def box27034_9_gram12 : Tree 12 := .split 1 0xb460 4 6 (-184461637789601) box27034_9_gram13 box27034_9_gram14
private theorem box27034_9_gram12_checked : box27034_9_gram12.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram10_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram12_run box27034_9_gram12_left_eq box27034_9_gram12_right_eq box27034_9_gram13_checked box27034_9_gram14_checked

def box27034_9_gram10 : Tree 12 := .split 10 0x80b4843080b49043843080b49364906263406310 0 11 (-50988409712528) box27034_9_gram11 box27034_9_gram12
private theorem box27034_9_gram10_checked : box27034_9_gram10.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram9_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram10_run box27034_9_gram10_left_eq box27034_9_gram10_right_eq box27034_9_gram11_checked box27034_9_gram12_checked

private def box27034_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram9_right.bind (run row27034Orientation.signs 9 0x80b4843080b49043843080b49364631061b0))).map Grid.toRows)
private def box27034_9_gram15_run0 : Option (Grid 12) := box27034_9_gram15_run0Rows.map Grid.ofRows
private theorem box27034_9_gram15_run0_eq : (box27034_9_gram9_right.bind (run row27034Orientation.signs 9 0x80b4843080b49043843080b49364631061b0)) = box27034_9_gram15_run0 := by decide +kernel

private theorem box27034_9_gram15_run : box27034_9_gram9_right.bind (run row27034Orientation.signs 9 0x80b4843080b49043843080b49364631061b0) = box27034_9_gram15_run0 :=
  box27034_9_gram15_run0_eq

private def box27034_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram15_run0 0 0 0 11 (-50988409712528) false).map Grid.toRows)
private def box27034_9_gram15_left : Option (Grid 12) := box27034_9_gram15_leftRows.map Grid.ofRows
private theorem box27034_9_gram15_left_eq : splitChild? row27034Orientation.signs box27034_9_gram15_run0 0 0 0 11 (-50988409712528) false = box27034_9_gram15_left := by decide +kernel

private def box27034_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram15_run0 0 0 0 11 (-50988409712528) true).map Grid.toRows)
private def box27034_9_gram15_right : Option (Grid 12) := box27034_9_gram15_rightRows.map Grid.ofRows
private theorem box27034_9_gram15_right_eq : splitChild? row27034Orientation.signs box27034_9_gram15_run0 0 0 0 11 (-50988409712528) true = box27034_9_gram15_right := by decide +kernel

private def box27034_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram15_left.bind (run row27034Orientation.signs 4 0xb08484b0b480b410))).map Grid.toRows)
private def box27034_9_gram16_run0 : Option (Grid 12) := box27034_9_gram16_run0Rows.map Grid.ofRows
private theorem box27034_9_gram16_run0_eq : (box27034_9_gram15_left.bind (run row27034Orientation.signs 4 0xb08484b0b480b410)) = box27034_9_gram16_run0 := by decide +kernel

private theorem box27034_9_gram16_run : box27034_9_gram15_left.bind (run row27034Orientation.signs 4 0xb08484b0b480b410) = box27034_9_gram16_run0 :=
  box27034_9_gram16_run0_eq

def box27034_9_gram16 : Tree 12 := .close 4 0xb08484b0b480b410
private theorem box27034_9_gram16_checked : box27034_9_gram16.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram16_run (by decide +kernel)

private def box27034_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram15_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_9_gram17_run0 : Option (Grid 12) := box27034_9_gram17_run0Rows.map Grid.ofRows
private theorem box27034_9_gram17_run0_eq : (box27034_9_gram15_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_9_gram17_run0 := by decide +kernel

private theorem box27034_9_gram17_run : box27034_9_gram15_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_9_gram17_run0 :=
  box27034_9_gram17_run0_eq

private def box27034_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram17_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27034_9_gram17_left : Option (Grid 12) := box27034_9_gram17_leftRows.map Grid.ofRows
private theorem box27034_9_gram17_left_eq : splitChild? row27034Orientation.signs box27034_9_gram17_run0 0 0 4 6 (-184461637789601) false = box27034_9_gram17_left := by decide +kernel

private def box27034_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram17_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27034_9_gram17_right : Option (Grid 12) := box27034_9_gram17_rightRows.map Grid.ofRows
private theorem box27034_9_gram17_right_eq : splitChild? row27034Orientation.signs box27034_9_gram17_run0 0 0 4 6 (-184461637789601) true = box27034_9_gram17_right := by decide +kernel

private def box27034_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram17_left.bind (run row27034Orientation.signs 5 0x906292b690b4b964b460))).map Grid.toRows)
private def box27034_9_gram18_run0 : Option (Grid 12) := box27034_9_gram18_run0Rows.map Grid.ofRows
private theorem box27034_9_gram18_run0_eq : (box27034_9_gram17_left.bind (run row27034Orientation.signs 5 0x906292b690b4b964b460)) = box27034_9_gram18_run0 := by decide +kernel

private theorem box27034_9_gram18_run : box27034_9_gram17_left.bind (run row27034Orientation.signs 5 0x906292b690b4b964b460) = box27034_9_gram18_run0 :=
  box27034_9_gram18_run0_eq

def box27034_9_gram18 : Tree 12 := .close 5 0x906292b690b4b964b460
private theorem box27034_9_gram18_checked : box27034_9_gram18.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram17_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram18_run (by decide +kernel)

private def box27034_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram17_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964))).map Grid.toRows)
private def box27034_9_gram19_run0 : Option (Grid 12) := box27034_9_gram19_run0Rows.map Grid.ofRows
private theorem box27034_9_gram19_run0_eq : (box27034_9_gram17_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964)) = box27034_9_gram19_run0 := by decide +kernel

private theorem box27034_9_gram19_run : box27034_9_gram17_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964) = box27034_9_gram19_run0 :=
  box27034_9_gram19_run0_eq

def box27034_9_gram19 : Tree 12 := .close 5 0x906292b092b690b4b964
private theorem box27034_9_gram19_checked : box27034_9_gram19.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram17_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram19_run (by decide +kernel)

def box27034_9_gram17 : Tree 12 := .split 1 0xb260 4 6 (-184461637789601) box27034_9_gram18 box27034_9_gram19
private theorem box27034_9_gram17_checked : box27034_9_gram17.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram15_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram17_run box27034_9_gram17_left_eq box27034_9_gram17_right_eq box27034_9_gram18_checked box27034_9_gram19_checked

def box27034_9_gram15 : Tree 12 := .split 9 0x80b4843080b49043843080b49364631061b0 0 11 (-50988409712528) box27034_9_gram16 box27034_9_gram17
private theorem box27034_9_gram15_checked : box27034_9_gram15.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram15_run box27034_9_gram15_left_eq box27034_9_gram15_right_eq box27034_9_gram16_checked box27034_9_gram17_checked

def box27034_9_gram9 : Tree 12 := .split 3 0x84b3b340b496 0 6 (56583722656138) box27034_9_gram10 box27034_9_gram15
private theorem box27034_9_gram9_checked : box27034_9_gram9.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram9_run box27034_9_gram9_left_eq box27034_9_gram9_right_eq box27034_9_gram10_checked box27034_9_gram15_checked

private theorem box27034_9_gram20_run : box27034_9_gram8_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram8_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram8_right

private def box27034_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram8_right 0 0 0 6 (56583722656138) false).map Grid.toRows)
private def box27034_9_gram20_left : Option (Grid 12) := box27034_9_gram20_leftRows.map Grid.ofRows
private theorem box27034_9_gram20_left_eq : splitChild? row27034Orientation.signs box27034_9_gram8_right 0 0 0 6 (56583722656138) false = box27034_9_gram20_left := by decide +kernel

private def box27034_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram8_right 0 0 0 6 (56583722656138) true).map Grid.toRows)
private def box27034_9_gram20_right : Option (Grid 12) := box27034_9_gram20_rightRows.map Grid.ofRows
private theorem box27034_9_gram20_right_eq : splitChild? row27034Orientation.signs box27034_9_gram8_right 0 0 0 6 (56583722656138) true = box27034_9_gram20_right := by decide +kernel

private def box27034_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram20_left.bind (run row27034Orientation.signs 16 0x4210213032102130321042312130321093648061b46042602160634061406310))).map Grid.toRows)
private def box27034_9_gram21_run0 : Option (Grid 12) := box27034_9_gram21_run0Rows.map Grid.ofRows
private theorem box27034_9_gram21_run0_eq : (box27034_9_gram20_left.bind (run row27034Orientation.signs 16 0x4210213032102130321042312130321093648061b46042602160634061406310)) = box27034_9_gram21_run0 := by decide +kernel

private theorem box27034_9_gram21_run : box27034_9_gram20_left.bind (run row27034Orientation.signs 16 0x4210213032102130321042312130321093648061b46042602160634061406310) = box27034_9_gram21_run0 :=
  box27034_9_gram21_run0_eq

private def box27034_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram21_run0 0 0 0 11 (-50988409712528) false).map Grid.toRows)
private def box27034_9_gram21_left : Option (Grid 12) := box27034_9_gram21_leftRows.map Grid.ofRows
private theorem box27034_9_gram21_left_eq : splitChild? row27034Orientation.signs box27034_9_gram21_run0 0 0 0 11 (-50988409712528) false = box27034_9_gram21_left := by decide +kernel

private def box27034_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram21_run0 0 0 0 11 (-50988409712528) true).map Grid.toRows)
private def box27034_9_gram21_right : Option (Grid 12) := box27034_9_gram21_rightRows.map Grid.ofRows
private theorem box27034_9_gram21_right_eq : splitChild? row27034Orientation.signs box27034_9_gram21_run0 0 0 0 11 (-50988409712528) true = box27034_9_gram21_right := by decide +kernel

private def box27034_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram21_left.bind (run row27034Orientation.signs 7 0xb480843080b484b3b48384b0b340))).map Grid.toRows)
private def box27034_9_gram22_run0 : Option (Grid 12) := box27034_9_gram22_run0Rows.map Grid.ofRows
private theorem box27034_9_gram22_run0_eq : (box27034_9_gram21_left.bind (run row27034Orientation.signs 7 0xb480843080b484b3b48384b0b340)) = box27034_9_gram22_run0 := by decide +kernel

private theorem box27034_9_gram22_run : box27034_9_gram21_left.bind (run row27034Orientation.signs 7 0xb480843080b484b3b48384b0b340) = box27034_9_gram22_run0 :=
  box27034_9_gram22_run0_eq

def box27034_9_gram22 : Tree 12 := .close 7 0xb480843080b484b3b48384b0b340
private theorem box27034_9_gram22_checked : box27034_9_gram22.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram22_run (by decide +kernel)

private def box27034_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram21_right.bind (run row27034Orientation.signs 28 0x421042962143923132404296918498439231843098b680b4918498438640843098b680b48640843080b49143843093b480b484b3b340b460))).map Grid.toRows)
private def box27034_9_gram23_run0 : Option (Grid 12) := box27034_9_gram23_run0Rows.map Grid.ofRows
private theorem box27034_9_gram23_run0_eq : (box27034_9_gram21_right.bind (run row27034Orientation.signs 28 0x421042962143923132404296918498439231843098b680b4918498438640843098b680b48640843080b49143843093b480b484b3b340b460)) = box27034_9_gram23_run0 := by decide +kernel

private theorem box27034_9_gram23_run : box27034_9_gram21_right.bind (run row27034Orientation.signs 28 0x421042962143923132404296918498439231843098b680b4918498438640843098b680b48640843080b49143843093b480b484b3b340b460) = box27034_9_gram23_run0 :=
  box27034_9_gram23_run0_eq

def box27034_9_gram23 : Tree 12 := .close 28 0x421042962143923132404296918498439231843098b680b4918498438640843098b680b48640843080b49143843093b480b484b3b340b460
private theorem box27034_9_gram23_checked : box27034_9_gram23.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram23_run (by decide +kernel)

def box27034_9_gram21 : Tree 12 := .split 16 0x4210213032102130321042312130321093648061b46042602160634061406310 0 11 (-50988409712528) box27034_9_gram22 box27034_9_gram23
private theorem box27034_9_gram21_checked : box27034_9_gram21.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram20_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram21_run box27034_9_gram21_left_eq box27034_9_gram21_right_eq box27034_9_gram22_checked box27034_9_gram23_checked

private def box27034_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram20_right.bind (run row27034Orientation.signs 4 0x9043936463406310))).map Grid.toRows)
private def box27034_9_gram24_run0 : Option (Grid 12) := box27034_9_gram24_run0Rows.map Grid.ofRows
private theorem box27034_9_gram24_run0_eq : (box27034_9_gram20_right.bind (run row27034Orientation.signs 4 0x9043936463406310)) = box27034_9_gram24_run0 := by decide +kernel

private theorem box27034_9_gram24_run : box27034_9_gram20_right.bind (run row27034Orientation.signs 4 0x9043936463406310) = box27034_9_gram24_run0 :=
  box27034_9_gram24_run0_eq

private def box27034_9_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram24_run0 0 0 0 11 (-50988409712528) false).map Grid.toRows)
private def box27034_9_gram24_left : Option (Grid 12) := box27034_9_gram24_leftRows.map Grid.ofRows
private theorem box27034_9_gram24_left_eq : splitChild? row27034Orientation.signs box27034_9_gram24_run0 0 0 0 11 (-50988409712528) false = box27034_9_gram24_left := by decide +kernel

private def box27034_9_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram24_run0 0 0 0 11 (-50988409712528) true).map Grid.toRows)
private def box27034_9_gram24_right : Option (Grid 12) := box27034_9_gram24_rightRows.map Grid.ofRows
private theorem box27034_9_gram24_right_eq : splitChild? row27034Orientation.signs box27034_9_gram24_run0 0 0 0 11 (-50988409712528) true = box27034_9_gram24_right := by decide +kernel

private def box27034_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram24_left.bind (run row27034Orientation.signs 32 0x84b0b490b9608430b49690b480b4b9649062b940843092b6b49680b4b964b483b940b340843080b4b4839062b34092b6b96484b3b4838043b340b483b340b483b34084b3b483b340b460b260b410b310))).map Grid.toRows)
private def box27034_9_gram25_run0 : Option (Grid 12) := box27034_9_gram25_run0Rows.map Grid.ofRows
private theorem box27034_9_gram25_run0_eq : (box27034_9_gram24_left.bind (run row27034Orientation.signs 32 0x84b0b490b9608430b49690b480b4b9649062b940843092b6b49680b4b964b483b940b340843080b4b4839062b34092b6b96484b3b4838043b340b483b340b483b34084b3b483b340b460b260b410b310)) = box27034_9_gram25_run0 := by decide +kernel

private def box27034_9_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram25_run0.bind (run row27034Orientation.signs 8 0x84b0b490b9608430b49690b480b4b964))).map Grid.toRows)
private def box27034_9_gram25_run32 : Option (Grid 12) := box27034_9_gram25_run32Rows.map Grid.ofRows
private theorem box27034_9_gram25_run32_eq : (box27034_9_gram25_run0.bind (run row27034Orientation.signs 8 0x84b0b490b9608430b49690b480b4b964)) = box27034_9_gram25_run32 := by decide +kernel

private theorem box27034_9_gram25_run : box27034_9_gram24_left.bind (run row27034Orientation.signs 40 0x84b0b490b9608430b49690b480b4b9649062b940843092b6b49680b4b964b483b940b340843080b4b4839062b34092b6b96484b3b4838043b340b483b340b483b34084b3b483b340b460b260b410b310) = box27034_9_gram25_run32 :=
  run_from_eq row27034Orientation.signs 32 8 0x84b0b490b9608430b49690b480b4b9649062b940843092b6b49680b4b964b483b940b340843080b4b4839062b34092b6b96484b3b4838043b340b483b340b483b34084b3b483b340b460b260b410b310 box27034_9_gram25_run0_eq (box27034_9_gram25_run32_eq)

def box27034_9_gram25 : Tree 12 := .close 40 0x84b0b490b9608430b49690b480b4b9649062b940843092b6b49680b4b964b483b940b340843080b4b4839062b34092b6b96484b3b4838043b340b483b340b483b34084b3b483b340b460b260b410b310
private theorem box27034_9_gram25_checked : box27034_9_gram25.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram24_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram25_run (by decide +kernel)

private def box27034_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram24_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_9_gram26_run0 : Option (Grid 12) := box27034_9_gram26_run0Rows.map Grid.ofRows
private theorem box27034_9_gram26_run0_eq : (box27034_9_gram24_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_9_gram26_run0 := by decide +kernel

private theorem box27034_9_gram26_run : box27034_9_gram24_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_9_gram26_run0 :=
  box27034_9_gram26_run0_eq

private def box27034_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram26_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27034_9_gram26_left : Option (Grid 12) := box27034_9_gram26_leftRows.map Grid.ofRows
private theorem box27034_9_gram26_left_eq : splitChild? row27034Orientation.signs box27034_9_gram26_run0 0 0 4 6 (-138420428953119) false = box27034_9_gram26_left := by decide +kernel

private def box27034_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram26_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27034_9_gram26_right : Option (Grid 12) := box27034_9_gram26_rightRows.map Grid.ofRows
private theorem box27034_9_gram26_right_eq : splitChild? row27034Orientation.signs box27034_9_gram26_run0 0 0 4 6 (-138420428953119) true = box27034_9_gram26_right := by decide +kernel

private def box27034_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram26_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_9_gram27_run0 : Option (Grid 12) := box27034_9_gram27_run0Rows.map Grid.ofRows
private theorem box27034_9_gram27_run0_eq : (box27034_9_gram26_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_9_gram27_run0 := by decide +kernel

private theorem box27034_9_gram27_run : box27034_9_gram26_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_9_gram27_run0 :=
  box27034_9_gram27_run0_eq

def box27034_9_gram27 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_9_gram27_checked : box27034_9_gram27.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram26_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram27_run (by decide +kernel)

private def box27034_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram26_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_9_gram28_run0 : Option (Grid 12) := box27034_9_gram28_run0Rows.map Grid.ofRows
private theorem box27034_9_gram28_run0_eq : (box27034_9_gram26_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_9_gram28_run0 := by decide +kernel

private theorem box27034_9_gram28_run : box27034_9_gram26_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_9_gram28_run0 :=
  box27034_9_gram28_run0_eq

def box27034_9_gram28 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_9_gram28_checked : box27034_9_gram28.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram28_run (by decide +kernel)

def box27034_9_gram26 : Tree 12 := .split 1 0xb260 4 6 (-138420428953119) box27034_9_gram27 box27034_9_gram28
private theorem box27034_9_gram26_checked : box27034_9_gram26.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram24_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram26_run box27034_9_gram26_left_eq box27034_9_gram26_right_eq box27034_9_gram27_checked box27034_9_gram28_checked

def box27034_9_gram24 : Tree 12 := .split 4 0x9043936463406310 0 11 (-50988409712528) box27034_9_gram25 box27034_9_gram26
private theorem box27034_9_gram24_checked : box27034_9_gram24.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram20_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram24_run box27034_9_gram24_left_eq box27034_9_gram24_right_eq box27034_9_gram25_checked box27034_9_gram26_checked

def box27034_9_gram20 : Tree 12 := .split 0 0x0 0 6 (56583722656138) box27034_9_gram21 box27034_9_gram24
private theorem box27034_9_gram20_checked : box27034_9_gram20.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram20_run box27034_9_gram20_left_eq box27034_9_gram20_right_eq box27034_9_gram21_checked box27034_9_gram24_checked

def box27034_9_gram8 : Tree 12 := .split 5 0xb320321061b021b0b410 4 6 (-161441033371360) box27034_9_gram9 box27034_9_gram20
private theorem box27034_9_gram8_checked : box27034_9_gram8.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram8_run box27034_9_gram8_left_eq box27034_9_gram8_right_eq box27034_9_gram9_checked box27034_9_gram20_checked

private def box27034_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram7_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_9_gram29_run0 : Option (Grid 12) := box27034_9_gram29_run0Rows.map Grid.ofRows
private theorem box27034_9_gram29_run0_eq : (box27034_9_gram7_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_9_gram29_run0 := by decide +kernel

private theorem box27034_9_gram29_run : box27034_9_gram7_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_9_gram29_run0 :=
  box27034_9_gram29_run0_eq

private def box27034_9_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram29_run0 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box27034_9_gram29_left : Option (Grid 12) := box27034_9_gram29_leftRows.map Grid.ofRows
private theorem box27034_9_gram29_left_eq : splitChild? row27034Orientation.signs box27034_9_gram29_run0 0 0 4 6 (-161441033371360) false = box27034_9_gram29_left := by decide +kernel

private def box27034_9_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram29_run0 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box27034_9_gram29_right : Option (Grid 12) := box27034_9_gram29_rightRows.map Grid.ofRows
private theorem box27034_9_gram29_right_eq : splitChild? row27034Orientation.signs box27034_9_gram29_run0 0 0 4 6 (-161441033371360) true = box27034_9_gram29_right := by decide +kernel

private def box27034_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram29_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_9_gram30_run0 : Option (Grid 12) := box27034_9_gram30_run0Rows.map Grid.ofRows
private theorem box27034_9_gram30_run0_eq : (box27034_9_gram29_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_9_gram30_run0 := by decide +kernel

private theorem box27034_9_gram30_run : box27034_9_gram29_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_9_gram30_run0 :=
  box27034_9_gram30_run0_eq

private def box27034_9_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram30_run0 0 0 0 6 (56583722656138) false).map Grid.toRows)
private def box27034_9_gram30_left : Option (Grid 12) := box27034_9_gram30_leftRows.map Grid.ofRows
private theorem box27034_9_gram30_left_eq : splitChild? row27034Orientation.signs box27034_9_gram30_run0 0 0 0 6 (56583722656138) false = box27034_9_gram30_left := by decide +kernel

private def box27034_9_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram30_run0 0 0 0 6 (56583722656138) true).map Grid.toRows)
private def box27034_9_gram30_right : Option (Grid 12) := box27034_9_gram30_rightRows.map Grid.ofRows
private theorem box27034_9_gram30_right_eq : splitChild? row27034Orientation.signs box27034_9_gram30_run0 0 0 0 6 (56583722656138) true = box27034_9_gram30_right := by decide +kernel

private def box27034_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram30_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460))).map Grid.toRows)
private def box27034_9_gram31_run0 : Option (Grid 12) := box27034_9_gram31_run0Rows.map Grid.ofRows
private theorem box27034_9_gram31_run0_eq : (box27034_9_gram30_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460)) = box27034_9_gram31_run0 := by decide +kernel

private theorem box27034_9_gram31_run : box27034_9_gram30_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460) = box27034_9_gram31_run0 :=
  box27034_9_gram31_run0_eq

def box27034_9_gram31 : Tree 12 := .close 4 0xb496b94090b6b460
private theorem box27034_9_gram31_checked : box27034_9_gram31.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram30_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram31_run (by decide +kernel)

private def box27034_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram30_right.bind (run row27034Orientation.signs 6 0x9043936463406310614061b0))).map Grid.toRows)
private def box27034_9_gram32_run0 : Option (Grid 12) := box27034_9_gram32_run0Rows.map Grid.ofRows
private theorem box27034_9_gram32_run0_eq : (box27034_9_gram30_right.bind (run row27034Orientation.signs 6 0x9043936463406310614061b0)) = box27034_9_gram32_run0 := by decide +kernel

private theorem box27034_9_gram32_run : box27034_9_gram30_right.bind (run row27034Orientation.signs 6 0x9043936463406310614061b0) = box27034_9_gram32_run0 :=
  box27034_9_gram32_run0_eq

private def box27034_9_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram32_run0 0 0 0 11 (-3993745727006) false).map Grid.toRows)
private def box27034_9_gram32_left : Option (Grid 12) := box27034_9_gram32_leftRows.map Grid.ofRows
private theorem box27034_9_gram32_left_eq : splitChild? row27034Orientation.signs box27034_9_gram32_run0 0 0 0 11 (-3993745727006) false = box27034_9_gram32_left := by decide +kernel

private def box27034_9_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram32_run0 0 0 0 11 (-3993745727006) true).map Grid.toRows)
private def box27034_9_gram32_right : Option (Grid 12) := box27034_9_gram32_rightRows.map Grid.ofRows
private theorem box27034_9_gram32_right_eq : splitChild? row27034Orientation.signs box27034_9_gram32_run0 0 0 0 11 (-3993745727006) true = box27034_9_gram32_right := by decide +kernel

private def box27034_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram32_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_9_gram33_run0 : Option (Grid 12) := box27034_9_gram33_run0Rows.map Grid.ofRows
private theorem box27034_9_gram33_run0_eq : (box27034_9_gram32_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_9_gram33_run0 := by decide +kernel

private theorem box27034_9_gram33_run : box27034_9_gram32_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_9_gram33_run0 :=
  box27034_9_gram33_run0_eq

private def box27034_9_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram33_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27034_9_gram33_left : Option (Grid 12) := box27034_9_gram33_leftRows.map Grid.ofRows
private theorem box27034_9_gram33_left_eq : splitChild? row27034Orientation.signs box27034_9_gram33_run0 0 0 4 6 (-184461637789601) false = box27034_9_gram33_left := by decide +kernel

private def box27034_9_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram33_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27034_9_gram33_right : Option (Grid 12) := box27034_9_gram33_rightRows.map Grid.ofRows
private theorem box27034_9_gram33_right_eq : splitChild? row27034Orientation.signs box27034_9_gram33_run0 0 0 4 6 (-184461637789601) true = box27034_9_gram33_right := by decide +kernel

private def box27034_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram33_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460))).map Grid.toRows)
private def box27034_9_gram34_run0 : Option (Grid 12) := box27034_9_gram34_run0Rows.map Grid.ofRows
private theorem box27034_9_gram34_run0_eq : (box27034_9_gram33_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460)) = box27034_9_gram34_run0 := by decide +kernel

private theorem box27034_9_gram34_run : box27034_9_gram33_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460) = box27034_9_gram34_run0 :=
  box27034_9_gram34_run0_eq

def box27034_9_gram34 : Tree 12 := .close 7 0x9064906292b0b96090b4b964b460
private theorem box27034_9_gram34_checked : box27034_9_gram34.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram33_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram34_run (by decide +kernel)

private def box27034_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram33_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460))).map Grid.toRows)
private def box27034_9_gram35_run0 : Option (Grid 12) := box27034_9_gram35_run0Rows.map Grid.ofRows
private theorem box27034_9_gram35_run0_eq : (box27034_9_gram33_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460)) = box27034_9_gram35_run0 := by decide +kernel

private theorem box27034_9_gram35_run : box27034_9_gram33_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460) = box27034_9_gram35_run0 :=
  box27034_9_gram35_run0_eq

def box27034_9_gram35 : Tree 12 := .close 6 0xb960b92092b690b4b964b460
private theorem box27034_9_gram35_checked : box27034_9_gram35.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram33_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram35_run (by decide +kernel)

def box27034_9_gram33 : Tree 12 := .split 1 0xb260 4 6 (-184461637789601) box27034_9_gram34 box27034_9_gram35
private theorem box27034_9_gram33_checked : box27034_9_gram33.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram32_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram33_run box27034_9_gram33_left_eq box27034_9_gram33_right_eq box27034_9_gram34_checked box27034_9_gram35_checked

private def box27034_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram32_right.bind (run row27034Orientation.signs 2 0xb460b260))).map Grid.toRows)
private def box27034_9_gram36_run0 : Option (Grid 12) := box27034_9_gram36_run0Rows.map Grid.ofRows
private theorem box27034_9_gram36_run0_eq : (box27034_9_gram32_right.bind (run row27034Orientation.signs 2 0xb460b260)) = box27034_9_gram36_run0 := by decide +kernel

private theorem box27034_9_gram36_run : box27034_9_gram32_right.bind (run row27034Orientation.signs 2 0xb460b260) = box27034_9_gram36_run0 :=
  box27034_9_gram36_run0_eq

private def box27034_9_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram36_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27034_9_gram36_left : Option (Grid 12) := box27034_9_gram36_leftRows.map Grid.ofRows
private theorem box27034_9_gram36_left_eq : splitChild? row27034Orientation.signs box27034_9_gram36_run0 0 0 4 6 (-184461637789601) false = box27034_9_gram36_left := by decide +kernel

private def box27034_9_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram36_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27034_9_gram36_right : Option (Grid 12) := box27034_9_gram36_rightRows.map Grid.ofRows
private theorem box27034_9_gram36_right_eq : splitChild? row27034Orientation.signs box27034_9_gram36_run0 0 0 4 6 (-184461637789601) true = box27034_9_gram36_right := by decide +kernel

private def box27034_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram36_left.bind (run row27034Orientation.signs 6 0x9064906292b0b96090b4b964))).map Grid.toRows)
private def box27034_9_gram37_run0 : Option (Grid 12) := box27034_9_gram37_run0Rows.map Grid.ofRows
private theorem box27034_9_gram37_run0_eq : (box27034_9_gram36_left.bind (run row27034Orientation.signs 6 0x9064906292b0b96090b4b964)) = box27034_9_gram37_run0 := by decide +kernel

private theorem box27034_9_gram37_run : box27034_9_gram36_left.bind (run row27034Orientation.signs 6 0x9064906292b0b96090b4b964) = box27034_9_gram37_run0 :=
  box27034_9_gram37_run0_eq

def box27034_9_gram37 : Tree 12 := .close 6 0x9064906292b0b96090b4b964
private theorem box27034_9_gram37_checked : box27034_9_gram37.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram36_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram37_run (by decide +kernel)

private def box27034_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram36_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460))).map Grid.toRows)
private def box27034_9_gram38_run0 : Option (Grid 12) := box27034_9_gram38_run0Rows.map Grid.ofRows
private theorem box27034_9_gram38_run0_eq : (box27034_9_gram36_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460)) = box27034_9_gram38_run0 := by decide +kernel

private theorem box27034_9_gram38_run : box27034_9_gram36_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460) = box27034_9_gram38_run0 :=
  box27034_9_gram38_run0_eq

def box27034_9_gram38 : Tree 12 := .close 5 0x429692b4b96442b0b460
private theorem box27034_9_gram38_checked : box27034_9_gram38.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram36_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram38_run (by decide +kernel)

def box27034_9_gram36 : Tree 12 := .split 2 0xb460b260 4 6 (-184461637789601) box27034_9_gram37 box27034_9_gram38
private theorem box27034_9_gram36_checked : box27034_9_gram36.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram32_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram36_run box27034_9_gram36_left_eq box27034_9_gram36_right_eq box27034_9_gram37_checked box27034_9_gram38_checked

def box27034_9_gram32 : Tree 12 := .split 6 0x9043936463406310614061b0 0 11 (-3993745727006) box27034_9_gram33 box27034_9_gram36
private theorem box27034_9_gram32_checked : box27034_9_gram32.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram30_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram32_run box27034_9_gram32_left_eq box27034_9_gram32_right_eq box27034_9_gram33_checked box27034_9_gram36_checked

def box27034_9_gram30 : Tree 12 := .split 1 0xb496 0 6 (56583722656138) box27034_9_gram31 box27034_9_gram32
private theorem box27034_9_gram30_checked : box27034_9_gram30.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram29_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram30_run box27034_9_gram30_left_eq box27034_9_gram30_right_eq box27034_9_gram31_checked box27034_9_gram32_checked

private theorem box27034_9_gram39_run : box27034_9_gram29_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram29_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram29_right

private def box27034_9_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram29_right 0 0 0 6 (56583722656138) false).map Grid.toRows)
private def box27034_9_gram39_left : Option (Grid 12) := box27034_9_gram39_leftRows.map Grid.ofRows
private theorem box27034_9_gram39_left_eq : splitChild? row27034Orientation.signs box27034_9_gram29_right 0 0 0 6 (56583722656138) false = box27034_9_gram39_left := by decide +kernel

private def box27034_9_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram29_right 0 0 0 6 (56583722656138) true).map Grid.toRows)
private def box27034_9_gram39_right : Option (Grid 12) := box27034_9_gram39_rightRows.map Grid.ofRows
private theorem box27034_9_gram39_right_eq : splitChild? row27034Orientation.signs box27034_9_gram29_right 0 0 0 6 (56583722656138) true = box27034_9_gram39_right := by decide +kernel

private def box27034_9_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram39_left.bind (run row27034Orientation.signs 6 0xb496b460b94064b990b6b460))).map Grid.toRows)
private def box27034_9_gram40_run0 : Option (Grid 12) := box27034_9_gram40_run0Rows.map Grid.ofRows
private theorem box27034_9_gram40_run0_eq : (box27034_9_gram39_left.bind (run row27034Orientation.signs 6 0xb496b460b94064b990b6b460)) = box27034_9_gram40_run0 := by decide +kernel

private theorem box27034_9_gram40_run : box27034_9_gram39_left.bind (run row27034Orientation.signs 6 0xb496b460b94064b990b6b460) = box27034_9_gram40_run0 :=
  box27034_9_gram40_run0_eq

def box27034_9_gram40 : Tree 12 := .close 6 0xb496b460b94064b990b6b460
private theorem box27034_9_gram40_checked : box27034_9_gram40.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram39_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram40_run (by decide +kernel)

private def box27034_9_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram39_right.bind (run row27034Orientation.signs 5 0x904393646340631061b0))).map Grid.toRows)
private def box27034_9_gram41_run0 : Option (Grid 12) := box27034_9_gram41_run0Rows.map Grid.ofRows
private theorem box27034_9_gram41_run0_eq : (box27034_9_gram39_right.bind (run row27034Orientation.signs 5 0x904393646340631061b0)) = box27034_9_gram41_run0 := by decide +kernel

private theorem box27034_9_gram41_run : box27034_9_gram39_right.bind (run row27034Orientation.signs 5 0x904393646340631061b0) = box27034_9_gram41_run0 :=
  box27034_9_gram41_run0_eq

private def box27034_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram41_run0 0 0 0 11 (-3993745727006) false).map Grid.toRows)
private def box27034_9_gram41_left : Option (Grid 12) := box27034_9_gram41_leftRows.map Grid.ofRows
private theorem box27034_9_gram41_left_eq : splitChild? row27034Orientation.signs box27034_9_gram41_run0 0 0 0 11 (-3993745727006) false = box27034_9_gram41_left := by decide +kernel

private def box27034_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram41_run0 0 0 0 11 (-3993745727006) true).map Grid.toRows)
private def box27034_9_gram41_right : Option (Grid 12) := box27034_9_gram41_rightRows.map Grid.ofRows
private theorem box27034_9_gram41_right_eq : splitChild? row27034Orientation.signs box27034_9_gram41_run0 0 0 0 11 (-3993745727006) true = box27034_9_gram41_right := by decide +kernel

private def box27034_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram41_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_9_gram42_run0 : Option (Grid 12) := box27034_9_gram42_run0Rows.map Grid.ofRows
private theorem box27034_9_gram42_run0_eq : (box27034_9_gram41_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_9_gram42_run0 := by decide +kernel

private theorem box27034_9_gram42_run : box27034_9_gram41_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_9_gram42_run0 :=
  box27034_9_gram42_run0_eq

private def box27034_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram42_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27034_9_gram42_left : Option (Grid 12) := box27034_9_gram42_leftRows.map Grid.ofRows
private theorem box27034_9_gram42_left_eq : splitChild? row27034Orientation.signs box27034_9_gram42_run0 0 0 4 6 (-138420428953119) false = box27034_9_gram42_left := by decide +kernel

private def box27034_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram42_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27034_9_gram42_right : Option (Grid 12) := box27034_9_gram42_rightRows.map Grid.ofRows
private theorem box27034_9_gram42_right_eq : splitChild? row27034Orientation.signs box27034_9_gram42_run0 0 0 4 6 (-138420428953119) true = box27034_9_gram42_right := by decide +kernel

private def box27034_9_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram42_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460))).map Grid.toRows)
private def box27034_9_gram43_run0 : Option (Grid 12) := box27034_9_gram43_run0Rows.map Grid.ofRows
private theorem box27034_9_gram43_run0_eq : (box27034_9_gram42_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460)) = box27034_9_gram43_run0 := by decide +kernel

private theorem box27034_9_gram43_run : box27034_9_gram42_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460) = box27034_9_gram43_run0 :=
  box27034_9_gram43_run0_eq

def box27034_9_gram43 : Tree 12 := .close 7 0x9064906292b0b96090b4b964b460
private theorem box27034_9_gram43_checked : box27034_9_gram43.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram42_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram43_run (by decide +kernel)

private def box27034_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram42_right.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460))).map Grid.toRows)
private def box27034_9_gram44_run0 : Option (Grid 12) := box27034_9_gram44_run0Rows.map Grid.ofRows
private theorem box27034_9_gram44_run0_eq : (box27034_9_gram42_right.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460)) = box27034_9_gram44_run0 := by decide +kernel

private theorem box27034_9_gram44_run : box27034_9_gram42_right.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460) = box27034_9_gram44_run0 :=
  box27034_9_gram44_run0_eq

def box27034_9_gram44 : Tree 12 := .close 5 0x906292b090b4b964b460
private theorem box27034_9_gram44_checked : box27034_9_gram44.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram42_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram44_run (by decide +kernel)

def box27034_9_gram42 : Tree 12 := .split 1 0xb260 4 6 (-138420428953119) box27034_9_gram43 box27034_9_gram44
private theorem box27034_9_gram42_checked : box27034_9_gram42.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram41_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram42_run box27034_9_gram42_left_eq box27034_9_gram42_right_eq box27034_9_gram43_checked box27034_9_gram44_checked

private def box27034_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram41_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96332b0b34042b0b460b260))).map Grid.toRows)
private def box27034_9_gram45_run0 : Option (Grid 12) := box27034_9_gram45_run0Rows.map Grid.ofRows
private theorem box27034_9_gram45_run0_eq : (box27034_9_gram41_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96332b0b34042b0b460b260)) = box27034_9_gram45_run0 := by decide +kernel

private theorem box27034_9_gram45_run : box27034_9_gram41_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96332b0b34042b0b460b260) = box27034_9_gram45_run0 :=
  box27034_9_gram45_run0_eq

def box27034_9_gram45 : Tree 12 := .close 9 0x6420429692b3b96332b0b34042b0b460b260
private theorem box27034_9_gram45_checked : box27034_9_gram45.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram41_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram45_run (by decide +kernel)

def box27034_9_gram41 : Tree 12 := .split 5 0x904393646340631061b0 0 11 (-3993745727006) box27034_9_gram42 box27034_9_gram45
private theorem box27034_9_gram41_checked : box27034_9_gram41.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram39_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram41_run box27034_9_gram41_left_eq box27034_9_gram41_right_eq box27034_9_gram42_checked box27034_9_gram45_checked

def box27034_9_gram39 : Tree 12 := .split 0 0x0 0 6 (56583722656138) box27034_9_gram40 box27034_9_gram41
private theorem box27034_9_gram39_checked : box27034_9_gram39.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram29_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram39_run box27034_9_gram39_left_eq box27034_9_gram39_right_eq box27034_9_gram40_checked box27034_9_gram41_checked

def box27034_9_gram29 : Tree 12 := .split 1 0xb410 4 6 (-161441033371360) box27034_9_gram30 box27034_9_gram39
private theorem box27034_9_gram29_checked : box27034_9_gram29.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram29_run box27034_9_gram29_left_eq box27034_9_gram29_right_eq box27034_9_gram30_checked box27034_9_gram39_checked

def box27034_9_gram7 : Tree 12 := .split 2 0x90626140 0 11 (-27491077719767) box27034_9_gram8 box27034_9_gram29
private theorem box27034_9_gram7_checked : box27034_9_gram7.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram7_run box27034_9_gram7_left_eq box27034_9_gram7_right_eq box27034_9_gram8_checked box27034_9_gram29_checked

private theorem box27034_9_gram46_run : box27034_9_gram6_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram6_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram6_right

private def box27034_9_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram6_right 0 0 0 11 (-27491077719767) false).map Grid.toRows)
private def box27034_9_gram46_left : Option (Grid 12) := box27034_9_gram46_leftRows.map Grid.ofRows
private theorem box27034_9_gram46_left_eq : splitChild? row27034Orientation.signs box27034_9_gram6_right 0 0 0 11 (-27491077719767) false = box27034_9_gram46_left := by decide +kernel

private def box27034_9_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram6_right 0 0 0 11 (-27491077719767) true).map Grid.toRows)
private def box27034_9_gram46_right : Option (Grid 12) := box27034_9_gram46_rightRows.map Grid.ofRows
private theorem box27034_9_gram46_right_eq : splitChild? row27034Orientation.signs box27034_9_gram6_right 0 0 0 11 (-27491077719767) true = box27034_9_gram46_right := by decide +kernel

private def box27034_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram46_left.bind (run row27034Orientation.signs 7 0xb14060b2b460b26060b261b0b410))).map Grid.toRows)
private def box27034_9_gram47_run0 : Option (Grid 12) := box27034_9_gram47_run0Rows.map Grid.ofRows
private theorem box27034_9_gram47_run0_eq : (box27034_9_gram46_left.bind (run row27034Orientation.signs 7 0xb14060b2b460b26060b261b0b410)) = box27034_9_gram47_run0 := by decide +kernel

private theorem box27034_9_gram47_run : box27034_9_gram46_left.bind (run row27034Orientation.signs 7 0xb14060b2b460b26060b261b0b410) = box27034_9_gram47_run0 :=
  box27034_9_gram47_run0_eq

private def box27034_9_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram47_run0 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box27034_9_gram47_left : Option (Grid 12) := box27034_9_gram47_leftRows.map Grid.ofRows
private theorem box27034_9_gram47_left_eq : splitChild? row27034Orientation.signs box27034_9_gram47_run0 0 0 4 6 (-161441033371360) false = box27034_9_gram47_left := by decide +kernel

private def box27034_9_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram47_run0 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box27034_9_gram47_right : Option (Grid 12) := box27034_9_gram47_rightRows.map Grid.ofRows
private theorem box27034_9_gram47_right_eq : splitChild? row27034Orientation.signs box27034_9_gram47_run0 0 0 4 6 (-161441033371360) true = box27034_9_gram47_right := by decide +kernel

private def box27034_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram47_left.bind (run row27034Orientation.signs 20 0x906292b1b26191b02160b940614090b460b29062b261b14092b690b6b96460b2b261b46021606140))).map Grid.toRows)
private def box27034_9_gram48_run0 : Option (Grid 12) := box27034_9_gram48_run0Rows.map Grid.ofRows
private theorem box27034_9_gram48_run0_eq : (box27034_9_gram47_left.bind (run row27034Orientation.signs 20 0x906292b1b26191b02160b940614090b460b29062b261b14092b690b6b96460b2b261b46021606140)) = box27034_9_gram48_run0 := by decide +kernel

private theorem box27034_9_gram48_run : box27034_9_gram47_left.bind (run row27034Orientation.signs 20 0x906292b1b26191b02160b940614090b460b29062b261b14092b690b6b96460b2b261b46021606140) = box27034_9_gram48_run0 :=
  box27034_9_gram48_run0_eq

def box27034_9_gram48 : Tree 12 := .close 20 0x906292b1b26191b02160b940614090b460b29062b261b14092b690b6b96460b2b261b46021606140
private theorem box27034_9_gram48_checked : box27034_9_gram48.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram47_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram48_run (by decide +kernel)

private def box27034_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram47_right.bind (run row27034Orientation.signs 4 0x9043936463106140))).map Grid.toRows)
private def box27034_9_gram49_run0 : Option (Grid 12) := box27034_9_gram49_run0Rows.map Grid.ofRows
private theorem box27034_9_gram49_run0_eq : (box27034_9_gram47_right.bind (run row27034Orientation.signs 4 0x9043936463106140)) = box27034_9_gram49_run0 := by decide +kernel

private theorem box27034_9_gram49_run : box27034_9_gram47_right.bind (run row27034Orientation.signs 4 0x9043936463106140) = box27034_9_gram49_run0 :=
  box27034_9_gram49_run0_eq

private def box27034_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram49_run0 0 0 0 11 (-50988409712528) false).map Grid.toRows)
private def box27034_9_gram49_left : Option (Grid 12) := box27034_9_gram49_leftRows.map Grid.ofRows
private theorem box27034_9_gram49_left_eq : splitChild? row27034Orientation.signs box27034_9_gram49_run0 0 0 0 11 (-50988409712528) false = box27034_9_gram49_left := by decide +kernel

private def box27034_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram49_run0 0 0 0 11 (-50988409712528) true).map Grid.toRows)
private def box27034_9_gram49_right : Option (Grid 12) := box27034_9_gram49_rightRows.map Grid.ofRows
private theorem box27034_9_gram49_right_eq : splitChild? row27034Orientation.signs box27034_9_gram49_run0 0 0 0 11 (-50988409712528) true = box27034_9_gram49_right := by decide +kernel

private def box27034_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram49_left.bind (run row27034Orientation.signs 18 0x906460b2906292b1b26191b02160b140614090b4b96460b2b26161b021b0b460b140b410))).map Grid.toRows)
private def box27034_9_gram50_run0 : Option (Grid 12) := box27034_9_gram50_run0Rows.map Grid.ofRows
private theorem box27034_9_gram50_run0_eq : (box27034_9_gram49_left.bind (run row27034Orientation.signs 18 0x906460b2906292b1b26191b02160b140614090b4b96460b2b26161b021b0b460b140b410)) = box27034_9_gram50_run0 := by decide +kernel

private theorem box27034_9_gram50_run : box27034_9_gram49_left.bind (run row27034Orientation.signs 18 0x906460b2906292b1b26191b02160b140614090b4b96460b2b26161b021b0b460b140b410) = box27034_9_gram50_run0 :=
  box27034_9_gram50_run0_eq

def box27034_9_gram50 : Tree 12 := .close 18 0x906460b2906292b1b26191b02160b140614090b4b96460b2b26161b021b0b460b140b410
private theorem box27034_9_gram50_checked : box27034_9_gram50.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram49_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram50_run (by decide +kernel)

private def box27034_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram49_right.bind (run row27034Orientation.signs 5 0x90b6b96421b0b260b410))).map Grid.toRows)
private def box27034_9_gram51_run0 : Option (Grid 12) := box27034_9_gram51_run0Rows.map Grid.ofRows
private theorem box27034_9_gram51_run0_eq : (box27034_9_gram49_right.bind (run row27034Orientation.signs 5 0x90b6b96421b0b260b410)) = box27034_9_gram51_run0 := by decide +kernel

private theorem box27034_9_gram51_run : box27034_9_gram49_right.bind (run row27034Orientation.signs 5 0x90b6b96421b0b260b410) = box27034_9_gram51_run0 :=
  box27034_9_gram51_run0_eq

private def box27034_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram51_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27034_9_gram51_left : Option (Grid 12) := box27034_9_gram51_leftRows.map Grid.ofRows
private theorem box27034_9_gram51_left_eq : splitChild? row27034Orientation.signs box27034_9_gram51_run0 0 0 4 6 (-138420428953119) false = box27034_9_gram51_left := by decide +kernel

private def box27034_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram51_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27034_9_gram51_right : Option (Grid 12) := box27034_9_gram51_rightRows.map Grid.ofRows
private theorem box27034_9_gram51_right_eq : splitChild? row27034Orientation.signs box27034_9_gram51_run0 0 0 4 6 (-138420428953119) true = box27034_9_gram51_right := by decide +kernel

private def box27034_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram51_left.bind (run row27034Orientation.signs 10 0x9062923191b0321090b4b9649364b46021606340))).map Grid.toRows)
private def box27034_9_gram52_run0 : Option (Grid 12) := box27034_9_gram52_run0Rows.map Grid.ofRows
private theorem box27034_9_gram52_run0_eq : (box27034_9_gram51_left.bind (run row27034Orientation.signs 10 0x9062923191b0321090b4b9649364b46021606340)) = box27034_9_gram52_run0 := by decide +kernel

private theorem box27034_9_gram52_run : box27034_9_gram51_left.bind (run row27034Orientation.signs 10 0x9062923191b0321090b4b9649364b46021606340) = box27034_9_gram52_run0 :=
  box27034_9_gram52_run0_eq

def box27034_9_gram52 : Tree 12 := .close 10 0x9062923191b0321090b4b9649364b46021606340
private theorem box27034_9_gram52_checked : box27034_9_gram52.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram51_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram52_run (by decide +kernel)

private def box27034_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram51_right.bind (run row27034Orientation.signs 6 0x60949064906292b690b4b964))).map Grid.toRows)
private def box27034_9_gram53_run0 : Option (Grid 12) := box27034_9_gram53_run0Rows.map Grid.ofRows
private theorem box27034_9_gram53_run0_eq : (box27034_9_gram51_right.bind (run row27034Orientation.signs 6 0x60949064906292b690b4b964)) = box27034_9_gram53_run0 := by decide +kernel

private theorem box27034_9_gram53_run : box27034_9_gram51_right.bind (run row27034Orientation.signs 6 0x60949064906292b690b4b964) = box27034_9_gram53_run0 :=
  box27034_9_gram53_run0_eq

def box27034_9_gram53 : Tree 12 := .close 6 0x60949064906292b690b4b964
private theorem box27034_9_gram53_checked : box27034_9_gram53.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram51_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram53_run (by decide +kernel)

def box27034_9_gram51 : Tree 12 := .split 5 0x90b6b96421b0b260b410 4 6 (-138420428953119) box27034_9_gram52 box27034_9_gram53
private theorem box27034_9_gram51_checked : box27034_9_gram51.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram49_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram51_run box27034_9_gram51_left_eq box27034_9_gram51_right_eq box27034_9_gram52_checked box27034_9_gram53_checked

def box27034_9_gram49 : Tree 12 := .split 4 0x9043936463106140 0 11 (-50988409712528) box27034_9_gram50 box27034_9_gram51
private theorem box27034_9_gram49_checked : box27034_9_gram49.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram47_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram49_run box27034_9_gram49_left_eq box27034_9_gram49_right_eq box27034_9_gram50_checked box27034_9_gram51_checked

def box27034_9_gram47 : Tree 12 := .split 7 0xb14060b2b460b26060b261b0b410 4 6 (-161441033371360) box27034_9_gram48 box27034_9_gram49
private theorem box27034_9_gram47_checked : box27034_9_gram47.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram46_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram47_run box27034_9_gram47_left_eq box27034_9_gram47_right_eq box27034_9_gram48_checked box27034_9_gram49_checked

private def box27034_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram46_right.bind (run row27034Orientation.signs 2 0x60b2b410))).map Grid.toRows)
private def box27034_9_gram54_run0 : Option (Grid 12) := box27034_9_gram54_run0Rows.map Grid.ofRows
private theorem box27034_9_gram54_run0_eq : (box27034_9_gram46_right.bind (run row27034Orientation.signs 2 0x60b2b410)) = box27034_9_gram54_run0 := by decide +kernel

private theorem box27034_9_gram54_run : box27034_9_gram46_right.bind (run row27034Orientation.signs 2 0x60b2b410) = box27034_9_gram54_run0 :=
  box27034_9_gram54_run0_eq

private def box27034_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram54_run0 0 0 4 6 (-161441033371360) false).map Grid.toRows)
private def box27034_9_gram54_left : Option (Grid 12) := box27034_9_gram54_leftRows.map Grid.ofRows
private theorem box27034_9_gram54_left_eq : splitChild? row27034Orientation.signs box27034_9_gram54_run0 0 0 4 6 (-161441033371360) false = box27034_9_gram54_left := by decide +kernel

private def box27034_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram54_run0 0 0 4 6 (-161441033371360) true).map Grid.toRows)
private def box27034_9_gram54_right : Option (Grid 12) := box27034_9_gram54_rightRows.map Grid.ofRows
private theorem box27034_9_gram54_right_eq : splitChild? row27034Orientation.signs box27034_9_gram54_run0 0 0 4 6 (-161441033371360) true = box27034_9_gram54_right := by decide +kernel

private def box27034_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram54_left.bind (run row27034Orientation.signs 3 0x42b6b4966394))).map Grid.toRows)
private def box27034_9_gram55_run0 : Option (Grid 12) := box27034_9_gram55_run0Rows.map Grid.ofRows
private theorem box27034_9_gram55_run0_eq : (box27034_9_gram54_left.bind (run row27034Orientation.signs 3 0x42b6b4966394)) = box27034_9_gram55_run0 := by decide +kernel

private theorem box27034_9_gram55_run : box27034_9_gram54_left.bind (run row27034Orientation.signs 3 0x42b6b4966394) = box27034_9_gram55_run0 :=
  box27034_9_gram55_run0_eq

private def box27034_9_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram55_run0 0 0 0 6 (122496047310152) false).map Grid.toRows)
private def box27034_9_gram55_left : Option (Grid 12) := box27034_9_gram55_leftRows.map Grid.ofRows
private theorem box27034_9_gram55_left_eq : splitChild? row27034Orientation.signs box27034_9_gram55_run0 0 0 0 6 (122496047310152) false = box27034_9_gram55_left := by decide +kernel

private def box27034_9_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram55_run0 0 0 0 6 (122496047310152) true).map Grid.toRows)
private def box27034_9_gram55_right : Option (Grid 12) := box27034_9_gram55_rightRows.map Grid.ofRows
private theorem box27034_9_gram55_right_eq : splitChild? row27034Orientation.signs box27034_9_gram55_run0 0 0 0 6 (122496047310152) true = box27034_9_gram55_right := by decide +kernel

private def box27034_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram55_left.bind (run row27034Orientation.signs 2 0x93646340))).map Grid.toRows)
private def box27034_9_gram56_run0 : Option (Grid 12) := box27034_9_gram56_run0Rows.map Grid.ofRows
private theorem box27034_9_gram56_run0_eq : (box27034_9_gram55_left.bind (run row27034Orientation.signs 2 0x93646340)) = box27034_9_gram56_run0 := by decide +kernel

private theorem box27034_9_gram56_run : box27034_9_gram55_left.bind (run row27034Orientation.signs 2 0x93646340) = box27034_9_gram56_run0 :=
  box27034_9_gram56_run0_eq

private def box27034_9_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram56_run0 0 0 0 11 (-3993745727006) false).map Grid.toRows)
private def box27034_9_gram56_left : Option (Grid 12) := box27034_9_gram56_leftRows.map Grid.ofRows
private theorem box27034_9_gram56_left_eq : splitChild? row27034Orientation.signs box27034_9_gram56_run0 0 0 0 11 (-3993745727006) false = box27034_9_gram56_left := by decide +kernel

private def box27034_9_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram56_run0 0 0 0 11 (-3993745727006) true).map Grid.toRows)
private def box27034_9_gram56_right : Option (Grid 12) := box27034_9_gram56_rightRows.map Grid.ofRows
private theorem box27034_9_gram56_right_eq : splitChild? row27034Orientation.signs box27034_9_gram56_run0 0 0 0 11 (-3993745727006) true = box27034_9_gram56_right := by decide +kernel

private def box27034_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram56_left.bind (run row27034Orientation.signs 5 0x42b061b021b0b260b410))).map Grid.toRows)
private def box27034_9_gram57_run0 : Option (Grid 12) := box27034_9_gram57_run0Rows.map Grid.ofRows
private theorem box27034_9_gram57_run0_eq : (box27034_9_gram56_left.bind (run row27034Orientation.signs 5 0x42b061b021b0b260b410)) = box27034_9_gram57_run0 := by decide +kernel

private theorem box27034_9_gram57_run : box27034_9_gram56_left.bind (run row27034Orientation.signs 5 0x42b061b021b0b260b410) = box27034_9_gram57_run0 :=
  box27034_9_gram57_run0_eq

private def box27034_9_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram57_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27034_9_gram57_left : Option (Grid 12) := box27034_9_gram57_leftRows.map Grid.ofRows
private theorem box27034_9_gram57_left_eq : splitChild? row27034Orientation.signs box27034_9_gram57_run0 0 0 4 6 (-184461637789601) false = box27034_9_gram57_left := by decide +kernel

private def box27034_9_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram57_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27034_9_gram57_right : Option (Grid 12) := box27034_9_gram57_rightRows.map Grid.ofRows
private theorem box27034_9_gram57_right_eq : splitChild? row27034Orientation.signs box27034_9_gram57_run0 0 0 4 6 (-184461637789601) true = box27034_9_gram57_right := by decide +kernel

private def box27034_9_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram57_left.bind (run row27034Orientation.signs 8 0x429692b4b964423142b0b46021606140))).map Grid.toRows)
private def box27034_9_gram58_run0 : Option (Grid 12) := box27034_9_gram58_run0Rows.map Grid.ofRows
private theorem box27034_9_gram58_run0_eq : (box27034_9_gram57_left.bind (run row27034Orientation.signs 8 0x429692b4b964423142b0b46021606140)) = box27034_9_gram58_run0 := by decide +kernel

private theorem box27034_9_gram58_run : box27034_9_gram57_left.bind (run row27034Orientation.signs 8 0x429692b4b964423142b0b46021606140) = box27034_9_gram58_run0 :=
  box27034_9_gram58_run0_eq

def box27034_9_gram58 : Tree 12 := .close 8 0x429692b4b964423142b0b46021606140
private theorem box27034_9_gram58_checked : box27034_9_gram58.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram57_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram58_run (by decide +kernel)

private def box27034_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram57_right.bind (run row27034Orientation.signs 6 0x9062924090b4b96490636340))).map Grid.toRows)
private def box27034_9_gram59_run0 : Option (Grid 12) := box27034_9_gram59_run0Rows.map Grid.ofRows
private theorem box27034_9_gram59_run0_eq : (box27034_9_gram57_right.bind (run row27034Orientation.signs 6 0x9062924090b4b96490636340)) = box27034_9_gram59_run0 := by decide +kernel

private theorem box27034_9_gram59_run : box27034_9_gram57_right.bind (run row27034Orientation.signs 6 0x9062924090b4b96490636340) = box27034_9_gram59_run0 :=
  box27034_9_gram59_run0_eq

def box27034_9_gram59 : Tree 12 := .close 6 0x9062924090b4b96490636340
private theorem box27034_9_gram59_checked : box27034_9_gram59.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram57_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram59_run (by decide +kernel)

def box27034_9_gram57 : Tree 12 := .split 5 0x42b061b021b0b260b410 4 6 (-184461637789601) box27034_9_gram58 box27034_9_gram59
private theorem box27034_9_gram57_checked : box27034_9_gram57.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram56_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram57_run box27034_9_gram57_left_eq box27034_9_gram57_right_eq box27034_9_gram58_checked box27034_9_gram59_checked

private def box27034_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram56_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_9_gram60_run0 : Option (Grid 12) := box27034_9_gram60_run0Rows.map Grid.ofRows
private theorem box27034_9_gram60_run0_eq : (box27034_9_gram56_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_9_gram60_run0 := by decide +kernel

private theorem box27034_9_gram60_run : box27034_9_gram56_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_9_gram60_run0 :=
  box27034_9_gram60_run0_eq

private def box27034_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram60_run0 0 0 4 6 (-184461637789601) false).map Grid.toRows)
private def box27034_9_gram60_left : Option (Grid 12) := box27034_9_gram60_leftRows.map Grid.ofRows
private theorem box27034_9_gram60_left_eq : splitChild? row27034Orientation.signs box27034_9_gram60_run0 0 0 4 6 (-184461637789601) false = box27034_9_gram60_left := by decide +kernel

private def box27034_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram60_run0 0 0 4 6 (-184461637789601) true).map Grid.toRows)
private def box27034_9_gram60_right : Option (Grid 12) := box27034_9_gram60_rightRows.map Grid.ofRows
private theorem box27034_9_gram60_right_eq : splitChild? row27034Orientation.signs box27034_9_gram60_run0 0 0 4 6 (-184461637789601) true = box27034_9_gram60_right := by decide +kernel

private def box27034_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram60_left.bind (run row27034Orientation.signs 7 0xb094b964906292b6b496b964b460))).map Grid.toRows)
private def box27034_9_gram61_run0 : Option (Grid 12) := box27034_9_gram61_run0Rows.map Grid.ofRows
private theorem box27034_9_gram61_run0_eq : (box27034_9_gram60_left.bind (run row27034Orientation.signs 7 0xb094b964906292b6b496b964b460)) = box27034_9_gram61_run0 := by decide +kernel

private theorem box27034_9_gram61_run : box27034_9_gram60_left.bind (run row27034Orientation.signs 7 0xb094b964906292b6b496b964b460) = box27034_9_gram61_run0 :=
  box27034_9_gram61_run0_eq

def box27034_9_gram61 : Tree 12 := .close 7 0xb094b964906292b6b496b964b460
private theorem box27034_9_gram61_checked : box27034_9_gram61.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram60_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram61_run (by decide +kernel)

private def box27034_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram60_right.bind (run row27034Orientation.signs 8 0x9062924090b4b964906342b0b4606340))).map Grid.toRows)
private def box27034_9_gram62_run0 : Option (Grid 12) := box27034_9_gram62_run0Rows.map Grid.ofRows
private theorem box27034_9_gram62_run0_eq : (box27034_9_gram60_right.bind (run row27034Orientation.signs 8 0x9062924090b4b964906342b0b4606340)) = box27034_9_gram62_run0 := by decide +kernel

private theorem box27034_9_gram62_run : box27034_9_gram60_right.bind (run row27034Orientation.signs 8 0x9062924090b4b964906342b0b4606340) = box27034_9_gram62_run0 :=
  box27034_9_gram62_run0_eq

def box27034_9_gram62 : Tree 12 := .close 8 0x9062924090b4b964906342b0b4606340
private theorem box27034_9_gram62_checked : box27034_9_gram62.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram60_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram62_run (by decide +kernel)

def box27034_9_gram60 : Tree 12 := .split 1 0xb260 4 6 (-184461637789601) box27034_9_gram61 box27034_9_gram62
private theorem box27034_9_gram60_checked : box27034_9_gram60.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram56_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram60_run box27034_9_gram60_left_eq box27034_9_gram60_right_eq box27034_9_gram61_checked box27034_9_gram62_checked

def box27034_9_gram56 : Tree 12 := .split 2 0x93646340 0 11 (-3993745727006) box27034_9_gram57 box27034_9_gram60
private theorem box27034_9_gram56_checked : box27034_9_gram56.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram55_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram56_run box27034_9_gram56_left_eq box27034_9_gram56_right_eq box27034_9_gram57_checked box27034_9_gram60_checked

private def box27034_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram55_right.bind (run row27034Orientation.signs 9 0x90622160614090b6b96460b261b0b460b260))).map Grid.toRows)
private def box27034_9_gram63_run0 : Option (Grid 12) := box27034_9_gram63_run0Rows.map Grid.ofRows
private theorem box27034_9_gram63_run0_eq : (box27034_9_gram55_right.bind (run row27034Orientation.signs 9 0x90622160614090b6b96460b261b0b460b260)) = box27034_9_gram63_run0 := by decide +kernel

private theorem box27034_9_gram63_run : box27034_9_gram55_right.bind (run row27034Orientation.signs 9 0x90622160614090b6b96460b261b0b460b260) = box27034_9_gram63_run0 :=
  box27034_9_gram63_run0_eq

private def box27034_9_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram63_run0 0 0 0 11 (-3993745727006) false).map Grid.toRows)
private def box27034_9_gram63_left : Option (Grid 12) := box27034_9_gram63_leftRows.map Grid.ofRows
private theorem box27034_9_gram63_left_eq : splitChild? row27034Orientation.signs box27034_9_gram63_run0 0 0 0 11 (-3993745727006) false = box27034_9_gram63_left := by decide +kernel

private def box27034_9_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram63_run0 0 0 0 11 (-3993745727006) true).map Grid.toRows)
private def box27034_9_gram63_right : Option (Grid 12) := box27034_9_gram63_rightRows.map Grid.ofRows
private theorem box27034_9_gram63_right_eq : splitChild? row27034Orientation.signs box27034_9_gram63_run0 0 0 0 11 (-3993745727006) true = box27034_9_gram63_right := by decide +kernel

private def box27034_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram63_left.bind (run row27034Orientation.signs 13 0x209692b490b4b964b261423164b042b061b021b0b460b140b410))).map Grid.toRows)
private def box27034_9_gram64_run0 : Option (Grid 12) := box27034_9_gram64_run0Rows.map Grid.ofRows
private theorem box27034_9_gram64_run0_eq : (box27034_9_gram63_left.bind (run row27034Orientation.signs 13 0x209692b490b4b964b261423164b042b061b021b0b460b140b410)) = box27034_9_gram64_run0 := by decide +kernel

private theorem box27034_9_gram64_run : box27034_9_gram63_left.bind (run row27034Orientation.signs 13 0x209692b490b4b964b261423164b042b061b021b0b460b140b410) = box27034_9_gram64_run0 :=
  box27034_9_gram64_run0_eq

def box27034_9_gram64 : Tree 12 := .close 13 0x209692b490b4b964b261423164b042b061b021b0b460b140b410
private theorem box27034_9_gram64_checked : box27034_9_gram64.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram63_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram64_run (by decide +kernel)

private def box27034_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram63_right.bind (run row27034Orientation.signs 9 0xb0949062b960924090b4b96442b0b260b410))).map Grid.toRows)
private def box27034_9_gram65_run0 : Option (Grid 12) := box27034_9_gram65_run0Rows.map Grid.ofRows
private theorem box27034_9_gram65_run0_eq : (box27034_9_gram63_right.bind (run row27034Orientation.signs 9 0xb0949062b960924090b4b96442b0b260b410)) = box27034_9_gram65_run0 := by decide +kernel

private theorem box27034_9_gram65_run : box27034_9_gram63_right.bind (run row27034Orientation.signs 9 0xb0949062b960924090b4b96442b0b260b410) = box27034_9_gram65_run0 :=
  box27034_9_gram65_run0_eq

def box27034_9_gram65 : Tree 12 := .close 9 0xb0949062b960924090b4b96442b0b260b410
private theorem box27034_9_gram65_checked : box27034_9_gram65.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram63_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram65_run (by decide +kernel)

def box27034_9_gram63 : Tree 12 := .split 9 0x90622160614090b6b96460b261b0b460b260 0 11 (-3993745727006) box27034_9_gram64 box27034_9_gram65
private theorem box27034_9_gram63_checked : box27034_9_gram63.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram55_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram63_run box27034_9_gram63_left_eq box27034_9_gram63_right_eq box27034_9_gram64_checked box27034_9_gram65_checked

def box27034_9_gram55 : Tree 12 := .split 3 0x42b6b4966394 0 6 (122496047310152) box27034_9_gram56 box27034_9_gram63
private theorem box27034_9_gram55_checked : box27034_9_gram55.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram54_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram55_run box27034_9_gram55_left_eq box27034_9_gram55_right_eq box27034_9_gram56_checked box27034_9_gram63_checked

private theorem box27034_9_gram66_run : box27034_9_gram54_right.bind (run row27034Orientation.signs 0 0x0) = box27034_9_gram54_right :=
  run_from_zero row27034Orientation.signs 0 box27034_9_gram54_right

private def box27034_9_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram54_right 0 0 0 6 (122496047310152) false).map Grid.toRows)
private def box27034_9_gram66_left : Option (Grid 12) := box27034_9_gram66_leftRows.map Grid.ofRows
private theorem box27034_9_gram66_left_eq : splitChild? row27034Orientation.signs box27034_9_gram54_right 0 0 0 6 (122496047310152) false = box27034_9_gram66_left := by decide +kernel

private def box27034_9_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram54_right 0 0 0 6 (122496047310152) true).map Grid.toRows)
private def box27034_9_gram66_right : Option (Grid 12) := box27034_9_gram66_rightRows.map Grid.ofRows
private theorem box27034_9_gram66_right_eq : splitChild? row27034Orientation.signs box27034_9_gram54_right 0 0 0 6 (122496047310152) true = box27034_9_gram66_right := by decide +kernel

private def box27034_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram66_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_9_gram67_run0 : Option (Grid 12) := box27034_9_gram67_run0Rows.map Grid.ofRows
private theorem box27034_9_gram67_run0_eq : (box27034_9_gram66_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_9_gram67_run0 := by decide +kernel

private theorem box27034_9_gram67_run : box27034_9_gram66_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_9_gram67_run0 :=
  box27034_9_gram67_run0_eq

private def box27034_9_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram67_run0 0 0 0 11 (-3993745727006) false).map Grid.toRows)
private def box27034_9_gram67_left : Option (Grid 12) := box27034_9_gram67_leftRows.map Grid.ofRows
private theorem box27034_9_gram67_left_eq : splitChild? row27034Orientation.signs box27034_9_gram67_run0 0 0 0 11 (-3993745727006) false = box27034_9_gram67_left := by decide +kernel

private def box27034_9_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram67_run0 0 0 0 11 (-3993745727006) true).map Grid.toRows)
private def box27034_9_gram67_right : Option (Grid 12) := box27034_9_gram67_rightRows.map Grid.ofRows
private theorem box27034_9_gram67_right_eq : splitChild? row27034Orientation.signs box27034_9_gram67_run0 0 0 0 11 (-3993745727006) true = box27034_9_gram67_right := by decide +kernel

private def box27034_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram67_left.bind (run row27034Orientation.signs 4 0x9364631061b0b260))).map Grid.toRows)
private def box27034_9_gram68_run0 : Option (Grid 12) := box27034_9_gram68_run0Rows.map Grid.ofRows
private theorem box27034_9_gram68_run0_eq : (box27034_9_gram67_left.bind (run row27034Orientation.signs 4 0x9364631061b0b260)) = box27034_9_gram68_run0 := by decide +kernel

private theorem box27034_9_gram68_run : box27034_9_gram67_left.bind (run row27034Orientation.signs 4 0x9364631061b0b260) = box27034_9_gram68_run0 :=
  box27034_9_gram68_run0_eq

private def box27034_9_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram68_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27034_9_gram68_left : Option (Grid 12) := box27034_9_gram68_leftRows.map Grid.ofRows
private theorem box27034_9_gram68_left_eq : splitChild? row27034Orientation.signs box27034_9_gram68_run0 0 0 4 6 (-138420428953119) false = box27034_9_gram68_left := by decide +kernel

private def box27034_9_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram68_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27034_9_gram68_right : Option (Grid 12) := box27034_9_gram68_rightRows.map Grid.ofRows
private theorem box27034_9_gram68_right_eq : splitChild? row27034Orientation.signs box27034_9_gram68_run0 0 0 4 6 (-138420428953119) true = box27034_9_gram68_right := by decide +kernel

private def box27034_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram68_left.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_9_gram69_run0 : Option (Grid 12) := box27034_9_gram69_run0Rows.map Grid.ofRows
private theorem box27034_9_gram69_run0_eq : (box27034_9_gram68_left.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340)) = box27034_9_gram69_run0 := by decide +kernel

private theorem box27034_9_gram69_run : box27034_9_gram68_left.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340) = box27034_9_gram69_run0 :=
  box27034_9_gram69_run0_eq

def box27034_9_gram69 : Tree 12 := .close 8 0x9064906292b690b4b9649063b4606340
private theorem box27034_9_gram69_checked : box27034_9_gram69.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram68_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram69_run (by decide +kernel)

private def box27034_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram68_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_9_gram70_run0 : Option (Grid 12) := box27034_9_gram70_run0Rows.map Grid.ofRows
private theorem box27034_9_gram70_run0_eq : (box27034_9_gram68_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340)) = box27034_9_gram70_run0 := by decide +kernel

private theorem box27034_9_gram70_run : box27034_9_gram68_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340) = box27034_9_gram70_run0 :=
  box27034_9_gram70_run0_eq

def box27034_9_gram70 : Tree 12 := .close 8 0x9064906292b690b4b9649063b4606340
private theorem box27034_9_gram70_checked : box27034_9_gram70.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram68_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram70_run (by decide +kernel)

def box27034_9_gram68 : Tree 12 := .split 4 0x9364631061b0b260 4 6 (-138420428953119) box27034_9_gram69 box27034_9_gram70
private theorem box27034_9_gram68_checked : box27034_9_gram68.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram67_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram68_run box27034_9_gram68_left_eq box27034_9_gram68_right_eq box27034_9_gram69_checked box27034_9_gram70_checked

private def box27034_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram67_right.bind (run row27034Orientation.signs 5 0x93646310614061b0b260))).map Grid.toRows)
private def box27034_9_gram71_run0 : Option (Grid 12) := box27034_9_gram71_run0Rows.map Grid.ofRows
private theorem box27034_9_gram71_run0_eq : (box27034_9_gram67_right.bind (run row27034Orientation.signs 5 0x93646310614061b0b260)) = box27034_9_gram71_run0 := by decide +kernel

private theorem box27034_9_gram71_run : box27034_9_gram67_right.bind (run row27034Orientation.signs 5 0x93646310614061b0b260) = box27034_9_gram71_run0 :=
  box27034_9_gram71_run0_eq

private def box27034_9_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram71_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27034_9_gram71_left : Option (Grid 12) := box27034_9_gram71_leftRows.map Grid.ofRows
private theorem box27034_9_gram71_left_eq : splitChild? row27034Orientation.signs box27034_9_gram71_run0 0 0 4 6 (-138420428953119) false = box27034_9_gram71_left := by decide +kernel

private def box27034_9_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram71_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27034_9_gram71_right : Option (Grid 12) := box27034_9_gram71_rightRows.map Grid.ofRows
private theorem box27034_9_gram71_right_eq : splitChild? row27034Orientation.signs box27034_9_gram71_run0 0 0 4 6 (-138420428953119) true = box27034_9_gram71_right := by decide +kernel

private def box27034_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram71_left.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_9_gram72_run0 : Option (Grid 12) := box27034_9_gram72_run0Rows.map Grid.ofRows
private theorem box27034_9_gram72_run0_eq : (box27034_9_gram71_left.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340)) = box27034_9_gram72_run0 := by decide +kernel

private theorem box27034_9_gram72_run : box27034_9_gram71_left.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340) = box27034_9_gram72_run0 :=
  box27034_9_gram72_run0_eq

def box27034_9_gram72 : Tree 12 := .close 8 0x9064906292b690b4b9649063b4606340
private theorem box27034_9_gram72_checked : box27034_9_gram72.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram71_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram72_run (by decide +kernel)

private def box27034_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram71_right.bind (run row27034Orientation.signs 7 0x906292b0b96090b4b9649063b460))).map Grid.toRows)
private def box27034_9_gram73_run0 : Option (Grid 12) := box27034_9_gram73_run0Rows.map Grid.ofRows
private theorem box27034_9_gram73_run0_eq : (box27034_9_gram71_right.bind (run row27034Orientation.signs 7 0x906292b0b96090b4b9649063b460)) = box27034_9_gram73_run0 := by decide +kernel

private theorem box27034_9_gram73_run : box27034_9_gram71_right.bind (run row27034Orientation.signs 7 0x906292b0b96090b4b9649063b460) = box27034_9_gram73_run0 :=
  box27034_9_gram73_run0_eq

def box27034_9_gram73 : Tree 12 := .close 7 0x906292b0b96090b4b9649063b460
private theorem box27034_9_gram73_checked : box27034_9_gram73.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram71_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram73_run (by decide +kernel)

def box27034_9_gram71 : Tree 12 := .split 5 0x93646310614061b0b260 4 6 (-138420428953119) box27034_9_gram72 box27034_9_gram73
private theorem box27034_9_gram71_checked : box27034_9_gram71.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram67_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram71_run box27034_9_gram71_left_eq box27034_9_gram71_right_eq box27034_9_gram72_checked box27034_9_gram73_checked

def box27034_9_gram67 : Tree 12 := .split 1 0x6140 0 11 (-3993745727006) box27034_9_gram68 box27034_9_gram71
private theorem box27034_9_gram67_checked : box27034_9_gram67.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram66_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram67_run box27034_9_gram67_left_eq box27034_9_gram67_right_eq box27034_9_gram68_checked box27034_9_gram71_checked

private def box27034_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram66_right.bind (run row27034Orientation.signs 8 0x9143936463406310614060b261b0b260))).map Grid.toRows)
private def box27034_9_gram74_run0 : Option (Grid 12) := box27034_9_gram74_run0Rows.map Grid.ofRows
private theorem box27034_9_gram74_run0_eq : (box27034_9_gram66_right.bind (run row27034Orientation.signs 8 0x9143936463406310614060b261b0b260)) = box27034_9_gram74_run0 := by decide +kernel

private theorem box27034_9_gram74_run : box27034_9_gram66_right.bind (run row27034Orientation.signs 8 0x9143936463406310614060b261b0b260) = box27034_9_gram74_run0 :=
  box27034_9_gram74_run0_eq

private def box27034_9_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram74_run0 0 0 0 11 (-3993745727006) false).map Grid.toRows)
private def box27034_9_gram74_left : Option (Grid 12) := box27034_9_gram74_leftRows.map Grid.ofRows
private theorem box27034_9_gram74_left_eq : splitChild? row27034Orientation.signs box27034_9_gram74_run0 0 0 0 11 (-3993745727006) false = box27034_9_gram74_left := by decide +kernel

private def box27034_9_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram74_run0 0 0 0 11 (-3993745727006) true).map Grid.toRows)
private def box27034_9_gram74_right : Option (Grid 12) := box27034_9_gram74_rightRows.map Grid.ofRows
private theorem box27034_9_gram74_right_eq : splitChild? row27034Orientation.signs box27034_9_gram74_run0 0 0 0 11 (-3993745727006) true = box27034_9_gram74_right := by decide +kernel

private def box27034_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram74_left.bind (run row27034Orientation.signs 21 0x6094906292b092b690b49062923132b0b2602160b3406140321090b6b96460b221b0b460b260b410b310))).map Grid.toRows)
private def box27034_9_gram75_run0 : Option (Grid 12) := box27034_9_gram75_run0Rows.map Grid.ofRows
private theorem box27034_9_gram75_run0_eq : (box27034_9_gram74_left.bind (run row27034Orientation.signs 21 0x6094906292b092b690b49062923132b0b2602160b3406140321090b6b96460b221b0b460b260b410b310)) = box27034_9_gram75_run0 := by decide +kernel

private theorem box27034_9_gram75_run : box27034_9_gram74_left.bind (run row27034Orientation.signs 21 0x6094906292b092b690b49062923132b0b2602160b3406140321090b6b96460b221b0b460b260b410b310) = box27034_9_gram75_run0 :=
  box27034_9_gram75_run0_eq

def box27034_9_gram75 : Tree 12 := .close 21 0x6094906292b092b690b49062923132b0b2602160b3406140321090b6b96460b221b0b460b260b410b310
private theorem box27034_9_gram75_checked : box27034_9_gram75.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram74_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram75_run (by decide +kernel)

private def box27034_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram74_right.bind (run row27034Orientation.signs 3 0x9062b260b410))).map Grid.toRows)
private def box27034_9_gram76_run0 : Option (Grid 12) := box27034_9_gram76_run0Rows.map Grid.ofRows
private theorem box27034_9_gram76_run0_eq : (box27034_9_gram74_right.bind (run row27034Orientation.signs 3 0x9062b260b410)) = box27034_9_gram76_run0 := by decide +kernel

private theorem box27034_9_gram76_run : box27034_9_gram74_right.bind (run row27034Orientation.signs 3 0x9062b260b410) = box27034_9_gram76_run0 :=
  box27034_9_gram76_run0_eq

private def box27034_9_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram76_run0 0 0 4 6 (-138420428953119) false).map Grid.toRows)
private def box27034_9_gram76_left : Option (Grid 12) := box27034_9_gram76_leftRows.map Grid.ofRows
private theorem box27034_9_gram76_left_eq : splitChild? row27034Orientation.signs box27034_9_gram76_run0 0 0 4 6 (-138420428953119) false = box27034_9_gram76_left := by decide +kernel

private def box27034_9_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_9_gram76_run0 0 0 4 6 (-138420428953119) true).map Grid.toRows)
private def box27034_9_gram76_right : Option (Grid 12) := box27034_9_gram76_rightRows.map Grid.ofRows
private theorem box27034_9_gram76_right_eq : splitChild? row27034Orientation.signs box27034_9_gram76_run0 0 0 4 6 (-138420428953119) true = box27034_9_gram76_right := by decide +kernel

private def box27034_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram76_left.bind (run row27034Orientation.signs 8 0x9064906292b092b690b4b9649063b460))).map Grid.toRows)
private def box27034_9_gram77_run0 : Option (Grid 12) := box27034_9_gram77_run0Rows.map Grid.ofRows
private theorem box27034_9_gram77_run0_eq : (box27034_9_gram76_left.bind (run row27034Orientation.signs 8 0x9064906292b092b690b4b9649063b460)) = box27034_9_gram77_run0 := by decide +kernel

private theorem box27034_9_gram77_run : box27034_9_gram76_left.bind (run row27034Orientation.signs 8 0x9064906292b092b690b4b9649063b460) = box27034_9_gram77_run0 :=
  box27034_9_gram77_run0_eq

def box27034_9_gram77 : Tree 12 := .close 8 0x9064906292b092b690b4b9649063b460
private theorem box27034_9_gram77_checked : box27034_9_gram77.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram76_left = true :=
  Tree.checkToFrom_close_eq box27034_9_gram77_run (by decide +kernel)

private def box27034_9_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_9_gram76_right.bind (run row27034Orientation.signs 5 0x429692b6b96442b0b460))).map Grid.toRows)
private def box27034_9_gram78_run0 : Option (Grid 12) := box27034_9_gram78_run0Rows.map Grid.ofRows
private theorem box27034_9_gram78_run0_eq : (box27034_9_gram76_right.bind (run row27034Orientation.signs 5 0x429692b6b96442b0b460)) = box27034_9_gram78_run0 := by decide +kernel

private theorem box27034_9_gram78_run : box27034_9_gram76_right.bind (run row27034Orientation.signs 5 0x429692b6b96442b0b460) = box27034_9_gram78_run0 :=
  box27034_9_gram78_run0_eq

def box27034_9_gram78 : Tree 12 := .close 5 0x429692b6b96442b0b460
private theorem box27034_9_gram78_checked : box27034_9_gram78.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram76_right = true :=
  Tree.checkToFrom_close_eq box27034_9_gram78_run (by decide +kernel)

def box27034_9_gram76 : Tree 12 := .split 3 0x9062b260b410 4 6 (-138420428953119) box27034_9_gram77 box27034_9_gram78
private theorem box27034_9_gram76_checked : box27034_9_gram76.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram74_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram76_run box27034_9_gram76_left_eq box27034_9_gram76_right_eq box27034_9_gram77_checked box27034_9_gram78_checked

def box27034_9_gram74 : Tree 12 := .split 8 0x9143936463406310614060b261b0b260 0 11 (-3993745727006) box27034_9_gram75 box27034_9_gram76
private theorem box27034_9_gram74_checked : box27034_9_gram74.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram66_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram74_run box27034_9_gram74_left_eq box27034_9_gram74_right_eq box27034_9_gram75_checked box27034_9_gram76_checked

def box27034_9_gram66 : Tree 12 := .split 0 0x0 0 6 (122496047310152) box27034_9_gram67 box27034_9_gram74
private theorem box27034_9_gram66_checked : box27034_9_gram66.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram54_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram66_run box27034_9_gram66_left_eq box27034_9_gram66_right_eq box27034_9_gram67_checked box27034_9_gram74_checked

def box27034_9_gram54 : Tree 12 := .split 2 0x60b2b410 4 6 (-161441033371360) box27034_9_gram55 box27034_9_gram66
private theorem box27034_9_gram54_checked : box27034_9_gram54.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram46_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram54_run box27034_9_gram54_left_eq box27034_9_gram54_right_eq box27034_9_gram55_checked box27034_9_gram66_checked

def box27034_9_gram46 : Tree 12 := .split 0 0x0 0 11 (-27491077719767) box27034_9_gram47 box27034_9_gram54
private theorem box27034_9_gram46_checked : box27034_9_gram46.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box27034_9_gram46_run box27034_9_gram46_left_eq box27034_9_gram46_right_eq box27034_9_gram47_checked box27034_9_gram54_checked

def box27034_9_gram6 : Tree 12 := .split 1 0xb496 0 6 (89850038450362) box27034_9_gram7 box27034_9_gram46
theorem box27034_9_gram6_checked : box27034_9_gram6.checkToFrom row27034Orientation.signs (fun _ => false) box27034_9_gram5_left = true :=
  Tree.checkToFrom_split_eq box27034_9_gram6_run box27034_9_gram6_left_eq box27034_9_gram6_right_eq box27034_9_gram7_checked box27034_9_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
