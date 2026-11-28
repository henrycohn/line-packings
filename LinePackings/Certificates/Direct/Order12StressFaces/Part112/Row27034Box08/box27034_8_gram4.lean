module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part112.Row27034Box08.Bounds

/-! # Gram checks for row 27034 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27034_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram3_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_8_gram4_run0 : Option (Grid 12) := box27034_8_gram4_run0Rows.map Grid.ofRows
private theorem box27034_8_gram4_run0_eq : (box27034_8_gram3_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_8_gram4_run0 := by decide +kernel

private theorem box27034_8_gram4_run : box27034_8_gram3_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_8_gram4_run0 :=
  box27034_8_gram4_run0_eq

private def box27034_8_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram4_run0 0 0 0 6 (89069596722656) false).map Grid.toRows)
private def box27034_8_gram4_left : Option (Grid 12) := box27034_8_gram4_leftRows.map Grid.ofRows
private theorem box27034_8_gram4_left_eq : splitChild? row27034Orientation.signs box27034_8_gram4_run0 0 0 0 6 (89069596722656) false = box27034_8_gram4_left := by decide +kernel

private def box27034_8_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram4_run0 0 0 0 6 (89069596722656) true).map Grid.toRows)
private def box27034_8_gram4_right : Option (Grid 12) := box27034_8_gram4_rightRows.map Grid.ofRows
private theorem box27034_8_gram4_right_eq : splitChild? row27034Orientation.signs box27034_8_gram4_run0 0 0 0 6 (89069596722656) true = box27034_8_gram4_right := by decide +kernel

private def box27034_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram4_left.bind (run row27034Orientation.signs 2 0x90626140))).map Grid.toRows)
private def box27034_8_gram5_run0 : Option (Grid 12) := box27034_8_gram5_run0Rows.map Grid.ofRows
private theorem box27034_8_gram5_run0_eq : (box27034_8_gram4_left.bind (run row27034Orientation.signs 2 0x90626140)) = box27034_8_gram5_run0 := by decide +kernel

private theorem box27034_8_gram5_run : box27034_8_gram4_left.bind (run row27034Orientation.signs 2 0x90626140) = box27034_8_gram5_run0 :=
  box27034_8_gram5_run0_eq

private def box27034_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram5_run0 0 0 0 11 (-28377220054541) false).map Grid.toRows)
private def box27034_8_gram5_left : Option (Grid 12) := box27034_8_gram5_leftRows.map Grid.ofRows
private theorem box27034_8_gram5_left_eq : splitChild? row27034Orientation.signs box27034_8_gram5_run0 0 0 0 11 (-28377220054541) false = box27034_8_gram5_left := by decide +kernel

private def box27034_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram5_run0 0 0 0 11 (-28377220054541) true).map Grid.toRows)
private def box27034_8_gram5_right : Option (Grid 12) := box27034_8_gram5_rightRows.map Grid.ofRows
private theorem box27034_8_gram5_right_eq : splitChild? row27034Orientation.signs box27034_8_gram5_run0 0 0 0 11 (-28377220054541) true = box27034_8_gram5_right := by decide +kernel

private def box27034_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram5_left.bind (run row27034Orientation.signs 5 0xb320321061b021b0b410))).map Grid.toRows)
private def box27034_8_gram6_run0 : Option (Grid 12) := box27034_8_gram6_run0Rows.map Grid.ofRows
private theorem box27034_8_gram6_run0_eq : (box27034_8_gram5_left.bind (run row27034Orientation.signs 5 0xb320321061b021b0b410)) = box27034_8_gram6_run0 := by decide +kernel

private theorem box27034_8_gram6_run : box27034_8_gram5_left.bind (run row27034Orientation.signs 5 0xb320321061b021b0b410) = box27034_8_gram6_run0 :=
  box27034_8_gram6_run0_eq

private def box27034_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram6_run0 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box27034_8_gram6_left : Option (Grid 12) := box27034_8_gram6_leftRows.map Grid.ofRows
private theorem box27034_8_gram6_left_eq : splitChild? row27034Orientation.signs box27034_8_gram6_run0 0 0 4 6 (-160892363325204) false = box27034_8_gram6_left := by decide +kernel

private def box27034_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram6_run0 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box27034_8_gram6_right : Option (Grid 12) := box27034_8_gram6_rightRows.map Grid.ofRows
private theorem box27034_8_gram6_right_eq : splitChild? row27034Orientation.signs box27034_8_gram6_run0 0 0 4 6 (-160892363325204) true = box27034_8_gram6_right := by decide +kernel

private def box27034_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram6_left.bind (run row27034Orientation.signs 3 0x84b3b340b496))).map Grid.toRows)
private def box27034_8_gram7_run0 : Option (Grid 12) := box27034_8_gram7_run0Rows.map Grid.ofRows
private theorem box27034_8_gram7_run0_eq : (box27034_8_gram6_left.bind (run row27034Orientation.signs 3 0x84b3b340b496)) = box27034_8_gram7_run0 := by decide +kernel

private theorem box27034_8_gram7_run : box27034_8_gram6_left.bind (run row27034Orientation.signs 3 0x84b3b340b496) = box27034_8_gram7_run0 :=
  box27034_8_gram7_run0_eq

private def box27034_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram7_run0 0 0 0 6 (55650315560374) false).map Grid.toRows)
private def box27034_8_gram7_left : Option (Grid 12) := box27034_8_gram7_leftRows.map Grid.ofRows
private theorem box27034_8_gram7_left_eq : splitChild? row27034Orientation.signs box27034_8_gram7_run0 0 0 0 6 (55650315560374) false = box27034_8_gram7_left := by decide +kernel

private def box27034_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram7_run0 0 0 0 6 (55650315560374) true).map Grid.toRows)
private def box27034_8_gram7_right : Option (Grid 12) := box27034_8_gram7_rightRows.map Grid.ofRows
private theorem box27034_8_gram7_right_eq : splitChild? row27034Orientation.signs box27034_8_gram7_run0 0 0 0 6 (55650315560374) true = box27034_8_gram7_right := by decide +kernel

private def box27034_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram7_left.bind (run row27034Orientation.signs 8 0x843080b4843080b49043936490626310))).map Grid.toRows)
private def box27034_8_gram8_run0 : Option (Grid 12) := box27034_8_gram8_run0Rows.map Grid.ofRows
private theorem box27034_8_gram8_run0_eq : (box27034_8_gram7_left.bind (run row27034Orientation.signs 8 0x843080b4843080b49043936490626310)) = box27034_8_gram8_run0 := by decide +kernel

private theorem box27034_8_gram8_run : box27034_8_gram7_left.bind (run row27034Orientation.signs 8 0x843080b4843080b49043936490626310) = box27034_8_gram8_run0 :=
  box27034_8_gram8_run0_eq

private def box27034_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram8_run0 0 0 0 11 (-51926222690086) false).map Grid.toRows)
private def box27034_8_gram8_left : Option (Grid 12) := box27034_8_gram8_leftRows.map Grid.ofRows
private theorem box27034_8_gram8_left_eq : splitChild? row27034Orientation.signs box27034_8_gram8_run0 0 0 0 11 (-51926222690086) false = box27034_8_gram8_left := by decide +kernel

private def box27034_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram8_run0 0 0 0 11 (-51926222690086) true).map Grid.toRows)
private def box27034_8_gram8_right : Option (Grid 12) := box27034_8_gram8_rightRows.map Grid.ofRows
private theorem box27034_8_gram8_right_eq : splitChild? row27034Orientation.signs box27034_8_gram8_run0 0 0 0 11 (-51926222690086) true = box27034_8_gram8_right := by decide +kernel

private def box27034_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram8_left.bind (run row27034Orientation.signs 3 0xb08484b0b410))).map Grid.toRows)
private def box27034_8_gram9_run0 : Option (Grid 12) := box27034_8_gram9_run0Rows.map Grid.ofRows
private theorem box27034_8_gram9_run0_eq : (box27034_8_gram8_left.bind (run row27034Orientation.signs 3 0xb08484b0b410)) = box27034_8_gram9_run0 := by decide +kernel

private theorem box27034_8_gram9_run : box27034_8_gram8_left.bind (run row27034Orientation.signs 3 0xb08484b0b410) = box27034_8_gram9_run0 :=
  box27034_8_gram9_run0_eq

def box27034_8_gram9 : Tree 12 := .close 3 0xb08484b0b410
private theorem box27034_8_gram9_checked : box27034_8_gram9.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram8_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram9_run (by decide +kernel)

private def box27034_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram8_right.bind (run row27034Orientation.signs 1 0xb460))).map Grid.toRows)
private def box27034_8_gram10_run0 : Option (Grid 12) := box27034_8_gram10_run0Rows.map Grid.ofRows
private theorem box27034_8_gram10_run0_eq : (box27034_8_gram8_right.bind (run row27034Orientation.signs 1 0xb460)) = box27034_8_gram10_run0 := by decide +kernel

private theorem box27034_8_gram10_run : box27034_8_gram8_right.bind (run row27034Orientation.signs 1 0xb460) = box27034_8_gram10_run0 :=
  box27034_8_gram10_run0_eq

private def box27034_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram10_run0 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box27034_8_gram10_left : Option (Grid 12) := box27034_8_gram10_leftRows.map Grid.ofRows
private theorem box27034_8_gram10_left_eq : splitChild? row27034Orientation.signs box27034_8_gram10_run0 0 0 4 6 (-184002584813056) false = box27034_8_gram10_left := by decide +kernel

private def box27034_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram10_run0 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box27034_8_gram10_right : Option (Grid 12) := box27034_8_gram10_rightRows.map Grid.ofRows
private theorem box27034_8_gram10_right_eq : splitChild? row27034Orientation.signs box27034_8_gram10_run0 0 0 4 6 (-184002584813056) true = box27034_8_gram10_right := by decide +kernel

private def box27034_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram10_left.bind (run row27034Orientation.signs 4 0xb960b94090b4b964))).map Grid.toRows)
private def box27034_8_gram11_run0 : Option (Grid 12) := box27034_8_gram11_run0Rows.map Grid.ofRows
private theorem box27034_8_gram11_run0_eq : (box27034_8_gram10_left.bind (run row27034Orientation.signs 4 0xb960b94090b4b964)) = box27034_8_gram11_run0 := by decide +kernel

private theorem box27034_8_gram11_run : box27034_8_gram10_left.bind (run row27034Orientation.signs 4 0xb960b94090b4b964) = box27034_8_gram11_run0 :=
  box27034_8_gram11_run0_eq

def box27034_8_gram11 : Tree 12 := .close 4 0xb960b94090b4b964
private theorem box27034_8_gram11_checked : box27034_8_gram11.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram10_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram11_run (by decide +kernel)

private def box27034_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram10_right.bind (run row27034Orientation.signs 5 0x40b880b4b094b964b460))).map Grid.toRows)
private def box27034_8_gram12_run0 : Option (Grid 12) := box27034_8_gram12_run0Rows.map Grid.ofRows
private theorem box27034_8_gram12_run0_eq : (box27034_8_gram10_right.bind (run row27034Orientation.signs 5 0x40b880b4b094b964b460)) = box27034_8_gram12_run0 := by decide +kernel

private theorem box27034_8_gram12_run : box27034_8_gram10_right.bind (run row27034Orientation.signs 5 0x40b880b4b094b964b460) = box27034_8_gram12_run0 :=
  box27034_8_gram12_run0_eq

def box27034_8_gram12 : Tree 12 := .close 5 0x40b880b4b094b964b460
private theorem box27034_8_gram12_checked : box27034_8_gram12.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram12_run (by decide +kernel)

def box27034_8_gram10 : Tree 12 := .split 1 0xb460 4 6 (-184002584813056) box27034_8_gram11 box27034_8_gram12
private theorem box27034_8_gram10_checked : box27034_8_gram10.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram10_run box27034_8_gram10_left_eq box27034_8_gram10_right_eq box27034_8_gram11_checked box27034_8_gram12_checked

def box27034_8_gram8 : Tree 12 := .split 8 0x843080b4843080b49043936490626310 0 11 (-51926222690086) box27034_8_gram9 box27034_8_gram10
private theorem box27034_8_gram8_checked : box27034_8_gram8.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram8_run box27034_8_gram8_left_eq box27034_8_gram8_right_eq box27034_8_gram9_checked box27034_8_gram10_checked

private def box27034_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram7_right.bind (run row27034Orientation.signs 8 0x843080b4843080b490439364631061b0))).map Grid.toRows)
private def box27034_8_gram13_run0 : Option (Grid 12) := box27034_8_gram13_run0Rows.map Grid.ofRows
private theorem box27034_8_gram13_run0_eq : (box27034_8_gram7_right.bind (run row27034Orientation.signs 8 0x843080b4843080b490439364631061b0)) = box27034_8_gram13_run0 := by decide +kernel

private theorem box27034_8_gram13_run : box27034_8_gram7_right.bind (run row27034Orientation.signs 8 0x843080b4843080b490439364631061b0) = box27034_8_gram13_run0 :=
  box27034_8_gram13_run0_eq

private def box27034_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram13_run0 0 0 0 11 (-51926222690086) false).map Grid.toRows)
private def box27034_8_gram13_left : Option (Grid 12) := box27034_8_gram13_leftRows.map Grid.ofRows
private theorem box27034_8_gram13_left_eq : splitChild? row27034Orientation.signs box27034_8_gram13_run0 0 0 0 11 (-51926222690086) false = box27034_8_gram13_left := by decide +kernel

private def box27034_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram13_run0 0 0 0 11 (-51926222690086) true).map Grid.toRows)
private def box27034_8_gram13_right : Option (Grid 12) := box27034_8_gram13_rightRows.map Grid.ofRows
private theorem box27034_8_gram13_right_eq : splitChild? row27034Orientation.signs box27034_8_gram13_run0 0 0 0 11 (-51926222690086) true = box27034_8_gram13_right := by decide +kernel

private def box27034_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram13_left.bind (run row27034Orientation.signs 3 0xb08484b0b410))).map Grid.toRows)
private def box27034_8_gram14_run0 : Option (Grid 12) := box27034_8_gram14_run0Rows.map Grid.ofRows
private theorem box27034_8_gram14_run0_eq : (box27034_8_gram13_left.bind (run row27034Orientation.signs 3 0xb08484b0b410)) = box27034_8_gram14_run0 := by decide +kernel

private theorem box27034_8_gram14_run : box27034_8_gram13_left.bind (run row27034Orientation.signs 3 0xb08484b0b410) = box27034_8_gram14_run0 :=
  box27034_8_gram14_run0_eq

def box27034_8_gram14 : Tree 12 := .close 3 0xb08484b0b410
private theorem box27034_8_gram14_checked : box27034_8_gram14.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram13_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram14_run (by decide +kernel)

private def box27034_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram13_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_8_gram15_run0 : Option (Grid 12) := box27034_8_gram15_run0Rows.map Grid.ofRows
private theorem box27034_8_gram15_run0_eq : (box27034_8_gram13_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_8_gram15_run0 := by decide +kernel

private theorem box27034_8_gram15_run : box27034_8_gram13_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_8_gram15_run0 :=
  box27034_8_gram15_run0_eq

private def box27034_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram15_run0 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box27034_8_gram15_left : Option (Grid 12) := box27034_8_gram15_leftRows.map Grid.ofRows
private theorem box27034_8_gram15_left_eq : splitChild? row27034Orientation.signs box27034_8_gram15_run0 0 0 4 6 (-184002584813056) false = box27034_8_gram15_left := by decide +kernel

private def box27034_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram15_run0 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box27034_8_gram15_right : Option (Grid 12) := box27034_8_gram15_rightRows.map Grid.ofRows
private theorem box27034_8_gram15_right_eq : splitChild? row27034Orientation.signs box27034_8_gram15_run0 0 0 4 6 (-184002584813056) true = box27034_8_gram15_right := by decide +kernel

private def box27034_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram15_left.bind (run row27034Orientation.signs 5 0x906292b690b4b964b460))).map Grid.toRows)
private def box27034_8_gram16_run0 : Option (Grid 12) := box27034_8_gram16_run0Rows.map Grid.ofRows
private theorem box27034_8_gram16_run0_eq : (box27034_8_gram15_left.bind (run row27034Orientation.signs 5 0x906292b690b4b964b460)) = box27034_8_gram16_run0 := by decide +kernel

private theorem box27034_8_gram16_run : box27034_8_gram15_left.bind (run row27034Orientation.signs 5 0x906292b690b4b964b460) = box27034_8_gram16_run0 :=
  box27034_8_gram16_run0_eq

def box27034_8_gram16 : Tree 12 := .close 5 0x906292b690b4b964b460
private theorem box27034_8_gram16_checked : box27034_8_gram16.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram15_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram16_run (by decide +kernel)

private def box27034_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram15_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964))).map Grid.toRows)
private def box27034_8_gram17_run0 : Option (Grid 12) := box27034_8_gram17_run0Rows.map Grid.ofRows
private theorem box27034_8_gram17_run0_eq : (box27034_8_gram15_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964)) = box27034_8_gram17_run0 := by decide +kernel

private theorem box27034_8_gram17_run : box27034_8_gram15_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964) = box27034_8_gram17_run0 :=
  box27034_8_gram17_run0_eq

def box27034_8_gram17 : Tree 12 := .close 5 0x906292b092b690b4b964
private theorem box27034_8_gram17_checked : box27034_8_gram17.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram15_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram17_run (by decide +kernel)

def box27034_8_gram15 : Tree 12 := .split 1 0xb260 4 6 (-184002584813056) box27034_8_gram16 box27034_8_gram17
private theorem box27034_8_gram15_checked : box27034_8_gram15.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram13_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram15_run box27034_8_gram15_left_eq box27034_8_gram15_right_eq box27034_8_gram16_checked box27034_8_gram17_checked

def box27034_8_gram13 : Tree 12 := .split 8 0x843080b4843080b490439364631061b0 0 11 (-51926222690086) box27034_8_gram14 box27034_8_gram15
private theorem box27034_8_gram13_checked : box27034_8_gram13.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram13_run box27034_8_gram13_left_eq box27034_8_gram13_right_eq box27034_8_gram14_checked box27034_8_gram15_checked

def box27034_8_gram7 : Tree 12 := .split 3 0x84b3b340b496 0 6 (55650315560374) box27034_8_gram8 box27034_8_gram13
private theorem box27034_8_gram7_checked : box27034_8_gram7.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram7_run box27034_8_gram7_left_eq box27034_8_gram7_right_eq box27034_8_gram8_checked box27034_8_gram13_checked

private theorem box27034_8_gram18_run : box27034_8_gram6_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram6_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram6_right

private def box27034_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram6_right 0 0 0 6 (55650315560374) false).map Grid.toRows)
private def box27034_8_gram18_left : Option (Grid 12) := box27034_8_gram18_leftRows.map Grid.ofRows
private theorem box27034_8_gram18_left_eq : splitChild? row27034Orientation.signs box27034_8_gram6_right 0 0 0 6 (55650315560374) false = box27034_8_gram18_left := by decide +kernel

private def box27034_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram6_right 0 0 0 6 (55650315560374) true).map Grid.toRows)
private def box27034_8_gram18_right : Option (Grid 12) := box27034_8_gram18_rightRows.map Grid.ofRows
private theorem box27034_8_gram18_right_eq : splitChild? row27034Orientation.signs box27034_8_gram6_right 0 0 0 6 (55650315560374) true = box27034_8_gram18_right := by decide +kernel

private def box27034_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram18_left.bind (run row27034Orientation.signs 13 0x213042103210936442312130631032108061b460426021606140))).map Grid.toRows)
private def box27034_8_gram19_run0 : Option (Grid 12) := box27034_8_gram19_run0Rows.map Grid.ofRows
private theorem box27034_8_gram19_run0_eq : (box27034_8_gram18_left.bind (run row27034Orientation.signs 13 0x213042103210936442312130631032108061b460426021606140)) = box27034_8_gram19_run0 := by decide +kernel

private theorem box27034_8_gram19_run : box27034_8_gram18_left.bind (run row27034Orientation.signs 13 0x213042103210936442312130631032108061b460426021606140) = box27034_8_gram19_run0 :=
  box27034_8_gram19_run0_eq

private def box27034_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram19_run0 0 0 0 11 (-51926222690086) false).map Grid.toRows)
private def box27034_8_gram19_left : Option (Grid 12) := box27034_8_gram19_leftRows.map Grid.ofRows
private theorem box27034_8_gram19_left_eq : splitChild? row27034Orientation.signs box27034_8_gram19_run0 0 0 0 11 (-51926222690086) false = box27034_8_gram19_left := by decide +kernel

private def box27034_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram19_run0 0 0 0 11 (-51926222690086) true).map Grid.toRows)
private def box27034_8_gram19_right : Option (Grid 12) := box27034_8_gram19_rightRows.map Grid.ofRows
private theorem box27034_8_gram19_right_eq : splitChild? row27034Orientation.signs box27034_8_gram19_run0 0 0 0 11 (-51926222690086) true = box27034_8_gram19_right := by decide +kernel

private def box27034_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram19_left.bind (run row27034Orientation.signs 7 0xb840843080b484b3b48384b0b340))).map Grid.toRows)
private def box27034_8_gram20_run0 : Option (Grid 12) := box27034_8_gram20_run0Rows.map Grid.ofRows
private theorem box27034_8_gram20_run0_eq : (box27034_8_gram19_left.bind (run row27034Orientation.signs 7 0xb840843080b484b3b48384b0b340)) = box27034_8_gram20_run0 := by decide +kernel

private theorem box27034_8_gram20_run : box27034_8_gram19_left.bind (run row27034Orientation.signs 7 0xb840843080b484b3b48384b0b340) = box27034_8_gram20_run0 :=
  box27034_8_gram20_run0_eq

def box27034_8_gram20 : Tree 12 := .close 7 0xb840843080b484b3b48384b0b340
private theorem box27034_8_gram20_checked : box27034_8_gram20.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram20_run (by decide +kernel)

private def box27034_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram19_right.bind (run row27034Orientation.signs 20 0x21404296923191849843843098b680b48640843080b4843080b49143843093b480b484b3b460b340))).map Grid.toRows)
private def box27034_8_gram21_run0 : Option (Grid 12) := box27034_8_gram21_run0Rows.map Grid.ofRows
private theorem box27034_8_gram21_run0_eq : (box27034_8_gram19_right.bind (run row27034Orientation.signs 20 0x21404296923191849843843098b680b48640843080b4843080b49143843093b480b484b3b460b340)) = box27034_8_gram21_run0 := by decide +kernel

private theorem box27034_8_gram21_run : box27034_8_gram19_right.bind (run row27034Orientation.signs 20 0x21404296923191849843843098b680b48640843080b4843080b49143843093b480b484b3b460b340) = box27034_8_gram21_run0 :=
  box27034_8_gram21_run0_eq

def box27034_8_gram21 : Tree 12 := .close 20 0x21404296923191849843843098b680b48640843080b4843080b49143843093b480b484b3b460b340
private theorem box27034_8_gram21_checked : box27034_8_gram21.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram21_run (by decide +kernel)

def box27034_8_gram19 : Tree 12 := .split 13 0x213042103210936442312130631032108061b460426021606140 0 11 (-51926222690086) box27034_8_gram20 box27034_8_gram21
private theorem box27034_8_gram19_checked : box27034_8_gram19.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram19_run box27034_8_gram19_left_eq box27034_8_gram19_right_eq box27034_8_gram20_checked box27034_8_gram21_checked

private def box27034_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram18_right.bind (run row27034Orientation.signs 4 0x9043936463406310))).map Grid.toRows)
private def box27034_8_gram22_run0 : Option (Grid 12) := box27034_8_gram22_run0Rows.map Grid.ofRows
private theorem box27034_8_gram22_run0_eq : (box27034_8_gram18_right.bind (run row27034Orientation.signs 4 0x9043936463406310)) = box27034_8_gram22_run0 := by decide +kernel

private theorem box27034_8_gram22_run : box27034_8_gram18_right.bind (run row27034Orientation.signs 4 0x9043936463406310) = box27034_8_gram22_run0 :=
  box27034_8_gram22_run0_eq

private def box27034_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram22_run0 0 0 0 11 (-51926222690086) false).map Grid.toRows)
private def box27034_8_gram22_left : Option (Grid 12) := box27034_8_gram22_leftRows.map Grid.ofRows
private theorem box27034_8_gram22_left_eq : splitChild? row27034Orientation.signs box27034_8_gram22_run0 0 0 0 11 (-51926222690086) false = box27034_8_gram22_left := by decide +kernel

private def box27034_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram22_run0 0 0 0 11 (-51926222690086) true).map Grid.toRows)
private def box27034_8_gram22_right : Option (Grid 12) := box27034_8_gram22_rightRows.map Grid.ofRows
private theorem box27034_8_gram22_right_eq : splitChild? row27034Orientation.signs box27034_8_gram22_run0 0 0 0 11 (-51926222690086) true = box27034_8_gram22_right := by decide +kernel

private def box27034_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram22_left.bind (run row27034Orientation.signs 26 0xb08484b0b4808430b49680b4b940843080b49062843092b680b4b96484b3b4838043b34084b3b483b340b483b340b460b260b410))).map Grid.toRows)
private def box27034_8_gram23_run0 : Option (Grid 12) := box27034_8_gram23_run0Rows.map Grid.ofRows
private theorem box27034_8_gram23_run0_eq : (box27034_8_gram22_left.bind (run row27034Orientation.signs 26 0xb08484b0b4808430b49680b4b940843080b49062843092b680b4b96484b3b4838043b34084b3b483b340b483b340b460b260b410)) = box27034_8_gram23_run0 := by decide +kernel

private theorem box27034_8_gram23_run : box27034_8_gram22_left.bind (run row27034Orientation.signs 26 0xb08484b0b4808430b49680b4b940843080b49062843092b680b4b96484b3b4838043b34084b3b483b340b483b340b460b260b410) = box27034_8_gram23_run0 :=
  box27034_8_gram23_run0_eq

def box27034_8_gram23 : Tree 12 := .close 26 0xb08484b0b4808430b49680b4b940843080b49062843092b680b4b96484b3b4838043b34084b3b483b340b483b340b460b260b410
private theorem box27034_8_gram23_checked : box27034_8_gram23.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram23_run (by decide +kernel)

private def box27034_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram22_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_8_gram24_run0 : Option (Grid 12) := box27034_8_gram24_run0Rows.map Grid.ofRows
private theorem box27034_8_gram24_run0_eq : (box27034_8_gram22_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_8_gram24_run0 := by decide +kernel

private theorem box27034_8_gram24_run : box27034_8_gram22_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_8_gram24_run0 :=
  box27034_8_gram24_run0_eq

private def box27034_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram24_run0 0 0 4 6 (-137782141837352) false).map Grid.toRows)
private def box27034_8_gram24_left : Option (Grid 12) := box27034_8_gram24_leftRows.map Grid.ofRows
private theorem box27034_8_gram24_left_eq : splitChild? row27034Orientation.signs box27034_8_gram24_run0 0 0 4 6 (-137782141837352) false = box27034_8_gram24_left := by decide +kernel

private def box27034_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram24_run0 0 0 4 6 (-137782141837352) true).map Grid.toRows)
private def box27034_8_gram24_right : Option (Grid 12) := box27034_8_gram24_rightRows.map Grid.ofRows
private theorem box27034_8_gram24_right_eq : splitChild? row27034Orientation.signs box27034_8_gram24_run0 0 0 4 6 (-137782141837352) true = box27034_8_gram24_right := by decide +kernel

private def box27034_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram24_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_8_gram25_run0 : Option (Grid 12) := box27034_8_gram25_run0Rows.map Grid.ofRows
private theorem box27034_8_gram25_run0_eq : (box27034_8_gram24_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_8_gram25_run0 := by decide +kernel

private theorem box27034_8_gram25_run : box27034_8_gram24_left.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_8_gram25_run0 :=
  box27034_8_gram25_run0_eq

def box27034_8_gram25 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_8_gram25_checked : box27034_8_gram25.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram25_run (by decide +kernel)

private def box27034_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram24_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460))).map Grid.toRows)
private def box27034_8_gram26_run0 : Option (Grid 12) := box27034_8_gram26_run0Rows.map Grid.ofRows
private theorem box27034_8_gram26_run0_eq : (box27034_8_gram24_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460)) = box27034_8_gram26_run0 := by decide +kernel

private theorem box27034_8_gram26_run : box27034_8_gram24_right.bind (run row27034Orientation.signs 6 0x9064906292b690b4b964b460) = box27034_8_gram26_run0 :=
  box27034_8_gram26_run0_eq

def box27034_8_gram26 : Tree 12 := .close 6 0x9064906292b690b4b964b460
private theorem box27034_8_gram26_checked : box27034_8_gram26.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram24_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram26_run (by decide +kernel)

def box27034_8_gram24 : Tree 12 := .split 1 0xb260 4 6 (-137782141837352) box27034_8_gram25 box27034_8_gram26
private theorem box27034_8_gram24_checked : box27034_8_gram24.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram24_run box27034_8_gram24_left_eq box27034_8_gram24_right_eq box27034_8_gram25_checked box27034_8_gram26_checked

def box27034_8_gram22 : Tree 12 := .split 4 0x9043936463406310 0 11 (-51926222690086) box27034_8_gram23 box27034_8_gram24
private theorem box27034_8_gram22_checked : box27034_8_gram22.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram22_run box27034_8_gram22_left_eq box27034_8_gram22_right_eq box27034_8_gram23_checked box27034_8_gram24_checked

def box27034_8_gram18 : Tree 12 := .split 0 0x0 0 6 (55650315560374) box27034_8_gram19 box27034_8_gram22
private theorem box27034_8_gram18_checked : box27034_8_gram18.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram6_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram18_run box27034_8_gram18_left_eq box27034_8_gram18_right_eq box27034_8_gram19_checked box27034_8_gram22_checked

def box27034_8_gram6 : Tree 12 := .split 5 0xb320321061b021b0b410 4 6 (-160892363325204) box27034_8_gram7 box27034_8_gram18
private theorem box27034_8_gram6_checked : box27034_8_gram6.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram5_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram6_run box27034_8_gram6_left_eq box27034_8_gram6_right_eq box27034_8_gram7_checked box27034_8_gram18_checked

private def box27034_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram5_right.bind (run row27034Orientation.signs 1 0xb410))).map Grid.toRows)
private def box27034_8_gram27_run0 : Option (Grid 12) := box27034_8_gram27_run0Rows.map Grid.ofRows
private theorem box27034_8_gram27_run0_eq : (box27034_8_gram5_right.bind (run row27034Orientation.signs 1 0xb410)) = box27034_8_gram27_run0 := by decide +kernel

private theorem box27034_8_gram27_run : box27034_8_gram5_right.bind (run row27034Orientation.signs 1 0xb410) = box27034_8_gram27_run0 :=
  box27034_8_gram27_run0_eq

private def box27034_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram27_run0 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box27034_8_gram27_left : Option (Grid 12) := box27034_8_gram27_leftRows.map Grid.ofRows
private theorem box27034_8_gram27_left_eq : splitChild? row27034Orientation.signs box27034_8_gram27_run0 0 0 4 6 (-160892363325204) false = box27034_8_gram27_left := by decide +kernel

private def box27034_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram27_run0 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box27034_8_gram27_right : Option (Grid 12) := box27034_8_gram27_rightRows.map Grid.ofRows
private theorem box27034_8_gram27_right_eq : splitChild? row27034Orientation.signs box27034_8_gram27_run0 0 0 4 6 (-160892363325204) true = box27034_8_gram27_right := by decide +kernel

private def box27034_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram27_left.bind (run row27034Orientation.signs 1 0xb496))).map Grid.toRows)
private def box27034_8_gram28_run0 : Option (Grid 12) := box27034_8_gram28_run0Rows.map Grid.ofRows
private theorem box27034_8_gram28_run0_eq : (box27034_8_gram27_left.bind (run row27034Orientation.signs 1 0xb496)) = box27034_8_gram28_run0 := by decide +kernel

private theorem box27034_8_gram28_run : box27034_8_gram27_left.bind (run row27034Orientation.signs 1 0xb496) = box27034_8_gram28_run0 :=
  box27034_8_gram28_run0_eq

private def box27034_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram28_run0 0 0 0 6 (55650315560374) false).map Grid.toRows)
private def box27034_8_gram28_left : Option (Grid 12) := box27034_8_gram28_leftRows.map Grid.ofRows
private theorem box27034_8_gram28_left_eq : splitChild? row27034Orientation.signs box27034_8_gram28_run0 0 0 0 6 (55650315560374) false = box27034_8_gram28_left := by decide +kernel

private def box27034_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram28_run0 0 0 0 6 (55650315560374) true).map Grid.toRows)
private def box27034_8_gram28_right : Option (Grid 12) := box27034_8_gram28_rightRows.map Grid.ofRows
private theorem box27034_8_gram28_right_eq : splitChild? row27034Orientation.signs box27034_8_gram28_run0 0 0 0 6 (55650315560374) true = box27034_8_gram28_right := by decide +kernel

private def box27034_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram28_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460))).map Grid.toRows)
private def box27034_8_gram29_run0 : Option (Grid 12) := box27034_8_gram29_run0Rows.map Grid.ofRows
private theorem box27034_8_gram29_run0_eq : (box27034_8_gram28_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460)) = box27034_8_gram29_run0 := by decide +kernel

private theorem box27034_8_gram29_run : box27034_8_gram28_left.bind (run row27034Orientation.signs 4 0xb496b94090b6b460) = box27034_8_gram29_run0 :=
  box27034_8_gram29_run0_eq

def box27034_8_gram29 : Tree 12 := .close 4 0xb496b94090b6b460
private theorem box27034_8_gram29_checked : box27034_8_gram29.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram29_run (by decide +kernel)

private def box27034_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram28_right.bind (run row27034Orientation.signs 6 0x9043936463406310614061b0))).map Grid.toRows)
private def box27034_8_gram30_run0 : Option (Grid 12) := box27034_8_gram30_run0Rows.map Grid.ofRows
private theorem box27034_8_gram30_run0_eq : (box27034_8_gram28_right.bind (run row27034Orientation.signs 6 0x9043936463406310614061b0)) = box27034_8_gram30_run0 := by decide +kernel

private theorem box27034_8_gram30_run : box27034_8_gram28_right.bind (run row27034Orientation.signs 6 0x9043936463406310614061b0) = box27034_8_gram30_run0 :=
  box27034_8_gram30_run0_eq

private def box27034_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram30_run0 0 0 0 11 (-4828217418996) false).map Grid.toRows)
private def box27034_8_gram30_left : Option (Grid 12) := box27034_8_gram30_leftRows.map Grid.ofRows
private theorem box27034_8_gram30_left_eq : splitChild? row27034Orientation.signs box27034_8_gram30_run0 0 0 0 11 (-4828217418996) false = box27034_8_gram30_left := by decide +kernel

private def box27034_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram30_run0 0 0 0 11 (-4828217418996) true).map Grid.toRows)
private def box27034_8_gram30_right : Option (Grid 12) := box27034_8_gram30_rightRows.map Grid.ofRows
private theorem box27034_8_gram30_right_eq : splitChild? row27034Orientation.signs box27034_8_gram30_run0 0 0 0 11 (-4828217418996) true = box27034_8_gram30_right := by decide +kernel

private def box27034_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram30_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_8_gram31_run0 : Option (Grid 12) := box27034_8_gram31_run0Rows.map Grid.ofRows
private theorem box27034_8_gram31_run0_eq : (box27034_8_gram30_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_8_gram31_run0 := by decide +kernel

private theorem box27034_8_gram31_run : box27034_8_gram30_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_8_gram31_run0 :=
  box27034_8_gram31_run0_eq

private def box27034_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram31_run0 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box27034_8_gram31_left : Option (Grid 12) := box27034_8_gram31_leftRows.map Grid.ofRows
private theorem box27034_8_gram31_left_eq : splitChild? row27034Orientation.signs box27034_8_gram31_run0 0 0 4 6 (-184002584813056) false = box27034_8_gram31_left := by decide +kernel

private def box27034_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram31_run0 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box27034_8_gram31_right : Option (Grid 12) := box27034_8_gram31_rightRows.map Grid.ofRows
private theorem box27034_8_gram31_right_eq : splitChild? row27034Orientation.signs box27034_8_gram31_run0 0 0 4 6 (-184002584813056) true = box27034_8_gram31_right := by decide +kernel

private def box27034_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram31_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460))).map Grid.toRows)
private def box27034_8_gram32_run0 : Option (Grid 12) := box27034_8_gram32_run0Rows.map Grid.ofRows
private theorem box27034_8_gram32_run0_eq : (box27034_8_gram31_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460)) = box27034_8_gram32_run0 := by decide +kernel

private theorem box27034_8_gram32_run : box27034_8_gram31_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460) = box27034_8_gram32_run0 :=
  box27034_8_gram32_run0_eq

def box27034_8_gram32 : Tree 12 := .close 7 0x9064906292b0b96090b4b964b460
private theorem box27034_8_gram32_checked : box27034_8_gram32.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram31_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram32_run (by decide +kernel)

private def box27034_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram31_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460))).map Grid.toRows)
private def box27034_8_gram33_run0 : Option (Grid 12) := box27034_8_gram33_run0Rows.map Grid.ofRows
private theorem box27034_8_gram33_run0_eq : (box27034_8_gram31_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460)) = box27034_8_gram33_run0 := by decide +kernel

private theorem box27034_8_gram33_run : box27034_8_gram31_right.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460) = box27034_8_gram33_run0 :=
  box27034_8_gram33_run0_eq

def box27034_8_gram33 : Tree 12 := .close 6 0xb960b92092b690b4b964b460
private theorem box27034_8_gram33_checked : box27034_8_gram33.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram33_run (by decide +kernel)

def box27034_8_gram31 : Tree 12 := .split 1 0xb260 4 6 (-184002584813056) box27034_8_gram32 box27034_8_gram33
private theorem box27034_8_gram31_checked : box27034_8_gram31.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram31_run box27034_8_gram31_left_eq box27034_8_gram31_right_eq box27034_8_gram32_checked box27034_8_gram33_checked

private def box27034_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram30_right.bind (run row27034Orientation.signs 2 0xb460b260))).map Grid.toRows)
private def box27034_8_gram34_run0 : Option (Grid 12) := box27034_8_gram34_run0Rows.map Grid.ofRows
private theorem box27034_8_gram34_run0_eq : (box27034_8_gram30_right.bind (run row27034Orientation.signs 2 0xb460b260)) = box27034_8_gram34_run0 := by decide +kernel

private theorem box27034_8_gram34_run : box27034_8_gram30_right.bind (run row27034Orientation.signs 2 0xb460b260) = box27034_8_gram34_run0 :=
  box27034_8_gram34_run0_eq

private def box27034_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram34_run0 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box27034_8_gram34_left : Option (Grid 12) := box27034_8_gram34_leftRows.map Grid.ofRows
private theorem box27034_8_gram34_left_eq : splitChild? row27034Orientation.signs box27034_8_gram34_run0 0 0 4 6 (-184002584813056) false = box27034_8_gram34_left := by decide +kernel

private def box27034_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram34_run0 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box27034_8_gram34_right : Option (Grid 12) := box27034_8_gram34_rightRows.map Grid.ofRows
private theorem box27034_8_gram34_right_eq : splitChild? row27034Orientation.signs box27034_8_gram34_run0 0 0 4 6 (-184002584813056) true = box27034_8_gram34_right := by decide +kernel

private def box27034_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram34_left.bind (run row27034Orientation.signs 6 0x9064906292b0b96090b4b964))).map Grid.toRows)
private def box27034_8_gram35_run0 : Option (Grid 12) := box27034_8_gram35_run0Rows.map Grid.ofRows
private theorem box27034_8_gram35_run0_eq : (box27034_8_gram34_left.bind (run row27034Orientation.signs 6 0x9064906292b0b96090b4b964)) = box27034_8_gram35_run0 := by decide +kernel

private theorem box27034_8_gram35_run : box27034_8_gram34_left.bind (run row27034Orientation.signs 6 0x9064906292b0b96090b4b964) = box27034_8_gram35_run0 :=
  box27034_8_gram35_run0_eq

def box27034_8_gram35 : Tree 12 := .close 6 0x9064906292b0b96090b4b964
private theorem box27034_8_gram35_checked : box27034_8_gram35.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram34_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram35_run (by decide +kernel)

private def box27034_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram34_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460))).map Grid.toRows)
private def box27034_8_gram36_run0 : Option (Grid 12) := box27034_8_gram36_run0Rows.map Grid.ofRows
private theorem box27034_8_gram36_run0_eq : (box27034_8_gram34_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460)) = box27034_8_gram36_run0 := by decide +kernel

private theorem box27034_8_gram36_run : box27034_8_gram34_right.bind (run row27034Orientation.signs 5 0x429692b4b96442b0b460) = box27034_8_gram36_run0 :=
  box27034_8_gram36_run0_eq

def box27034_8_gram36 : Tree 12 := .close 5 0x429692b4b96442b0b460
private theorem box27034_8_gram36_checked : box27034_8_gram36.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram36_run (by decide +kernel)

def box27034_8_gram34 : Tree 12 := .split 2 0xb460b260 4 6 (-184002584813056) box27034_8_gram35 box27034_8_gram36
private theorem box27034_8_gram34_checked : box27034_8_gram34.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram30_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram34_run box27034_8_gram34_left_eq box27034_8_gram34_right_eq box27034_8_gram35_checked box27034_8_gram36_checked

def box27034_8_gram30 : Tree 12 := .split 6 0x9043936463406310614061b0 0 11 (-4828217418996) box27034_8_gram31 box27034_8_gram34
private theorem box27034_8_gram30_checked : box27034_8_gram30.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram28_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram30_run box27034_8_gram30_left_eq box27034_8_gram30_right_eq box27034_8_gram31_checked box27034_8_gram34_checked

def box27034_8_gram28 : Tree 12 := .split 1 0xb496 0 6 (55650315560374) box27034_8_gram29 box27034_8_gram30
private theorem box27034_8_gram28_checked : box27034_8_gram28.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram27_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram28_run box27034_8_gram28_left_eq box27034_8_gram28_right_eq box27034_8_gram29_checked box27034_8_gram30_checked

private theorem box27034_8_gram37_run : box27034_8_gram27_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram27_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram27_right

private def box27034_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram27_right 0 0 0 6 (55650315560374) false).map Grid.toRows)
private def box27034_8_gram37_left : Option (Grid 12) := box27034_8_gram37_leftRows.map Grid.ofRows
private theorem box27034_8_gram37_left_eq : splitChild? row27034Orientation.signs box27034_8_gram27_right 0 0 0 6 (55650315560374) false = box27034_8_gram37_left := by decide +kernel

private def box27034_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram27_right 0 0 0 6 (55650315560374) true).map Grid.toRows)
private def box27034_8_gram37_right : Option (Grid 12) := box27034_8_gram37_rightRows.map Grid.ofRows
private theorem box27034_8_gram37_right_eq : splitChild? row27034Orientation.signs box27034_8_gram27_right 0 0 0 6 (55650315560374) true = box27034_8_gram37_right := by decide +kernel

private def box27034_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram37_left.bind (run row27034Orientation.signs 5 0xb49664b0b9409062b460))).map Grid.toRows)
private def box27034_8_gram38_run0 : Option (Grid 12) := box27034_8_gram38_run0Rows.map Grid.ofRows
private theorem box27034_8_gram38_run0_eq : (box27034_8_gram37_left.bind (run row27034Orientation.signs 5 0xb49664b0b9409062b460)) = box27034_8_gram38_run0 := by decide +kernel

private theorem box27034_8_gram38_run : box27034_8_gram37_left.bind (run row27034Orientation.signs 5 0xb49664b0b9409062b460) = box27034_8_gram38_run0 :=
  box27034_8_gram38_run0_eq

def box27034_8_gram38 : Tree 12 := .close 5 0xb49664b0b9409062b460
private theorem box27034_8_gram38_checked : box27034_8_gram38.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram37_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram38_run (by decide +kernel)

private def box27034_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram37_right.bind (run row27034Orientation.signs 5 0x904393646340631061b0))).map Grid.toRows)
private def box27034_8_gram39_run0 : Option (Grid 12) := box27034_8_gram39_run0Rows.map Grid.ofRows
private theorem box27034_8_gram39_run0_eq : (box27034_8_gram37_right.bind (run row27034Orientation.signs 5 0x904393646340631061b0)) = box27034_8_gram39_run0 := by decide +kernel

private theorem box27034_8_gram39_run : box27034_8_gram37_right.bind (run row27034Orientation.signs 5 0x904393646340631061b0) = box27034_8_gram39_run0 :=
  box27034_8_gram39_run0_eq

private def box27034_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram39_run0 0 0 0 11 (-4828217418996) false).map Grid.toRows)
private def box27034_8_gram39_left : Option (Grid 12) := box27034_8_gram39_leftRows.map Grid.ofRows
private theorem box27034_8_gram39_left_eq : splitChild? row27034Orientation.signs box27034_8_gram39_run0 0 0 0 11 (-4828217418996) false = box27034_8_gram39_left := by decide +kernel

private def box27034_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram39_run0 0 0 0 11 (-4828217418996) true).map Grid.toRows)
private def box27034_8_gram39_right : Option (Grid 12) := box27034_8_gram39_rightRows.map Grid.ofRows
private theorem box27034_8_gram39_right_eq : splitChild? row27034Orientation.signs box27034_8_gram39_run0 0 0 0 11 (-4828217418996) true = box27034_8_gram39_right := by decide +kernel

private def box27034_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram39_left.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_8_gram40_run0 : Option (Grid 12) := box27034_8_gram40_run0Rows.map Grid.ofRows
private theorem box27034_8_gram40_run0_eq : (box27034_8_gram39_left.bind (run row27034Orientation.signs 1 0xb260)) = box27034_8_gram40_run0 := by decide +kernel

private theorem box27034_8_gram40_run : box27034_8_gram39_left.bind (run row27034Orientation.signs 1 0xb260) = box27034_8_gram40_run0 :=
  box27034_8_gram40_run0_eq

private def box27034_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram40_run0 0 0 4 6 (-137782141837352) false).map Grid.toRows)
private def box27034_8_gram40_left : Option (Grid 12) := box27034_8_gram40_leftRows.map Grid.ofRows
private theorem box27034_8_gram40_left_eq : splitChild? row27034Orientation.signs box27034_8_gram40_run0 0 0 4 6 (-137782141837352) false = box27034_8_gram40_left := by decide +kernel

private def box27034_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram40_run0 0 0 4 6 (-137782141837352) true).map Grid.toRows)
private def box27034_8_gram40_right : Option (Grid 12) := box27034_8_gram40_rightRows.map Grid.ofRows
private theorem box27034_8_gram40_right_eq : splitChild? row27034Orientation.signs box27034_8_gram40_run0 0 0 4 6 (-137782141837352) true = box27034_8_gram40_right := by decide +kernel

private def box27034_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram40_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460))).map Grid.toRows)
private def box27034_8_gram41_run0 : Option (Grid 12) := box27034_8_gram41_run0Rows.map Grid.ofRows
private theorem box27034_8_gram41_run0_eq : (box27034_8_gram40_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460)) = box27034_8_gram41_run0 := by decide +kernel

private theorem box27034_8_gram41_run : box27034_8_gram40_left.bind (run row27034Orientation.signs 7 0x9064906292b0b96090b4b964b460) = box27034_8_gram41_run0 :=
  box27034_8_gram41_run0_eq

def box27034_8_gram41 : Tree 12 := .close 7 0x9064906292b0b96090b4b964b460
private theorem box27034_8_gram41_checked : box27034_8_gram41.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram40_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram41_run (by decide +kernel)

private def box27034_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram40_right.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460))).map Grid.toRows)
private def box27034_8_gram42_run0 : Option (Grid 12) := box27034_8_gram42_run0Rows.map Grid.ofRows
private theorem box27034_8_gram42_run0_eq : (box27034_8_gram40_right.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460)) = box27034_8_gram42_run0 := by decide +kernel

private theorem box27034_8_gram42_run : box27034_8_gram40_right.bind (run row27034Orientation.signs 5 0x906292b090b4b964b460) = box27034_8_gram42_run0 :=
  box27034_8_gram42_run0_eq

def box27034_8_gram42 : Tree 12 := .close 5 0x906292b090b4b964b460
private theorem box27034_8_gram42_checked : box27034_8_gram42.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram40_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram42_run (by decide +kernel)

def box27034_8_gram40 : Tree 12 := .split 1 0xb260 4 6 (-137782141837352) box27034_8_gram41 box27034_8_gram42
private theorem box27034_8_gram40_checked : box27034_8_gram40.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram39_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram40_run box27034_8_gram40_left_eq box27034_8_gram40_right_eq box27034_8_gram41_checked box27034_8_gram42_checked

private def box27034_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram39_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96332b0b34042b0b460b260))).map Grid.toRows)
private def box27034_8_gram43_run0 : Option (Grid 12) := box27034_8_gram43_run0Rows.map Grid.ofRows
private theorem box27034_8_gram43_run0_eq : (box27034_8_gram39_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96332b0b34042b0b460b260)) = box27034_8_gram43_run0 := by decide +kernel

private theorem box27034_8_gram43_run : box27034_8_gram39_right.bind (run row27034Orientation.signs 9 0x6420429692b3b96332b0b34042b0b460b260) = box27034_8_gram43_run0 :=
  box27034_8_gram43_run0_eq

def box27034_8_gram43 : Tree 12 := .close 9 0x6420429692b3b96332b0b34042b0b460b260
private theorem box27034_8_gram43_checked : box27034_8_gram43.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram39_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram43_run (by decide +kernel)

def box27034_8_gram39 : Tree 12 := .split 5 0x904393646340631061b0 0 11 (-4828217418996) box27034_8_gram40 box27034_8_gram43
private theorem box27034_8_gram39_checked : box27034_8_gram39.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram37_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram39_run box27034_8_gram39_left_eq box27034_8_gram39_right_eq box27034_8_gram40_checked box27034_8_gram43_checked

def box27034_8_gram37 : Tree 12 := .split 0 0x0 0 6 (55650315560374) box27034_8_gram38 box27034_8_gram39
private theorem box27034_8_gram37_checked : box27034_8_gram37.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram27_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram37_run box27034_8_gram37_left_eq box27034_8_gram37_right_eq box27034_8_gram38_checked box27034_8_gram39_checked

def box27034_8_gram27 : Tree 12 := .split 1 0xb410 4 6 (-160892363325204) box27034_8_gram28 box27034_8_gram37
private theorem box27034_8_gram27_checked : box27034_8_gram27.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram27_run box27034_8_gram27_left_eq box27034_8_gram27_right_eq box27034_8_gram28_checked box27034_8_gram37_checked

def box27034_8_gram5 : Tree 12 := .split 2 0x90626140 0 11 (-28377220054541) box27034_8_gram6 box27034_8_gram27
private theorem box27034_8_gram5_checked : box27034_8_gram5.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram4_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram5_run box27034_8_gram5_left_eq box27034_8_gram5_right_eq box27034_8_gram6_checked box27034_8_gram27_checked

private theorem box27034_8_gram44_run : box27034_8_gram4_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram4_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram4_right

private def box27034_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram4_right 0 0 0 11 (-28377220054541) false).map Grid.toRows)
private def box27034_8_gram44_left : Option (Grid 12) := box27034_8_gram44_leftRows.map Grid.ofRows
private theorem box27034_8_gram44_left_eq : splitChild? row27034Orientation.signs box27034_8_gram4_right 0 0 0 11 (-28377220054541) false = box27034_8_gram44_left := by decide +kernel

private def box27034_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram4_right 0 0 0 11 (-28377220054541) true).map Grid.toRows)
private def box27034_8_gram44_right : Option (Grid 12) := box27034_8_gram44_rightRows.map Grid.ofRows
private theorem box27034_8_gram44_right_eq : splitChild? row27034Orientation.signs box27034_8_gram4_right 0 0 0 11 (-28377220054541) true = box27034_8_gram44_right := by decide +kernel

private def box27034_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram44_left.bind (run row27034Orientation.signs 9 0xb14060b2b460b26042b660b261b0b410b210))).map Grid.toRows)
private def box27034_8_gram45_run0 : Option (Grid 12) := box27034_8_gram45_run0Rows.map Grid.ofRows
private theorem box27034_8_gram45_run0_eq : (box27034_8_gram44_left.bind (run row27034Orientation.signs 9 0xb14060b2b460b26042b660b261b0b410b210)) = box27034_8_gram45_run0 := by decide +kernel

private theorem box27034_8_gram45_run : box27034_8_gram44_left.bind (run row27034Orientation.signs 9 0xb14060b2b460b26042b660b261b0b410b210) = box27034_8_gram45_run0 :=
  box27034_8_gram45_run0_eq

private def box27034_8_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram45_run0 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box27034_8_gram45_left : Option (Grid 12) := box27034_8_gram45_leftRows.map Grid.ofRows
private theorem box27034_8_gram45_left_eq : splitChild? row27034Orientation.signs box27034_8_gram45_run0 0 0 4 6 (-160892363325204) false = box27034_8_gram45_left := by decide +kernel

private def box27034_8_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram45_run0 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box27034_8_gram45_right : Option (Grid 12) := box27034_8_gram45_rightRows.map Grid.ofRows
private theorem box27034_8_gram45_right_eq : splitChild? row27034Orientation.signs box27034_8_gram45_run0 0 0 4 6 (-160892363325204) true = box27034_8_gram45_right := by decide +kernel

private def box27034_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram45_left.bind (run row27034Orientation.signs 24 0x209692b46094906292b1b26142b091b021606140429690b460b2b2614231b140321092b690b6b964b261b46021606140))).map Grid.toRows)
private def box27034_8_gram46_run0 : Option (Grid 12) := box27034_8_gram46_run0Rows.map Grid.ofRows
private theorem box27034_8_gram46_run0_eq : (box27034_8_gram45_left.bind (run row27034Orientation.signs 24 0x209692b46094906292b1b26142b091b021606140429690b460b2b2614231b140321092b690b6b964b261b46021606140)) = box27034_8_gram46_run0 := by decide +kernel

private theorem box27034_8_gram46_run : box27034_8_gram45_left.bind (run row27034Orientation.signs 24 0x209692b46094906292b1b26142b091b021606140429690b460b2b2614231b140321092b690b6b964b261b46021606140) = box27034_8_gram46_run0 :=
  box27034_8_gram46_run0_eq

def box27034_8_gram46 : Tree 12 := .close 24 0x209692b46094906292b1b26142b091b021606140429690b460b2b2614231b140321092b690b6b964b261b46021606140
private theorem box27034_8_gram46_checked : box27034_8_gram46.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram45_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram46_run (by decide +kernel)

private def box27034_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram45_right.bind (run row27034Orientation.signs 4 0x9043936463106140))).map Grid.toRows)
private def box27034_8_gram47_run0 : Option (Grid 12) := box27034_8_gram47_run0Rows.map Grid.ofRows
private theorem box27034_8_gram47_run0_eq : (box27034_8_gram45_right.bind (run row27034Orientation.signs 4 0x9043936463106140)) = box27034_8_gram47_run0 := by decide +kernel

private theorem box27034_8_gram47_run : box27034_8_gram45_right.bind (run row27034Orientation.signs 4 0x9043936463106140) = box27034_8_gram47_run0 :=
  box27034_8_gram47_run0_eq

private def box27034_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram47_run0 0 0 0 11 (-51926222690086) false).map Grid.toRows)
private def box27034_8_gram47_left : Option (Grid 12) := box27034_8_gram47_leftRows.map Grid.ofRows
private theorem box27034_8_gram47_left_eq : splitChild? row27034Orientation.signs box27034_8_gram47_run0 0 0 0 11 (-51926222690086) false = box27034_8_gram47_left := by decide +kernel

private def box27034_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram47_run0 0 0 0 11 (-51926222690086) true).map Grid.toRows)
private def box27034_8_gram47_right : Option (Grid 12) := box27034_8_gram47_rightRows.map Grid.ofRows
private theorem box27034_8_gram47_right_eq : splitChild? row27034Orientation.signs box27034_8_gram47_run0 0 0 0 11 (-51926222690086) true = box27034_8_gram47_right := by decide +kernel

private def box27034_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram47_left.bind (run row27034Orientation.signs 16 0x906460b2906292b1b26191b02160b140614090b4b96460b261b0b460b260b410))).map Grid.toRows)
private def box27034_8_gram48_run0 : Option (Grid 12) := box27034_8_gram48_run0Rows.map Grid.ofRows
private theorem box27034_8_gram48_run0_eq : (box27034_8_gram47_left.bind (run row27034Orientation.signs 16 0x906460b2906292b1b26191b02160b140614090b4b96460b261b0b460b260b410)) = box27034_8_gram48_run0 := by decide +kernel

private theorem box27034_8_gram48_run : box27034_8_gram47_left.bind (run row27034Orientation.signs 16 0x906460b2906292b1b26191b02160b140614090b4b96460b261b0b460b260b410) = box27034_8_gram48_run0 :=
  box27034_8_gram48_run0_eq

def box27034_8_gram48 : Tree 12 := .close 16 0x906460b2906292b1b26191b02160b140614090b4b96460b261b0b460b260b410
private theorem box27034_8_gram48_checked : box27034_8_gram48.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram47_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram48_run (by decide +kernel)

private def box27034_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram47_right.bind (run row27034Orientation.signs 5 0x90b6b96421b0b260b410))).map Grid.toRows)
private def box27034_8_gram49_run0 : Option (Grid 12) := box27034_8_gram49_run0Rows.map Grid.ofRows
private theorem box27034_8_gram49_run0_eq : (box27034_8_gram47_right.bind (run row27034Orientation.signs 5 0x90b6b96421b0b260b410)) = box27034_8_gram49_run0 := by decide +kernel

private theorem box27034_8_gram49_run : box27034_8_gram47_right.bind (run row27034Orientation.signs 5 0x90b6b96421b0b260b410) = box27034_8_gram49_run0 :=
  box27034_8_gram49_run0_eq

private def box27034_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram49_run0 0 0 4 6 (-137782141837352) false).map Grid.toRows)
private def box27034_8_gram49_left : Option (Grid 12) := box27034_8_gram49_leftRows.map Grid.ofRows
private theorem box27034_8_gram49_left_eq : splitChild? row27034Orientation.signs box27034_8_gram49_run0 0 0 4 6 (-137782141837352) false = box27034_8_gram49_left := by decide +kernel

private def box27034_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram49_run0 0 0 4 6 (-137782141837352) true).map Grid.toRows)
private def box27034_8_gram49_right : Option (Grid 12) := box27034_8_gram49_rightRows.map Grid.ofRows
private theorem box27034_8_gram49_right_eq : splitChild? row27034Orientation.signs box27034_8_gram49_run0 0 0 4 6 (-137782141837352) true = box27034_8_gram49_right := by decide +kernel

private def box27034_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram49_left.bind (run row27034Orientation.signs 11 0x9062923191b0321090b4b9649364b460216063406140))).map Grid.toRows)
private def box27034_8_gram50_run0 : Option (Grid 12) := box27034_8_gram50_run0Rows.map Grid.ofRows
private theorem box27034_8_gram50_run0_eq : (box27034_8_gram49_left.bind (run row27034Orientation.signs 11 0x9062923191b0321090b4b9649364b460216063406140)) = box27034_8_gram50_run0 := by decide +kernel

private theorem box27034_8_gram50_run : box27034_8_gram49_left.bind (run row27034Orientation.signs 11 0x9062923191b0321090b4b9649364b460216063406140) = box27034_8_gram50_run0 :=
  box27034_8_gram50_run0_eq

def box27034_8_gram50 : Tree 12 := .close 11 0x9062923191b0321090b4b9649364b460216063406140
private theorem box27034_8_gram50_checked : box27034_8_gram50.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram49_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram50_run (by decide +kernel)

private def box27034_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram49_right.bind (run row27034Orientation.signs 6 0x60949064906292b690b4b964))).map Grid.toRows)
private def box27034_8_gram51_run0 : Option (Grid 12) := box27034_8_gram51_run0Rows.map Grid.ofRows
private theorem box27034_8_gram51_run0_eq : (box27034_8_gram49_right.bind (run row27034Orientation.signs 6 0x60949064906292b690b4b964)) = box27034_8_gram51_run0 := by decide +kernel

private theorem box27034_8_gram51_run : box27034_8_gram49_right.bind (run row27034Orientation.signs 6 0x60949064906292b690b4b964) = box27034_8_gram51_run0 :=
  box27034_8_gram51_run0_eq

def box27034_8_gram51 : Tree 12 := .close 6 0x60949064906292b690b4b964
private theorem box27034_8_gram51_checked : box27034_8_gram51.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram49_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram51_run (by decide +kernel)

def box27034_8_gram49 : Tree 12 := .split 5 0x90b6b96421b0b260b410 4 6 (-137782141837352) box27034_8_gram50 box27034_8_gram51
private theorem box27034_8_gram49_checked : box27034_8_gram49.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram47_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram49_run box27034_8_gram49_left_eq box27034_8_gram49_right_eq box27034_8_gram50_checked box27034_8_gram51_checked

def box27034_8_gram47 : Tree 12 := .split 4 0x9043936463106140 0 11 (-51926222690086) box27034_8_gram48 box27034_8_gram49
private theorem box27034_8_gram47_checked : box27034_8_gram47.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram45_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram47_run box27034_8_gram47_left_eq box27034_8_gram47_right_eq box27034_8_gram48_checked box27034_8_gram49_checked

def box27034_8_gram45 : Tree 12 := .split 9 0xb14060b2b460b26042b660b261b0b410b210 4 6 (-160892363325204) box27034_8_gram46 box27034_8_gram47
private theorem box27034_8_gram45_checked : box27034_8_gram45.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram44_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram45_run box27034_8_gram45_left_eq box27034_8_gram45_right_eq box27034_8_gram46_checked box27034_8_gram47_checked

private def box27034_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram44_right.bind (run row27034Orientation.signs 2 0x60b2b410))).map Grid.toRows)
private def box27034_8_gram52_run0 : Option (Grid 12) := box27034_8_gram52_run0Rows.map Grid.ofRows
private theorem box27034_8_gram52_run0_eq : (box27034_8_gram44_right.bind (run row27034Orientation.signs 2 0x60b2b410)) = box27034_8_gram52_run0 := by decide +kernel

private theorem box27034_8_gram52_run : box27034_8_gram44_right.bind (run row27034Orientation.signs 2 0x60b2b410) = box27034_8_gram52_run0 :=
  box27034_8_gram52_run0_eq

private def box27034_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram52_run0 0 0 4 6 (-160892363325204) false).map Grid.toRows)
private def box27034_8_gram52_left : Option (Grid 12) := box27034_8_gram52_leftRows.map Grid.ofRows
private theorem box27034_8_gram52_left_eq : splitChild? row27034Orientation.signs box27034_8_gram52_run0 0 0 4 6 (-160892363325204) false = box27034_8_gram52_left := by decide +kernel

private def box27034_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram52_run0 0 0 4 6 (-160892363325204) true).map Grid.toRows)
private def box27034_8_gram52_right : Option (Grid 12) := box27034_8_gram52_rightRows.map Grid.ofRows
private theorem box27034_8_gram52_right_eq : splitChild? row27034Orientation.signs box27034_8_gram52_run0 0 0 4 6 (-160892363325204) true = box27034_8_gram52_right := by decide +kernel

private def box27034_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram52_left.bind (run row27034Orientation.signs 3 0x42b6b4966394))).map Grid.toRows)
private def box27034_8_gram53_run0 : Option (Grid 12) := box27034_8_gram53_run0Rows.map Grid.ofRows
private theorem box27034_8_gram53_run0_eq : (box27034_8_gram52_left.bind (run row27034Orientation.signs 3 0x42b6b4966394)) = box27034_8_gram53_run0 := by decide +kernel

private theorem box27034_8_gram53_run : box27034_8_gram52_left.bind (run row27034Orientation.signs 3 0x42b6b4966394) = box27034_8_gram53_run0 :=
  box27034_8_gram53_run0_eq

private def box27034_8_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram53_run0 0 0 0 6 (121851958038530) false).map Grid.toRows)
private def box27034_8_gram53_left : Option (Grid 12) := box27034_8_gram53_leftRows.map Grid.ofRows
private theorem box27034_8_gram53_left_eq : splitChild? row27034Orientation.signs box27034_8_gram53_run0 0 0 0 6 (121851958038530) false = box27034_8_gram53_left := by decide +kernel

private def box27034_8_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram53_run0 0 0 0 6 (121851958038530) true).map Grid.toRows)
private def box27034_8_gram53_right : Option (Grid 12) := box27034_8_gram53_rightRows.map Grid.ofRows
private theorem box27034_8_gram53_right_eq : splitChild? row27034Orientation.signs box27034_8_gram53_run0 0 0 0 6 (121851958038530) true = box27034_8_gram53_right := by decide +kernel

private def box27034_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram53_left.bind (run row27034Orientation.signs 3 0x936490626340))).map Grid.toRows)
private def box27034_8_gram54_run0 : Option (Grid 12) := box27034_8_gram54_run0Rows.map Grid.ofRows
private theorem box27034_8_gram54_run0_eq : (box27034_8_gram53_left.bind (run row27034Orientation.signs 3 0x936490626340)) = box27034_8_gram54_run0 := by decide +kernel

private theorem box27034_8_gram54_run : box27034_8_gram53_left.bind (run row27034Orientation.signs 3 0x936490626340) = box27034_8_gram54_run0 :=
  box27034_8_gram54_run0_eq

private def box27034_8_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram54_run0 0 0 0 11 (-4828217418996) false).map Grid.toRows)
private def box27034_8_gram54_left : Option (Grid 12) := box27034_8_gram54_leftRows.map Grid.ofRows
private theorem box27034_8_gram54_left_eq : splitChild? row27034Orientation.signs box27034_8_gram54_run0 0 0 0 11 (-4828217418996) false = box27034_8_gram54_left := by decide +kernel

private def box27034_8_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram54_run0 0 0 0 11 (-4828217418996) true).map Grid.toRows)
private def box27034_8_gram54_right : Option (Grid 12) := box27034_8_gram54_rightRows.map Grid.ofRows
private theorem box27034_8_gram54_right_eq : splitChild? row27034Orientation.signs box27034_8_gram54_run0 0 0 0 11 (-4828217418996) true = box27034_8_gram54_right := by decide +kernel

private def box27034_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram54_left.bind (run row27034Orientation.signs 3 0x90b6b260b410))).map Grid.toRows)
private def box27034_8_gram55_run0 : Option (Grid 12) := box27034_8_gram55_run0Rows.map Grid.ofRows
private theorem box27034_8_gram55_run0_eq : (box27034_8_gram54_left.bind (run row27034Orientation.signs 3 0x90b6b260b410)) = box27034_8_gram55_run0 := by decide +kernel

private theorem box27034_8_gram55_run : box27034_8_gram54_left.bind (run row27034Orientation.signs 3 0x90b6b260b410) = box27034_8_gram55_run0 :=
  box27034_8_gram55_run0_eq

private def box27034_8_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram55_run0 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box27034_8_gram55_left : Option (Grid 12) := box27034_8_gram55_leftRows.map Grid.ofRows
private theorem box27034_8_gram55_left_eq : splitChild? row27034Orientation.signs box27034_8_gram55_run0 0 0 4 6 (-184002584813056) false = box27034_8_gram55_left := by decide +kernel

private def box27034_8_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram55_run0 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box27034_8_gram55_right : Option (Grid 12) := box27034_8_gram55_rightRows.map Grid.ofRows
private theorem box27034_8_gram55_right_eq : splitChild? row27034Orientation.signs box27034_8_gram55_run0 0 0 4 6 (-184002584813056) true = box27034_8_gram55_right := by decide +kernel

private def box27034_8_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram55_left.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460))).map Grid.toRows)
private def box27034_8_gram56_run0 : Option (Grid 12) := box27034_8_gram56_run0Rows.map Grid.ofRows
private theorem box27034_8_gram56_run0_eq : (box27034_8_gram55_left.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460)) = box27034_8_gram56_run0 := by decide +kernel

private theorem box27034_8_gram56_run : box27034_8_gram55_left.bind (run row27034Orientation.signs 6 0xb960b92092b690b4b964b460) = box27034_8_gram56_run0 :=
  box27034_8_gram56_run0_eq

def box27034_8_gram56 : Tree 12 := .close 6 0xb960b92092b690b4b964b460
private theorem box27034_8_gram56_checked : box27034_8_gram56.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram55_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram56_run (by decide +kernel)

private def box27034_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram55_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964))).map Grid.toRows)
private def box27034_8_gram57_run0 : Option (Grid 12) := box27034_8_gram57_run0Rows.map Grid.ofRows
private theorem box27034_8_gram57_run0_eq : (box27034_8_gram55_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964)) = box27034_8_gram57_run0 := by decide +kernel

private theorem box27034_8_gram57_run : box27034_8_gram55_right.bind (run row27034Orientation.signs 5 0x906292b092b690b4b964) = box27034_8_gram57_run0 :=
  box27034_8_gram57_run0_eq

def box27034_8_gram57 : Tree 12 := .close 5 0x906292b092b690b4b964
private theorem box27034_8_gram57_checked : box27034_8_gram57.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram55_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram57_run (by decide +kernel)

def box27034_8_gram55 : Tree 12 := .split 3 0x90b6b260b410 4 6 (-184002584813056) box27034_8_gram56 box27034_8_gram57
private theorem box27034_8_gram55_checked : box27034_8_gram55.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram54_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram55_run box27034_8_gram55_left_eq box27034_8_gram55_right_eq box27034_8_gram56_checked box27034_8_gram57_checked

private def box27034_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram54_right.bind (run row27034Orientation.signs 1 0xb260))).map Grid.toRows)
private def box27034_8_gram58_run0 : Option (Grid 12) := box27034_8_gram58_run0Rows.map Grid.ofRows
private theorem box27034_8_gram58_run0_eq : (box27034_8_gram54_right.bind (run row27034Orientation.signs 1 0xb260)) = box27034_8_gram58_run0 := by decide +kernel

private theorem box27034_8_gram58_run : box27034_8_gram54_right.bind (run row27034Orientation.signs 1 0xb260) = box27034_8_gram58_run0 :=
  box27034_8_gram58_run0_eq

private def box27034_8_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram58_run0 0 0 4 6 (-184002584813056) false).map Grid.toRows)
private def box27034_8_gram58_left : Option (Grid 12) := box27034_8_gram58_leftRows.map Grid.ofRows
private theorem box27034_8_gram58_left_eq : splitChild? row27034Orientation.signs box27034_8_gram58_run0 0 0 4 6 (-184002584813056) false = box27034_8_gram58_left := by decide +kernel

private def box27034_8_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram58_run0 0 0 4 6 (-184002584813056) true).map Grid.toRows)
private def box27034_8_gram58_right : Option (Grid 12) := box27034_8_gram58_rightRows.map Grid.ofRows
private theorem box27034_8_gram58_right_eq : splitChild? row27034Orientation.signs box27034_8_gram58_run0 0 0 4 6 (-184002584813056) true = box27034_8_gram58_right := by decide +kernel

private def box27034_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram58_left.bind (run row27034Orientation.signs 7 0xb094b964906292b6b496b964b460))).map Grid.toRows)
private def box27034_8_gram59_run0 : Option (Grid 12) := box27034_8_gram59_run0Rows.map Grid.ofRows
private theorem box27034_8_gram59_run0_eq : (box27034_8_gram58_left.bind (run row27034Orientation.signs 7 0xb094b964906292b6b496b964b460)) = box27034_8_gram59_run0 := by decide +kernel

private theorem box27034_8_gram59_run : box27034_8_gram58_left.bind (run row27034Orientation.signs 7 0xb094b964906292b6b496b964b460) = box27034_8_gram59_run0 :=
  box27034_8_gram59_run0_eq

def box27034_8_gram59 : Tree 12 := .close 7 0xb094b964906292b6b496b964b460
private theorem box27034_8_gram59_checked : box27034_8_gram59.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram58_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram59_run (by decide +kernel)

private def box27034_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram58_right.bind (run row27034Orientation.signs 7 0x906292b090b4b9649063b4606340))).map Grid.toRows)
private def box27034_8_gram60_run0 : Option (Grid 12) := box27034_8_gram60_run0Rows.map Grid.ofRows
private theorem box27034_8_gram60_run0_eq : (box27034_8_gram58_right.bind (run row27034Orientation.signs 7 0x906292b090b4b9649063b4606340)) = box27034_8_gram60_run0 := by decide +kernel

private theorem box27034_8_gram60_run : box27034_8_gram58_right.bind (run row27034Orientation.signs 7 0x906292b090b4b9649063b4606340) = box27034_8_gram60_run0 :=
  box27034_8_gram60_run0_eq

def box27034_8_gram60 : Tree 12 := .close 7 0x906292b090b4b9649063b4606340
private theorem box27034_8_gram60_checked : box27034_8_gram60.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram58_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram60_run (by decide +kernel)

def box27034_8_gram58 : Tree 12 := .split 1 0xb260 4 6 (-184002584813056) box27034_8_gram59 box27034_8_gram60
private theorem box27034_8_gram58_checked : box27034_8_gram58.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram54_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram58_run box27034_8_gram58_left_eq box27034_8_gram58_right_eq box27034_8_gram59_checked box27034_8_gram60_checked

def box27034_8_gram54 : Tree 12 := .split 3 0x936490626340 0 11 (-4828217418996) box27034_8_gram55 box27034_8_gram58
private theorem box27034_8_gram54_checked : box27034_8_gram54.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram53_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram54_run box27034_8_gram54_left_eq box27034_8_gram54_right_eq box27034_8_gram55_checked box27034_8_gram58_checked

private def box27034_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram53_right.bind (run row27034Orientation.signs 9 0x90622160614090b6b96460b261b0b460b260))).map Grid.toRows)
private def box27034_8_gram61_run0 : Option (Grid 12) := box27034_8_gram61_run0Rows.map Grid.ofRows
private theorem box27034_8_gram61_run0_eq : (box27034_8_gram53_right.bind (run row27034Orientation.signs 9 0x90622160614090b6b96460b261b0b460b260)) = box27034_8_gram61_run0 := by decide +kernel

private theorem box27034_8_gram61_run : box27034_8_gram53_right.bind (run row27034Orientation.signs 9 0x90622160614090b6b96460b261b0b460b260) = box27034_8_gram61_run0 :=
  box27034_8_gram61_run0_eq

private def box27034_8_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram61_run0 0 0 0 11 (-4828217418996) false).map Grid.toRows)
private def box27034_8_gram61_left : Option (Grid 12) := box27034_8_gram61_leftRows.map Grid.ofRows
private theorem box27034_8_gram61_left_eq : splitChild? row27034Orientation.signs box27034_8_gram61_run0 0 0 0 11 (-4828217418996) false = box27034_8_gram61_left := by decide +kernel

private def box27034_8_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram61_run0 0 0 0 11 (-4828217418996) true).map Grid.toRows)
private def box27034_8_gram61_right : Option (Grid 12) := box27034_8_gram61_rightRows.map Grid.ofRows
private theorem box27034_8_gram61_right_eq : splitChild? row27034Orientation.signs box27034_8_gram61_run0 0 0 0 11 (-4828217418996) true = box27034_8_gram61_right := by decide +kernel

private def box27034_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram61_left.bind (run row27034Orientation.signs 21 0xb261b290b960926021609240b1406140b92092b690b4b96460b2b26164b042b061b0b460b260b140b410))).map Grid.toRows)
private def box27034_8_gram62_run0 : Option (Grid 12) := box27034_8_gram62_run0Rows.map Grid.ofRows
private theorem box27034_8_gram62_run0_eq : (box27034_8_gram61_left.bind (run row27034Orientation.signs 21 0xb261b290b960926021609240b1406140b92092b690b4b96460b2b26164b042b061b0b460b260b140b410)) = box27034_8_gram62_run0 := by decide +kernel

private theorem box27034_8_gram62_run : box27034_8_gram61_left.bind (run row27034Orientation.signs 21 0xb261b290b960926021609240b1406140b92092b690b4b96460b2b26164b042b061b0b460b260b140b410) = box27034_8_gram62_run0 :=
  box27034_8_gram62_run0_eq

def box27034_8_gram62 : Tree 12 := .close 21 0xb261b290b960926021609240b1406140b92092b690b4b96460b2b26164b042b061b0b460b260b140b410
private theorem box27034_8_gram62_checked : box27034_8_gram62.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram61_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram62_run (by decide +kernel)

private def box27034_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram61_right.bind (run row27034Orientation.signs 9 0xb940b42042969062924090b442b0b260b410))).map Grid.toRows)
private def box27034_8_gram63_run0 : Option (Grid 12) := box27034_8_gram63_run0Rows.map Grid.ofRows
private theorem box27034_8_gram63_run0_eq : (box27034_8_gram61_right.bind (run row27034Orientation.signs 9 0xb940b42042969062924090b442b0b260b410)) = box27034_8_gram63_run0 := by decide +kernel

private theorem box27034_8_gram63_run : box27034_8_gram61_right.bind (run row27034Orientation.signs 9 0xb940b42042969062924090b442b0b260b410) = box27034_8_gram63_run0 :=
  box27034_8_gram63_run0_eq

def box27034_8_gram63 : Tree 12 := .close 9 0xb940b42042969062924090b442b0b260b410
private theorem box27034_8_gram63_checked : box27034_8_gram63.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram61_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram63_run (by decide +kernel)

def box27034_8_gram61 : Tree 12 := .split 9 0x90622160614090b6b96460b261b0b460b260 0 11 (-4828217418996) box27034_8_gram62 box27034_8_gram63
private theorem box27034_8_gram61_checked : box27034_8_gram61.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram53_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram61_run box27034_8_gram61_left_eq box27034_8_gram61_right_eq box27034_8_gram62_checked box27034_8_gram63_checked

def box27034_8_gram53 : Tree 12 := .split 3 0x42b6b4966394 0 6 (121851958038530) box27034_8_gram54 box27034_8_gram61
private theorem box27034_8_gram53_checked : box27034_8_gram53.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram52_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram53_run box27034_8_gram53_left_eq box27034_8_gram53_right_eq box27034_8_gram54_checked box27034_8_gram61_checked

private theorem box27034_8_gram64_run : box27034_8_gram52_right.bind (run row27034Orientation.signs 0 0x0) = box27034_8_gram52_right :=
  run_from_zero row27034Orientation.signs 0 box27034_8_gram52_right

private def box27034_8_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram52_right 0 0 0 6 (121851958038530) false).map Grid.toRows)
private def box27034_8_gram64_left : Option (Grid 12) := box27034_8_gram64_leftRows.map Grid.ofRows
private theorem box27034_8_gram64_left_eq : splitChild? row27034Orientation.signs box27034_8_gram52_right 0 0 0 6 (121851958038530) false = box27034_8_gram64_left := by decide +kernel

private def box27034_8_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram52_right 0 0 0 6 (121851958038530) true).map Grid.toRows)
private def box27034_8_gram64_right : Option (Grid 12) := box27034_8_gram64_rightRows.map Grid.ofRows
private theorem box27034_8_gram64_right_eq : splitChild? row27034Orientation.signs box27034_8_gram52_right 0 0 0 6 (121851958038530) true = box27034_8_gram64_right := by decide +kernel

private def box27034_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram64_left.bind (run row27034Orientation.signs 1 0x6140))).map Grid.toRows)
private def box27034_8_gram65_run0 : Option (Grid 12) := box27034_8_gram65_run0Rows.map Grid.ofRows
private theorem box27034_8_gram65_run0_eq : (box27034_8_gram64_left.bind (run row27034Orientation.signs 1 0x6140)) = box27034_8_gram65_run0 := by decide +kernel

private theorem box27034_8_gram65_run : box27034_8_gram64_left.bind (run row27034Orientation.signs 1 0x6140) = box27034_8_gram65_run0 :=
  box27034_8_gram65_run0_eq

private def box27034_8_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram65_run0 0 0 0 11 (-4828217418996) false).map Grid.toRows)
private def box27034_8_gram65_left : Option (Grid 12) := box27034_8_gram65_leftRows.map Grid.ofRows
private theorem box27034_8_gram65_left_eq : splitChild? row27034Orientation.signs box27034_8_gram65_run0 0 0 0 11 (-4828217418996) false = box27034_8_gram65_left := by decide +kernel

private def box27034_8_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram65_run0 0 0 0 11 (-4828217418996) true).map Grid.toRows)
private def box27034_8_gram65_right : Option (Grid 12) := box27034_8_gram65_rightRows.map Grid.ofRows
private theorem box27034_8_gram65_right_eq : splitChild? row27034Orientation.signs box27034_8_gram65_run0 0 0 0 11 (-4828217418996) true = box27034_8_gram65_right := by decide +kernel

private def box27034_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram65_left.bind (run row27034Orientation.signs 4 0x9364631061b0b260))).map Grid.toRows)
private def box27034_8_gram66_run0 : Option (Grid 12) := box27034_8_gram66_run0Rows.map Grid.ofRows
private theorem box27034_8_gram66_run0_eq : (box27034_8_gram65_left.bind (run row27034Orientation.signs 4 0x9364631061b0b260)) = box27034_8_gram66_run0 := by decide +kernel

private theorem box27034_8_gram66_run : box27034_8_gram65_left.bind (run row27034Orientation.signs 4 0x9364631061b0b260) = box27034_8_gram66_run0 :=
  box27034_8_gram66_run0_eq

private def box27034_8_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram66_run0 0 0 4 6 (-137782141837352) false).map Grid.toRows)
private def box27034_8_gram66_left : Option (Grid 12) := box27034_8_gram66_leftRows.map Grid.ofRows
private theorem box27034_8_gram66_left_eq : splitChild? row27034Orientation.signs box27034_8_gram66_run0 0 0 4 6 (-137782141837352) false = box27034_8_gram66_left := by decide +kernel

private def box27034_8_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram66_run0 0 0 4 6 (-137782141837352) true).map Grid.toRows)
private def box27034_8_gram66_right : Option (Grid 12) := box27034_8_gram66_rightRows.map Grid.ofRows
private theorem box27034_8_gram66_right_eq : splitChild? row27034Orientation.signs box27034_8_gram66_run0 0 0 4 6 (-137782141837352) true = box27034_8_gram66_right := by decide +kernel

private def box27034_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram66_left.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_8_gram67_run0 : Option (Grid 12) := box27034_8_gram67_run0Rows.map Grid.ofRows
private theorem box27034_8_gram67_run0_eq : (box27034_8_gram66_left.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340)) = box27034_8_gram67_run0 := by decide +kernel

private theorem box27034_8_gram67_run : box27034_8_gram66_left.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340) = box27034_8_gram67_run0 :=
  box27034_8_gram67_run0_eq

def box27034_8_gram67 : Tree 12 := .close 8 0x9064906292b690b4b9649063b4606340
private theorem box27034_8_gram67_checked : box27034_8_gram67.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram66_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram67_run (by decide +kernel)

private def box27034_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram66_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_8_gram68_run0 : Option (Grid 12) := box27034_8_gram68_run0Rows.map Grid.ofRows
private theorem box27034_8_gram68_run0_eq : (box27034_8_gram66_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340)) = box27034_8_gram68_run0 := by decide +kernel

private theorem box27034_8_gram68_run : box27034_8_gram66_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340) = box27034_8_gram68_run0 :=
  box27034_8_gram68_run0_eq

def box27034_8_gram68 : Tree 12 := .close 8 0x9064906292b690b4b9649063b4606340
private theorem box27034_8_gram68_checked : box27034_8_gram68.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram66_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram68_run (by decide +kernel)

def box27034_8_gram66 : Tree 12 := .split 4 0x9364631061b0b260 4 6 (-137782141837352) box27034_8_gram67 box27034_8_gram68
private theorem box27034_8_gram66_checked : box27034_8_gram66.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram65_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram66_run box27034_8_gram66_left_eq box27034_8_gram66_right_eq box27034_8_gram67_checked box27034_8_gram68_checked

private def box27034_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram65_right.bind (run row27034Orientation.signs 10 0x936432b0b34063403240631042b061b0b460b260))).map Grid.toRows)
private def box27034_8_gram69_run0 : Option (Grid 12) := box27034_8_gram69_run0Rows.map Grid.ofRows
private theorem box27034_8_gram69_run0_eq : (box27034_8_gram65_right.bind (run row27034Orientation.signs 10 0x936432b0b34063403240631042b061b0b460b260)) = box27034_8_gram69_run0 := by decide +kernel

private theorem box27034_8_gram69_run : box27034_8_gram65_right.bind (run row27034Orientation.signs 10 0x936432b0b34063403240631042b061b0b460b260) = box27034_8_gram69_run0 :=
  box27034_8_gram69_run0_eq

private def box27034_8_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram69_run0 0 0 4 6 (-137782141837352) false).map Grid.toRows)
private def box27034_8_gram69_left : Option (Grid 12) := box27034_8_gram69_leftRows.map Grid.ofRows
private theorem box27034_8_gram69_left_eq : splitChild? row27034Orientation.signs box27034_8_gram69_run0 0 0 4 6 (-137782141837352) false = box27034_8_gram69_left := by decide +kernel

private def box27034_8_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram69_run0 0 0 4 6 (-137782141837352) true).map Grid.toRows)
private def box27034_8_gram69_right : Option (Grid 12) := box27034_8_gram69_rightRows.map Grid.ofRows
private theorem box27034_8_gram69_right_eq : splitChild? row27034Orientation.signs box27034_8_gram69_run0 0 0 4 6 (-137782141837352) true = box27034_8_gram69_right := by decide +kernel

private def box27034_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram69_left.bind (run row27034Orientation.signs 5 0x6420429692b3b9636340))).map Grid.toRows)
private def box27034_8_gram70_run0 : Option (Grid 12) := box27034_8_gram70_run0Rows.map Grid.ofRows
private theorem box27034_8_gram70_run0_eq : (box27034_8_gram69_left.bind (run row27034Orientation.signs 5 0x6420429692b3b9636340)) = box27034_8_gram70_run0 := by decide +kernel

private theorem box27034_8_gram70_run : box27034_8_gram69_left.bind (run row27034Orientation.signs 5 0x6420429692b3b9636340) = box27034_8_gram70_run0 :=
  box27034_8_gram70_run0_eq

def box27034_8_gram70 : Tree 12 := .close 5 0x6420429692b3b9636340
private theorem box27034_8_gram70_checked : box27034_8_gram70.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram69_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram70_run (by decide +kernel)

private def box27034_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram69_right.bind (run row27034Orientation.signs 5 0x6420429692b3b9636340))).map Grid.toRows)
private def box27034_8_gram71_run0 : Option (Grid 12) := box27034_8_gram71_run0Rows.map Grid.ofRows
private theorem box27034_8_gram71_run0_eq : (box27034_8_gram69_right.bind (run row27034Orientation.signs 5 0x6420429692b3b9636340)) = box27034_8_gram71_run0 := by decide +kernel

private theorem box27034_8_gram71_run : box27034_8_gram69_right.bind (run row27034Orientation.signs 5 0x6420429692b3b9636340) = box27034_8_gram71_run0 :=
  box27034_8_gram71_run0_eq

def box27034_8_gram71 : Tree 12 := .close 5 0x6420429692b3b9636340
private theorem box27034_8_gram71_checked : box27034_8_gram71.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram69_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram71_run (by decide +kernel)

def box27034_8_gram69 : Tree 12 := .split 10 0x936432b0b34063403240631042b061b0b460b260 4 6 (-137782141837352) box27034_8_gram70 box27034_8_gram71
private theorem box27034_8_gram69_checked : box27034_8_gram69.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram65_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram69_run box27034_8_gram69_left_eq box27034_8_gram69_right_eq box27034_8_gram70_checked box27034_8_gram71_checked

def box27034_8_gram65 : Tree 12 := .split 1 0x6140 0 11 (-4828217418996) box27034_8_gram66 box27034_8_gram69
private theorem box27034_8_gram65_checked : box27034_8_gram65.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram64_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram65_run box27034_8_gram65_left_eq box27034_8_gram65_right_eq box27034_8_gram66_checked box27034_8_gram69_checked

private def box27034_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram64_right.bind (run row27034Orientation.signs 10 0x9143936463406310614060b261b0b26060b2b260))).map Grid.toRows)
private def box27034_8_gram72_run0 : Option (Grid 12) := box27034_8_gram72_run0Rows.map Grid.ofRows
private theorem box27034_8_gram72_run0_eq : (box27034_8_gram64_right.bind (run row27034Orientation.signs 10 0x9143936463406310614060b261b0b26060b2b260)) = box27034_8_gram72_run0 := by decide +kernel

private theorem box27034_8_gram72_run : box27034_8_gram64_right.bind (run row27034Orientation.signs 10 0x9143936463406310614060b261b0b26060b2b260) = box27034_8_gram72_run0 :=
  box27034_8_gram72_run0_eq

private def box27034_8_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram72_run0 0 0 0 11 (-4828217418996) false).map Grid.toRows)
private def box27034_8_gram72_left : Option (Grid 12) := box27034_8_gram72_leftRows.map Grid.ofRows
private theorem box27034_8_gram72_left_eq : splitChild? row27034Orientation.signs box27034_8_gram72_run0 0 0 0 11 (-4828217418996) false = box27034_8_gram72_left := by decide +kernel

private def box27034_8_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram72_run0 0 0 0 11 (-4828217418996) true).map Grid.toRows)
private def box27034_8_gram72_right : Option (Grid 12) := box27034_8_gram72_rightRows.map Grid.ofRows
private theorem box27034_8_gram72_right_eq : splitChild? row27034Orientation.signs box27034_8_gram72_run0 0 0 0 11 (-4828217418996) true = box27034_8_gram72_right := by decide +kernel

private def box27034_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram72_left.bind (run row27034Orientation.signs 23 0x60949064906292b0b26092b690b460b29062923132b0b2602160b3406140321090b6b96460b221b0b460b410b310))).map Grid.toRows)
private def box27034_8_gram73_run0 : Option (Grid 12) := box27034_8_gram73_run0Rows.map Grid.ofRows
private theorem box27034_8_gram73_run0_eq : (box27034_8_gram72_left.bind (run row27034Orientation.signs 23 0x60949064906292b0b26092b690b460b29062923132b0b2602160b3406140321090b6b96460b221b0b460b410b310)) = box27034_8_gram73_run0 := by decide +kernel

private theorem box27034_8_gram73_run : box27034_8_gram72_left.bind (run row27034Orientation.signs 23 0x60949064906292b0b26092b690b460b29062923132b0b2602160b3406140321090b6b96460b221b0b460b410b310) = box27034_8_gram73_run0 :=
  box27034_8_gram73_run0_eq

def box27034_8_gram73 : Tree 12 := .close 23 0x60949064906292b0b26092b690b460b29062923132b0b2602160b3406140321090b6b96460b221b0b460b410b310
private theorem box27034_8_gram73_checked : box27034_8_gram73.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram72_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram73_run (by decide +kernel)

private def box27034_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram72_right.bind (run row27034Orientation.signs 3 0x9062b260b410))).map Grid.toRows)
private def box27034_8_gram74_run0 : Option (Grid 12) := box27034_8_gram74_run0Rows.map Grid.ofRows
private theorem box27034_8_gram74_run0_eq : (box27034_8_gram72_right.bind (run row27034Orientation.signs 3 0x9062b260b410)) = box27034_8_gram74_run0 := by decide +kernel

private theorem box27034_8_gram74_run : box27034_8_gram72_right.bind (run row27034Orientation.signs 3 0x9062b260b410) = box27034_8_gram74_run0 :=
  box27034_8_gram74_run0_eq

private def box27034_8_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram74_run0 0 0 4 6 (-137782141837352) false).map Grid.toRows)
private def box27034_8_gram74_left : Option (Grid 12) := box27034_8_gram74_leftRows.map Grid.ofRows
private theorem box27034_8_gram74_left_eq : splitChild? row27034Orientation.signs box27034_8_gram74_run0 0 0 4 6 (-137782141837352) false = box27034_8_gram74_left := by decide +kernel

private def box27034_8_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27034Orientation.signs box27034_8_gram74_run0 0 0 4 6 (-137782141837352) true).map Grid.toRows)
private def box27034_8_gram74_right : Option (Grid 12) := box27034_8_gram74_rightRows.map Grid.ofRows
private theorem box27034_8_gram74_right_eq : splitChild? row27034Orientation.signs box27034_8_gram74_run0 0 0 4 6 (-137782141837352) true = box27034_8_gram74_right := by decide +kernel

private def box27034_8_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram74_left.bind (run row27034Orientation.signs 8 0x9064906292b092b690b4b9649063b460))).map Grid.toRows)
private def box27034_8_gram75_run0 : Option (Grid 12) := box27034_8_gram75_run0Rows.map Grid.ofRows
private theorem box27034_8_gram75_run0_eq : (box27034_8_gram74_left.bind (run row27034Orientation.signs 8 0x9064906292b092b690b4b9649063b460)) = box27034_8_gram75_run0 := by decide +kernel

private theorem box27034_8_gram75_run : box27034_8_gram74_left.bind (run row27034Orientation.signs 8 0x9064906292b092b690b4b9649063b460) = box27034_8_gram75_run0 :=
  box27034_8_gram75_run0_eq

def box27034_8_gram75 : Tree 12 := .close 8 0x9064906292b092b690b4b9649063b460
private theorem box27034_8_gram75_checked : box27034_8_gram75.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram74_left = true :=
  Tree.checkToFrom_close_eq box27034_8_gram75_run (by decide +kernel)

private def box27034_8_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27034_8_gram74_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340))).map Grid.toRows)
private def box27034_8_gram76_run0 : Option (Grid 12) := box27034_8_gram76_run0Rows.map Grid.ofRows
private theorem box27034_8_gram76_run0_eq : (box27034_8_gram74_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340)) = box27034_8_gram76_run0 := by decide +kernel

private theorem box27034_8_gram76_run : box27034_8_gram74_right.bind (run row27034Orientation.signs 8 0x9064906292b690b4b9649063b4606340) = box27034_8_gram76_run0 :=
  box27034_8_gram76_run0_eq

def box27034_8_gram76 : Tree 12 := .close 8 0x9064906292b690b4b9649063b4606340
private theorem box27034_8_gram76_checked : box27034_8_gram76.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram74_right = true :=
  Tree.checkToFrom_close_eq box27034_8_gram76_run (by decide +kernel)

def box27034_8_gram74 : Tree 12 := .split 3 0x9062b260b410 4 6 (-137782141837352) box27034_8_gram75 box27034_8_gram76
private theorem box27034_8_gram74_checked : box27034_8_gram74.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram72_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram74_run box27034_8_gram74_left_eq box27034_8_gram74_right_eq box27034_8_gram75_checked box27034_8_gram76_checked

def box27034_8_gram72 : Tree 12 := .split 10 0x9143936463406310614060b261b0b26060b2b260 0 11 (-4828217418996) box27034_8_gram73 box27034_8_gram74
private theorem box27034_8_gram72_checked : box27034_8_gram72.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram64_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram72_run box27034_8_gram72_left_eq box27034_8_gram72_right_eq box27034_8_gram73_checked box27034_8_gram74_checked

def box27034_8_gram64 : Tree 12 := .split 0 0x0 0 6 (121851958038530) box27034_8_gram65 box27034_8_gram72
private theorem box27034_8_gram64_checked : box27034_8_gram64.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram52_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram64_run box27034_8_gram64_left_eq box27034_8_gram64_right_eq box27034_8_gram65_checked box27034_8_gram72_checked

def box27034_8_gram52 : Tree 12 := .split 2 0x60b2b410 4 6 (-160892363325204) box27034_8_gram53 box27034_8_gram64
private theorem box27034_8_gram52_checked : box27034_8_gram52.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram44_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram52_run box27034_8_gram52_left_eq box27034_8_gram52_right_eq box27034_8_gram53_checked box27034_8_gram64_checked

def box27034_8_gram44 : Tree 12 := .split 0 0x0 0 11 (-28377220054541) box27034_8_gram45 box27034_8_gram52
private theorem box27034_8_gram44_checked : box27034_8_gram44.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram4_right = true :=
  Tree.checkToFrom_split_eq box27034_8_gram44_run box27034_8_gram44_left_eq box27034_8_gram44_right_eq box27034_8_gram45_checked box27034_8_gram52_checked

def box27034_8_gram4 : Tree 12 := .split 1 0xb496 0 6 (89069596722656) box27034_8_gram5 box27034_8_gram44
theorem box27034_8_gram4_checked : box27034_8_gram4.checkToFrom row27034Orientation.signs (fun _ => false) box27034_8_gram3_left = true :=
  Tree.checkToFrom_split_eq box27034_8_gram4_run box27034_8_gram4_left_eq box27034_8_gram4_right_eq box27034_8_gram5_checked box27034_8_gram44_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
