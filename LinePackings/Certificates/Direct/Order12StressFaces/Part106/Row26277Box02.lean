module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26277 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26277_2_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26277Pattern row26277Cuts (204526754952379, 204896190859312)))).map Grid.toRows)
private def box26277_2_start : Option (Grid 12) := box26277_2_startRows.map Grid.ofRows
private theorem box26277_2_start_eq : (some (angleStart row26277Pattern row26277Cuts (204526754952379, 204896190859312))) = box26277_2_start := by decide +kernel

private def box26277_2_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_start.bind (run row26277Orientation.signs 6 0x547371539051853150212150))).map Grid.toRows)
private def box26277_2_gram0_run0 : Option (Grid 12) := box26277_2_gram0_run0Rows.map Grid.ofRows
private theorem box26277_2_gram0_run0_eq : (box26277_2_start.bind (run row26277Orientation.signs 6 0x547371539051853150212150)) = box26277_2_gram0_run0 := by decide +kernel

private theorem box26277_2_gram0_run : box26277_2_start.bind (run row26277Orientation.signs 6 0x547371539051853150212150) = box26277_2_gram0_run0 :=
  box26277_2_gram0_run0_eq

private def box26277_2_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram0_run0 0 0 0 11 (63023145243971) false).map Grid.toRows)
private def box26277_2_gram0_left : Option (Grid 12) := box26277_2_gram0_leftRows.map Grid.ofRows
private theorem box26277_2_gram0_left_eq : splitChild? row26277Orientation.signs box26277_2_gram0_run0 0 0 0 11 (63023145243971) false = box26277_2_gram0_left := by decide +kernel

private def box26277_2_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram0_run0 0 0 0 11 (63023145243971) true).map Grid.toRows)
private def box26277_2_gram0_right : Option (Grid 12) := box26277_2_gram0_rightRows.map Grid.ofRows
private theorem box26277_2_gram0_right_eq : splitChild? row26277Orientation.signs box26277_2_gram0_run0 0 0 0 11 (63023145243971) true = box26277_2_gram0_right := by decide +kernel

private def box26277_2_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram0_left.bind (run row26277Orientation.signs 9 0xb175b540b340b043b375b540b043714070b4))).map Grid.toRows)
private def box26277_2_gram1_run0 : Option (Grid 12) := box26277_2_gram1_run0Rows.map Grid.ofRows
private theorem box26277_2_gram1_run0_eq : (box26277_2_gram0_left.bind (run row26277Orientation.signs 9 0xb175b540b340b043b375b540b043714070b4)) = box26277_2_gram1_run0 := by decide +kernel

private theorem box26277_2_gram1_run : box26277_2_gram0_left.bind (run row26277Orientation.signs 9 0xb175b540b340b043b375b540b043714070b4) = box26277_2_gram1_run0 :=
  box26277_2_gram1_run0_eq

private def box26277_2_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram1_run0 0 0 0 11 (5982563931280) false).map Grid.toRows)
private def box26277_2_gram1_left : Option (Grid 12) := box26277_2_gram1_leftRows.map Grid.ofRows
private theorem box26277_2_gram1_left_eq : splitChild? row26277Orientation.signs box26277_2_gram1_run0 0 0 0 11 (5982563931280) false = box26277_2_gram1_left := by decide +kernel

private def box26277_2_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram1_run0 0 0 0 11 (5982563931280) true).map Grid.toRows)
private def box26277_2_gram1_right : Option (Grid 12) := box26277_2_gram1_rightRows.map Grid.ofRows
private theorem box26277_2_gram1_right_eq : splitChild? row26277Orientation.signs box26277_2_gram1_run0 0 0 0 11 (5982563931280) true = box26277_2_gram1_right := by decide +kernel

private def box26277_2_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram1_left.bind (run row26277Orientation.signs 8 0xb054504354b1b04154b0b470b140b120))).map Grid.toRows)
private def box26277_2_gram2_run0 : Option (Grid 12) := box26277_2_gram2_run0Rows.map Grid.ofRows
private theorem box26277_2_gram2_run0_eq : (box26277_2_gram1_left.bind (run row26277Orientation.signs 8 0xb054504354b1b04154b0b470b140b120)) = box26277_2_gram2_run0 := by decide +kernel

private theorem box26277_2_gram2_run : box26277_2_gram1_left.bind (run row26277Orientation.signs 8 0xb054504354b1b04154b0b470b140b120) = box26277_2_gram2_run0 :=
  box26277_2_gram2_run0_eq

def box26277_2_gram2 : Tree 12 := .close 8 0xb054504354b1b04154b0b470b140b120
private theorem box26277_2_gram2_checked : box26277_2_gram2.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram1_left = true :=
  Tree.checkToFrom_close_eq box26277_2_gram2_run (by decide +kernel)

private def box26277_2_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram1_right.bind (run row26277Orientation.signs 32 0x50b1b541504154b0b540b140b410541050b7b17571b470b4b541b041502154702150b41050b7b17571b470b4b541b041b140b410b175b541b041b17571b4b541b140b130))).map Grid.toRows)
private def box26277_2_gram3_run0 : Option (Grid 12) := box26277_2_gram3_run0Rows.map Grid.ofRows
private theorem box26277_2_gram3_run0_eq : (box26277_2_gram1_right.bind (run row26277Orientation.signs 32 0x50b1b541504154b0b540b140b410541050b7b17571b470b4b541b041502154702150b41050b7b17571b470b4b541b041b140b410b175b541b041b17571b4b541b140b130)) = box26277_2_gram3_run0 := by decide +kernel

private def box26277_2_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram3_run0.bind (run row26277Orientation.signs 2 0x50b1b541))).map Grid.toRows)
private def box26277_2_gram3_run32 : Option (Grid 12) := box26277_2_gram3_run32Rows.map Grid.ofRows
private theorem box26277_2_gram3_run32_eq : (box26277_2_gram3_run0.bind (run row26277Orientation.signs 2 0x50b1b541)) = box26277_2_gram3_run32 := by decide +kernel

private theorem box26277_2_gram3_run : box26277_2_gram1_right.bind (run row26277Orientation.signs 34 0x50b1b541504154b0b540b140b410541050b7b17571b470b4b541b041502154702150b41050b7b17571b470b4b541b041b140b410b175b541b041b17571b4b541b140b130) = box26277_2_gram3_run32 :=
  run_from_eq row26277Orientation.signs 32 2 0x50b1b541504154b0b540b140b410541050b7b17571b470b4b541b041502154702150b41050b7b17571b470b4b541b041b140b410b175b541b041b17571b4b541b140b130 box26277_2_gram3_run0_eq (box26277_2_gram3_run32_eq)

def box26277_2_gram3 : Tree 12 := .close 34 0x50b1b541504154b0b540b140b410541050b7b17571b470b4b541b041502154702150b41050b7b17571b470b4b541b041b140b410b175b541b041b17571b4b541b140b130
private theorem box26277_2_gram3_checked : box26277_2_gram3.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram1_right = true :=
  Tree.checkToFrom_close_eq box26277_2_gram3_run (by decide +kernel)

def box26277_2_gram1 : Tree 12 := .split 9 0xb175b540b340b043b375b540b043714070b4 0 11 (5982563931280) box26277_2_gram2 box26277_2_gram3
private theorem box26277_2_gram1_checked : box26277_2_gram1.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram0_left = true :=
  Tree.checkToFrom_split_eq box26277_2_gram1_run box26277_2_gram1_left_eq box26277_2_gram1_right_eq box26277_2_gram2_checked box26277_2_gram3_checked

private theorem box26277_2_gram4_run : box26277_2_gram0_right.bind (run row26277Orientation.signs 0 0x0) = box26277_2_gram0_right :=
  run_from_zero row26277Orientation.signs 0 box26277_2_gram0_right

private def box26277_2_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram0_right 0 0 0 11 (133959668051641) false).map Grid.toRows)
private def box26277_2_gram4_left : Option (Grid 12) := box26277_2_gram4_leftRows.map Grid.ofRows
private theorem box26277_2_gram4_left_eq : splitChild? row26277Orientation.signs box26277_2_gram0_right 0 0 0 11 (133959668051641) false = box26277_2_gram4_left := by decide +kernel

private def box26277_2_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram0_right 0 0 0 11 (133959668051641) true).map Grid.toRows)
private def box26277_2_gram4_right : Option (Grid 12) := box26277_2_gram4_rightRows.map Grid.ofRows
private theorem box26277_2_gram4_right_eq : splitChild? row26277Orientation.signs box26277_2_gram0_right 0 0 0 11 (133959668051641) true = box26277_2_gram4_right := by decide +kernel

private def box26277_2_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram4_left.bind (run row26277Orientation.signs 3 0xb140b130b340))).map Grid.toRows)
private def box26277_2_gram5_run0 : Option (Grid 12) := box26277_2_gram5_run0Rows.map Grid.ofRows
private theorem box26277_2_gram5_run0_eq : (box26277_2_gram4_left.bind (run row26277Orientation.signs 3 0xb140b130b340)) = box26277_2_gram5_run0 := by decide +kernel

private theorem box26277_2_gram5_run : box26277_2_gram4_left.bind (run row26277Orientation.signs 3 0xb140b130b340) = box26277_2_gram5_run0 :=
  box26277_2_gram5_run0_eq

private def box26277_2_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram5_run0 0 0 0 7 (77448641356741) false).map Grid.toRows)
private def box26277_2_gram5_left : Option (Grid 12) := box26277_2_gram5_leftRows.map Grid.ofRows
private theorem box26277_2_gram5_left_eq : splitChild? row26277Orientation.signs box26277_2_gram5_run0 0 0 0 7 (77448641356741) false = box26277_2_gram5_left := by decide +kernel

private def box26277_2_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram5_run0 0 0 0 7 (77448641356741) true).map Grid.toRows)
private def box26277_2_gram5_right : Option (Grid 12) := box26277_2_gram5_rightRows.map Grid.ofRows
private theorem box26277_2_gram5_right_eq : splitChild? row26277Orientation.signs box26277_2_gram5_run0 0 0 0 7 (77448641356741) true = box26277_2_gram5_right := by decide +kernel

private def box26277_2_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram5_left.bind (run row26277Orientation.signs 2 0x71407130))).map Grid.toRows)
private def box26277_2_gram6_run0 : Option (Grid 12) := box26277_2_gram6_run0Rows.map Grid.ofRows
private theorem box26277_2_gram6_run0_eq : (box26277_2_gram5_left.bind (run row26277Orientation.signs 2 0x71407130)) = box26277_2_gram6_run0 := by decide +kernel

private theorem box26277_2_gram6_run : box26277_2_gram5_left.bind (run row26277Orientation.signs 2 0x71407130) = box26277_2_gram6_run0 :=
  box26277_2_gram6_run0_eq

private def box26277_2_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram6_run0 0 0 0 11 (98491406647806) false).map Grid.toRows)
private def box26277_2_gram6_left : Option (Grid 12) := box26277_2_gram6_leftRows.map Grid.ofRows
private theorem box26277_2_gram6_left_eq : splitChild? row26277Orientation.signs box26277_2_gram6_run0 0 0 0 11 (98491406647806) false = box26277_2_gram6_left := by decide +kernel

private def box26277_2_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram6_run0 0 0 0 11 (98491406647806) true).map Grid.toRows)
private def box26277_2_gram6_right : Option (Grid 12) := box26277_2_gram6_rightRows.map Grid.ofRows
private theorem box26277_2_gram6_right_eq : splitChild? row26277Orientation.signs box26277_2_gram6_run0 0 0 0 11 (98491406647806) true = box26277_2_gram6_right := by decide +kernel

private def box26277_2_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram6_left.bind (run row26277Orientation.signs 32 0x5031531053b885b750b7b3877385857387535081b34153415470b540b140b41073b870b885b750b7b1758143804354b15081843187b084b0b540b140714070b881758143804354b15081b341b0418431803184b085b7b17581758573814380435341b04187b084b0b540b14085b7b175804354b1b041502187b084b02150b540b175804354b184b05470b540541050b7b17580b3b541b540b340b140))).map Grid.toRows)
private def box26277_2_gram7_run0 : Option (Grid 12) := box26277_2_gram7_run0Rows.map Grid.ofRows
private theorem box26277_2_gram7_run0_eq : (box26277_2_gram6_left.bind (run row26277Orientation.signs 32 0x5031531053b885b750b7b3877385857387535081b34153415470b540b140b41073b870b885b750b7b1758143804354b15081843187b084b0b540b140714070b881758143804354b15081b341b0418431803184b085b7b17581758573814380435341b04187b084b0b540b14085b7b175804354b1b041502187b084b02150b540b175804354b184b05470b540541050b7b17580b3b541b540b340b140)) = box26277_2_gram7_run0 := by decide +kernel

private def box26277_2_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram7_run0.bind (run row26277Orientation.signs 32 0x5031531053b885b750b7b3877385857387535081b34153415470b540b140b41073b870b885b750b7b1758143804354b15081843187b084b0b540b140714070b881758143804354b15081b341b0418431803184b085b7b17581758573))).map Grid.toRows)
private def box26277_2_gram7_run32 : Option (Grid 12) := box26277_2_gram7_run32Rows.map Grid.ofRows
private theorem box26277_2_gram7_run32_eq : (box26277_2_gram7_run0.bind (run row26277Orientation.signs 32 0x5031531053b885b750b7b3877385857387535081b34153415470b540b140b41073b870b885b750b7b1758143804354b15081843187b084b0b540b140714070b881758143804354b15081b341b0418431803184b085b7b17581758573)) = box26277_2_gram7_run32 := by decide +kernel

private def box26277_2_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram7_run32.bind (run row26277Orientation.signs 14 0x5031531053b885b750b7b3877385857387535081b34153415470b540))).map Grid.toRows)
private def box26277_2_gram7_run64 : Option (Grid 12) := box26277_2_gram7_run64Rows.map Grid.ofRows
private theorem box26277_2_gram7_run64_eq : (box26277_2_gram7_run32.bind (run row26277Orientation.signs 14 0x5031531053b885b750b7b3877385857387535081b34153415470b540)) = box26277_2_gram7_run64 := by decide +kernel

private theorem box26277_2_gram7_run : box26277_2_gram6_left.bind (run row26277Orientation.signs 78 0x5031531053b885b750b7b3877385857387535081b34153415470b540b140b41073b870b885b750b7b1758143804354b15081843187b084b0b540b140714070b881758143804354b15081b341b0418431803184b085b7b17581758573814380435341b04187b084b0b540b14085b7b175804354b1b041502187b084b02150b540b175804354b184b05470b540541050b7b17580b3b541b540b340b140) = box26277_2_gram7_run64 :=
  run_from_eq row26277Orientation.signs 32 46 0x5031531053b885b750b7b3877385857387535081b34153415470b540b140b41073b870b885b750b7b1758143804354b15081843187b084b0b540b140714070b881758143804354b15081b341b0418431803184b085b7b17581758573814380435341b04187b084b0b540b14085b7b175804354b1b041502187b084b02150b540b175804354b184b05470b540541050b7b17580b3b541b540b340b140 box26277_2_gram7_run0_eq (run_from_eq row26277Orientation.signs 32 14 0x5031531053b885b750b7b3877385857387535081b34153415470b540b140b41073b870b885b750b7b1758143804354b15081843187b084b0b540b140714070b881758143804354b15081b341b0418431803184b085b7b17581758573 box26277_2_gram7_run32_eq (box26277_2_gram7_run64_eq))

def box26277_2_gram7 : Tree 12 := .close 78 0x5031531053b885b750b7b3877385857387535081b34153415470b540b140b41073b870b885b750b7b1758143804354b15081843187b084b0b540b140714070b881758143804354b15081b341b0418431803184b085b7b17581758573814380435341b04187b084b0b540b14085b7b175804354b1b041502187b084b02150b540b175804354b184b05470b540541050b7b17580b3b541b540b340b140
private theorem box26277_2_gram7_checked : box26277_2_gram7.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram6_left = true :=
  Tree.checkToFrom_close_eq box26277_2_gram7_run (by decide +kernel)

private def box26277_2_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram6_right.bind (run row26277Orientation.signs 32 0x85b780b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b787b070b880b7804387b084b080b7804387b084b080b780b387b0b340b140))).map Grid.toRows)
private def box26277_2_gram8_run0 : Option (Grid 12) := box26277_2_gram8_run0Rows.map Grid.ofRows
private theorem box26277_2_gram8_run0_eq : (box26277_2_gram6_right.bind (run row26277Orientation.signs 32 0x85b780b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b787b070b880b7804387b084b080b7804387b084b080b780b387b0b340b140)) = box26277_2_gram8_run0 := by decide +kernel

private def box26277_2_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram8_run0.bind (run row26277Orientation.signs 5 0x85b780b7804387b084b0))).map Grid.toRows)
private def box26277_2_gram8_run32 : Option (Grid 12) := box26277_2_gram8_run32Rows.map Grid.ofRows
private theorem box26277_2_gram8_run32_eq : (box26277_2_gram8_run0.bind (run row26277Orientation.signs 5 0x85b780b7804387b084b0)) = box26277_2_gram8_run32 := by decide +kernel

private theorem box26277_2_gram8_run : box26277_2_gram6_right.bind (run row26277Orientation.signs 37 0x85b780b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b787b070b880b7804387b084b080b7804387b084b080b780b387b0b340b140) = box26277_2_gram8_run32 :=
  run_from_eq row26277Orientation.signs 32 5 0x85b780b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b787b070b880b7804387b084b080b7804387b084b080b780b387b0b340b140 box26277_2_gram8_run0_eq (box26277_2_gram8_run32_eq)

private def box26277_2_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram8_run32 0 0 0 7 (52412062063124) false).map Grid.toRows)
private def box26277_2_gram8_left : Option (Grid 12) := box26277_2_gram8_leftRows.map Grid.ofRows
private theorem box26277_2_gram8_left_eq : splitChild? row26277Orientation.signs box26277_2_gram8_run32 0 0 0 7 (52412062063124) false = box26277_2_gram8_left := by decide +kernel

private def box26277_2_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram8_run32 0 0 0 7 (52412062063124) true).map Grid.toRows)
private def box26277_2_gram8_right : Option (Grid 12) := box26277_2_gram8_rightRows.map Grid.ofRows
private theorem box26277_2_gram8_right_eq : splitChild? row26277Orientation.signs box26277_2_gram8_run32 0 0 0 7 (52412062063124) true = box26277_2_gram8_right := by decide +kernel

private def box26277_2_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram8_left.bind (run row26277Orientation.signs 10 0xb8708740843070b880b7804387b084b0b4708430))).map Grid.toRows)
private def box26277_2_gram9_run0 : Option (Grid 12) := box26277_2_gram9_run0Rows.map Grid.ofRows
private theorem box26277_2_gram9_run0_eq : (box26277_2_gram8_left.bind (run row26277Orientation.signs 10 0xb8708740843070b880b7804387b084b0b4708430)) = box26277_2_gram9_run0 := by decide +kernel

private theorem box26277_2_gram9_run : box26277_2_gram8_left.bind (run row26277Orientation.signs 10 0xb8708740843070b880b7804387b084b0b4708430) = box26277_2_gram9_run0 :=
  box26277_2_gram9_run0_eq

def box26277_2_gram9 : Tree 12 := .close 10 0xb8708740843070b880b7804387b084b0b4708430
private theorem box26277_2_gram9_checked : box26277_2_gram9.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram8_left = true :=
  Tree.checkToFrom_close_eq box26277_2_gram9_run (by decide +kernel)

private def box26277_2_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram8_right.bind (run row26277Orientation.signs 23 0x831080b7817580738751b041b130b31085b7b387b17581758143b5718571b54187b084b0b4705470734071408430))).map Grid.toRows)
private def box26277_2_gram10_run0 : Option (Grid 12) := box26277_2_gram10_run0Rows.map Grid.ofRows
private theorem box26277_2_gram10_run0_eq : (box26277_2_gram8_right.bind (run row26277Orientation.signs 23 0x831080b7817580738751b041b130b31085b7b387b17581758143b5718571b54187b084b0b4705470734071408430)) = box26277_2_gram10_run0 := by decide +kernel

private theorem box26277_2_gram10_run : box26277_2_gram8_right.bind (run row26277Orientation.signs 23 0x831080b7817580738751b041b130b31085b7b387b17581758143b5718571b54187b084b0b4705470734071408430) = box26277_2_gram10_run0 :=
  box26277_2_gram10_run0_eq

def box26277_2_gram10 : Tree 12 := .close 23 0x831080b7817580738751b041b130b31085b7b387b17581758143b5718571b54187b084b0b4705470734071408430
private theorem box26277_2_gram10_checked : box26277_2_gram10.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram8_right = true :=
  Tree.checkToFrom_close_eq box26277_2_gram10_run (by decide +kernel)

def box26277_2_gram8 : Tree 12 := .split 37 0x85b780b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b787b070b880b7804387b084b080b7804387b084b080b780b387b0b340b140 0 7 (52412062063124) box26277_2_gram9 box26277_2_gram10
private theorem box26277_2_gram8_checked : box26277_2_gram8.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram6_right = true :=
  Tree.checkToFrom_split_eq box26277_2_gram8_run box26277_2_gram8_left_eq box26277_2_gram8_right_eq box26277_2_gram9_checked box26277_2_gram10_checked

def box26277_2_gram6 : Tree 12 := .split 2 0x71407130 0 11 (98491406647806) box26277_2_gram7 box26277_2_gram8
private theorem box26277_2_gram6_checked : box26277_2_gram6.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram5_left = true :=
  Tree.checkToFrom_split_eq box26277_2_gram6_run box26277_2_gram6_left_eq box26277_2_gram6_right_eq box26277_2_gram7_checked box26277_2_gram8_checked

private def box26277_2_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram5_right.bind (run row26277Orientation.signs 11 0xb672b2707140a5b9b27360727032b541547032707640))).map Grid.toRows)
private def box26277_2_gram11_run0 : Option (Grid 12) := box26277_2_gram11_run0Rows.map Grid.ofRows
private theorem box26277_2_gram11_run0_eq : (box26277_2_gram5_right.bind (run row26277Orientation.signs 11 0xb672b2707140a5b9b27360727032b541547032707640)) = box26277_2_gram11_run0 := by decide +kernel

private theorem box26277_2_gram11_run : box26277_2_gram5_right.bind (run row26277Orientation.signs 11 0xb672b2707140a5b9b27360727032b541547032707640) = box26277_2_gram11_run0 :=
  box26277_2_gram11_run0_eq

private def box26277_2_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram11_run0 0 0 0 11 (98491406647806) false).map Grid.toRows)
private def box26277_2_gram11_left : Option (Grid 12) := box26277_2_gram11_leftRows.map Grid.ofRows
private theorem box26277_2_gram11_left_eq : splitChild? row26277Orientation.signs box26277_2_gram11_run0 0 0 0 11 (98491406647806) false = box26277_2_gram11_left := by decide +kernel

private def box26277_2_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram11_run0 0 0 0 11 (98491406647806) true).map Grid.toRows)
private def box26277_2_gram11_right : Option (Grid 12) := box26277_2_gram11_rightRows.map Grid.ofRows
private theorem box26277_2_gram11_right_eq : splitChild? row26277Orientation.signs box26277_2_gram11_run0 0 0 0 11 (98491406647806) true = box26277_2_gram11_right := by decide +kernel

private def box26277_2_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram11_left.bind (run row26277Orientation.signs 7 0xb17571b4b140b410b17571b4b140))).map Grid.toRows)
private def box26277_2_gram12_run0 : Option (Grid 12) := box26277_2_gram12_run0Rows.map Grid.ofRows
private theorem box26277_2_gram12_run0_eq : (box26277_2_gram11_left.bind (run row26277Orientation.signs 7 0xb17571b4b140b410b17571b4b140)) = box26277_2_gram12_run0 := by decide +kernel

private theorem box26277_2_gram12_run : box26277_2_gram11_left.bind (run row26277Orientation.signs 7 0xb17571b4b140b410b17571b4b140) = box26277_2_gram12_run0 :=
  box26277_2_gram12_run0_eq

def box26277_2_gram12 : Tree 12 := .close 7 0xb17571b4b140b410b17571b4b140
private theorem box26277_2_gram12_checked : box26277_2_gram12.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram11_left = true :=
  Tree.checkToFrom_close_eq box26277_2_gram12_run (by decide +kernel)

private def box26277_2_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram11_right.bind (run row26277Orientation.signs 11 0x86b1804384b086108073804384b080b3b640b340b140))).map Grid.toRows)
private def box26277_2_gram13_run0 : Option (Grid 12) := box26277_2_gram13_run0Rows.map Grid.ofRows
private theorem box26277_2_gram13_run0_eq : (box26277_2_gram11_right.bind (run row26277Orientation.signs 11 0x86b1804384b086108073804384b080b3b640b340b140)) = box26277_2_gram13_run0 := by decide +kernel

private theorem box26277_2_gram13_run : box26277_2_gram11_right.bind (run row26277Orientation.signs 11 0x86b1804384b086108073804384b080b3b640b340b140) = box26277_2_gram13_run0 :=
  box26277_2_gram13_run0_eq

private def box26277_2_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram13_run0 0 0 0 7 (106955835223421) false).map Grid.toRows)
private def box26277_2_gram13_left : Option (Grid 12) := box26277_2_gram13_leftRows.map Grid.ofRows
private theorem box26277_2_gram13_left_eq : splitChild? row26277Orientation.signs box26277_2_gram13_run0 0 0 0 7 (106955835223421) false = box26277_2_gram13_left := by decide +kernel

private def box26277_2_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram13_run0 0 0 0 7 (106955835223421) true).map Grid.toRows)
private def box26277_2_gram13_right : Option (Grid 12) := box26277_2_gram13_rightRows.map Grid.ofRows
private theorem box26277_2_gram13_right_eq : splitChild? row26277Orientation.signs box26277_2_gram13_run0 0 0 0 7 (106955835223421) true = box26277_2_gram13_right := by decide +kernel

private def box26277_2_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram13_left.bind (run row26277Orientation.signs 32 0xa285a2658265657476836583857382735273875386b153415431b6407640654063405410631073b853b885b750b7b38760b485738173607287b176b1b681b541b341b041504187b05470b140b41050b7b1753270764073407140))).map Grid.toRows)
private def box26277_2_gram14_run0 : Option (Grid 12) := box26277_2_gram14_run0Rows.map Grid.ofRows
private theorem box26277_2_gram14_run0_eq : (box26277_2_gram13_left.bind (run row26277Orientation.signs 32 0xa285a2658265657476836583857382735273875386b153415431b6407640654063405410631073b853b885b750b7b38760b485738173607287b176b1b681b541b341b041504187b05470b140b41050b7b1753270764073407140)) = box26277_2_gram14_run0 := by decide +kernel

private def box26277_2_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram14_run0.bind (run row26277Orientation.signs 13 0xa285a2658265657476836583857382735273875386b153415431))).map Grid.toRows)
private def box26277_2_gram14_run32 : Option (Grid 12) := box26277_2_gram14_run32Rows.map Grid.ofRows
private theorem box26277_2_gram14_run32_eq : (box26277_2_gram14_run0.bind (run row26277Orientation.signs 13 0xa285a2658265657476836583857382735273875386b153415431)) = box26277_2_gram14_run32 := by decide +kernel

private theorem box26277_2_gram14_run : box26277_2_gram13_left.bind (run row26277Orientation.signs 45 0xa285a2658265657476836583857382735273875386b153415431b6407640654063405410631073b853b885b750b7b38760b485738173607287b176b1b681b541b341b041504187b05470b140b41050b7b1753270764073407140) = box26277_2_gram14_run32 :=
  run_from_eq row26277Orientation.signs 32 13 0xa285a2658265657476836583857382735273875386b153415431b6407640654063405410631073b853b885b750b7b38760b485738173607287b176b1b681b541b341b041504187b05470b140b41050b7b1753270764073407140 box26277_2_gram14_run0_eq (box26277_2_gram14_run32_eq)

def box26277_2_gram14 : Tree 12 := .close 45 0xa285a2658265657476836583857382735273875386b153415431b6407640654063405410631073b853b885b750b7b38760b485738173607287b176b1b681b541b341b041504187b05470b140b41050b7b1753270764073407140
private theorem box26277_2_gram14_checked : box26277_2_gram14.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram13_left = true :=
  Tree.checkToFrom_close_eq box26277_2_gram14_run (by decide +kernel)

private def box26277_2_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram13_right.bind (run row26277Orientation.signs 32 0x30b880b6b086b37560b47364b0648064864380436072b681b541534186b084b05470b6407640634061408430631050b7b1758073715360727032534154703270764071407320))).map Grid.toRows)
private def box26277_2_gram15_run0 : Option (Grid 12) := box26277_2_gram15_run0Rows.map Grid.ofRows
private theorem box26277_2_gram15_run0_eq : (box26277_2_gram13_right.bind (run row26277Orientation.signs 32 0x30b880b6b086b37560b47364b0648064864380436072b681b541534186b084b05470b6407640634061408430631050b7b1758073715360727032534154703270764071407320)) = box26277_2_gram15_run0 := by decide +kernel

private def box26277_2_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram15_run0.bind (run row26277Orientation.signs 3 0x30b880b6b086))).map Grid.toRows)
private def box26277_2_gram15_run32 : Option (Grid 12) := box26277_2_gram15_run32Rows.map Grid.ofRows
private theorem box26277_2_gram15_run32_eq : (box26277_2_gram15_run0.bind (run row26277Orientation.signs 3 0x30b880b6b086)) = box26277_2_gram15_run32 := by decide +kernel

private theorem box26277_2_gram15_run : box26277_2_gram13_right.bind (run row26277Orientation.signs 35 0x30b880b6b086b37560b47364b0648064864380436072b681b541534186b084b05470b6407640634061408430631050b7b1758073715360727032534154703270764071407320) = box26277_2_gram15_run32 :=
  run_from_eq row26277Orientation.signs 32 3 0x30b880b6b086b37560b47364b0648064864380436072b681b541534186b084b05470b6407640634061408430631050b7b1758073715360727032534154703270764071407320 box26277_2_gram15_run0_eq (box26277_2_gram15_run32_eq)

def box26277_2_gram15 : Tree 12 := .close 35 0x30b880b6b086b37560b47364b0648064864380436072b681b541534186b084b05470b6407640634061408430631050b7b1758073715360727032534154703270764071407320
private theorem box26277_2_gram15_checked : box26277_2_gram15.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram13_right = true :=
  Tree.checkToFrom_close_eq box26277_2_gram15_run (by decide +kernel)

def box26277_2_gram13 : Tree 12 := .split 11 0x86b1804384b086108073804384b080b3b640b340b140 0 7 (106955835223421) box26277_2_gram14 box26277_2_gram15
private theorem box26277_2_gram13_checked : box26277_2_gram13.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram11_right = true :=
  Tree.checkToFrom_split_eq box26277_2_gram13_run box26277_2_gram13_left_eq box26277_2_gram13_right_eq box26277_2_gram14_checked box26277_2_gram15_checked

def box26277_2_gram11 : Tree 12 := .split 11 0xb672b2707140a5b9b27360727032b541547032707640 0 11 (98491406647806) box26277_2_gram12 box26277_2_gram13
private theorem box26277_2_gram11_checked : box26277_2_gram11.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram5_right = true :=
  Tree.checkToFrom_split_eq box26277_2_gram11_run box26277_2_gram11_left_eq box26277_2_gram11_right_eq box26277_2_gram12_checked box26277_2_gram13_checked

def box26277_2_gram5 : Tree 12 := .split 3 0xb140b130b340 0 7 (77448641356741) box26277_2_gram6 box26277_2_gram11
private theorem box26277_2_gram5_checked : box26277_2_gram5.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram4_left = true :=
  Tree.checkToFrom_split_eq box26277_2_gram5_run box26277_2_gram5_left_eq box26277_2_gram5_right_eq box26277_2_gram6_checked box26277_2_gram11_checked

private theorem box26277_2_gram16_run : box26277_2_gram4_right.bind (run row26277Orientation.signs 0 0x0) = box26277_2_gram4_right :=
  run_from_zero row26277Orientation.signs 0 box26277_2_gram4_right

private def box26277_2_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram4_right 0 0 0 7 (77448641356741) false).map Grid.toRows)
private def box26277_2_gram16_left : Option (Grid 12) := box26277_2_gram16_leftRows.map Grid.ofRows
private theorem box26277_2_gram16_left_eq : splitChild? row26277Orientation.signs box26277_2_gram4_right 0 0 0 7 (77448641356741) false = box26277_2_gram16_left := by decide +kernel

private def box26277_2_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram4_right 0 0 0 7 (77448641356741) true).map Grid.toRows)
private def box26277_2_gram16_right : Option (Grid 12) := box26277_2_gram16_rightRows.map Grid.ofRows
private theorem box26277_2_gram16_right_eq : splitChild? row26277Orientation.signs box26277_2_gram4_right 0 0 0 7 (77448641356741) true = box26277_2_gram16_right := by decide +kernel

private def box26277_2_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram16_left.bind (run row26277Orientation.signs 2 0x71407130))).map Grid.toRows)
private def box26277_2_gram17_run0 : Option (Grid 12) := box26277_2_gram17_run0Rows.map Grid.ofRows
private theorem box26277_2_gram17_run0_eq : (box26277_2_gram16_left.bind (run row26277Orientation.signs 2 0x71407130)) = box26277_2_gram17_run0 := by decide +kernel

private theorem box26277_2_gram17_run : box26277_2_gram16_left.bind (run row26277Orientation.signs 2 0x71407130) = box26277_2_gram17_run0 :=
  box26277_2_gram17_run0_eq

private def box26277_2_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram17_run0 0 0 0 11 (169427929455476) false).map Grid.toRows)
private def box26277_2_gram17_left : Option (Grid 12) := box26277_2_gram17_leftRows.map Grid.ofRows
private theorem box26277_2_gram17_left_eq : splitChild? row26277Orientation.signs box26277_2_gram17_run0 0 0 0 11 (169427929455476) false = box26277_2_gram17_left := by decide +kernel

private def box26277_2_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram17_run0 0 0 0 11 (169427929455476) true).map Grid.toRows)
private def box26277_2_gram17_right : Option (Grid 12) := box26277_2_gram17_rightRows.map Grid.ofRows
private theorem box26277_2_gram17_right_eq : splitChild? row26277Orientation.signs box26277_2_gram17_run0 0 0 0 11 (169427929455476) true = box26277_2_gram17_right := by decide +kernel

private def box26277_2_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram17_left.bind (run row26277Orientation.signs 32 0x30b880b787b08740843070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b787b080b7804387b080b780b38741b34084b1b341b140b130))).map Grid.toRows)
private def box26277_2_gram18_run0 : Option (Grid 12) := box26277_2_gram18_run0Rows.map Grid.ofRows
private theorem box26277_2_gram18_run0_eq : (box26277_2_gram17_left.bind (run row26277Orientation.signs 32 0x30b880b787b08740843070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b787b080b7804387b080b780b38741b34084b1b341b140b130)) = box26277_2_gram18_run0 := by decide +kernel

private def box26277_2_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram18_run0.bind (run row26277Orientation.signs 17 0x30b880b787b08740843070b880b7804387b084b070b880b7804387b084b070b880b7))).map Grid.toRows)
private def box26277_2_gram18_run32 : Option (Grid 12) := box26277_2_gram18_run32Rows.map Grid.ofRows
private theorem box26277_2_gram18_run32_eq : (box26277_2_gram18_run0.bind (run row26277Orientation.signs 17 0x30b880b787b08740843070b880b7804387b084b070b880b7804387b084b070b880b7)) = box26277_2_gram18_run32 := by decide +kernel

private theorem box26277_2_gram18_run : box26277_2_gram17_left.bind (run row26277Orientation.signs 49 0x30b880b787b08740843070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b787b080b7804387b080b780b38741b34084b1b341b140b130) = box26277_2_gram18_run32 :=
  run_from_eq row26277Orientation.signs 32 17 0x30b880b787b08740843070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b787b080b7804387b080b780b38741b34084b1b341b140b130 box26277_2_gram18_run0_eq (box26277_2_gram18_run32_eq)

def box26277_2_gram18 : Tree 12 := .close 49 0x30b880b787b08740843070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b787b080b7804387b080b780b38741b34084b1b341b140b130
private theorem box26277_2_gram18_checked : box26277_2_gram18.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram17_left = true :=
  Tree.checkToFrom_close_eq box26277_2_gram18_run (by decide +kernel)

private def box26277_2_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram17_right.bind (run row26277Orientation.signs 12 0x80b787b373b8b340b34182b0b140b13080b7b270b340b320))).map Grid.toRows)
private def box26277_2_gram19_run0 : Option (Grid 12) := box26277_2_gram19_run0Rows.map Grid.ofRows
private theorem box26277_2_gram19_run0_eq : (box26277_2_gram17_right.bind (run row26277Orientation.signs 12 0x80b787b373b8b340b34182b0b140b13080b7b270b340b320)) = box26277_2_gram19_run0 := by decide +kernel

private theorem box26277_2_gram19_run : box26277_2_gram17_right.bind (run row26277Orientation.signs 12 0x80b787b373b8b340b34182b0b140b13080b7b270b340b320) = box26277_2_gram19_run0 :=
  box26277_2_gram19_run0_eq

private def box26277_2_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram19_run0 0 0 0 7 (51275362146764) false).map Grid.toRows)
private def box26277_2_gram19_left : Option (Grid 12) := box26277_2_gram19_leftRows.map Grid.ofRows
private theorem box26277_2_gram19_left_eq : splitChild? row26277Orientation.signs box26277_2_gram19_run0 0 0 0 7 (51275362146764) false = box26277_2_gram19_left := by decide +kernel

private def box26277_2_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram19_run0 0 0 0 7 (51275362146764) true).map Grid.toRows)
private def box26277_2_gram19_right : Option (Grid 12) := box26277_2_gram19_rightRows.map Grid.ofRows
private theorem box26277_2_gram19_right_eq : splitChild? row26277Orientation.signs box26277_2_gram19_run0 0 0 0 7 (51275362146764) true = box26277_2_gram19_right := by decide +kernel

private def box26277_2_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram19_left.bind (run row26277Orientation.signs 6 0x82b782b1b270217071408730))).map Grid.toRows)
private def box26277_2_gram20_run0 : Option (Grid 12) := box26277_2_gram20_run0Rows.map Grid.ofRows
private theorem box26277_2_gram20_run0_eq : (box26277_2_gram19_left.bind (run row26277Orientation.signs 6 0x82b782b1b270217071408730)) = box26277_2_gram20_run0 := by decide +kernel

private theorem box26277_2_gram20_run : box26277_2_gram19_left.bind (run row26277Orientation.signs 6 0x82b782b1b270217071408730) = box26277_2_gram20_run0 :=
  box26277_2_gram20_run0_eq

def box26277_2_gram20 : Tree 12 := .close 6 0x82b782b1b270217071408730
private theorem box26277_2_gram20_checked : box26277_2_gram20.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram19_left = true :=
  Tree.checkToFrom_close_eq box26277_2_gram20_run (by decide +kernel)

private def box26277_2_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram19_right.bind (run row26277Orientation.signs 12 0x73b8873282b1217482b0427082b780b74253547132707140))).map Grid.toRows)
private def box26277_2_gram21_run0 : Option (Grid 12) := box26277_2_gram21_run0Rows.map Grid.ofRows
private theorem box26277_2_gram21_run0_eq : (box26277_2_gram19_right.bind (run row26277Orientation.signs 12 0x73b8873282b1217482b0427082b780b74253547132707140)) = box26277_2_gram21_run0 := by decide +kernel

private theorem box26277_2_gram21_run : box26277_2_gram19_right.bind (run row26277Orientation.signs 12 0x73b8873282b1217482b0427082b780b74253547132707140) = box26277_2_gram21_run0 :=
  box26277_2_gram21_run0_eq

def box26277_2_gram21 : Tree 12 := .close 12 0x73b8873282b1217482b0427082b780b74253547132707140
private theorem box26277_2_gram21_checked : box26277_2_gram21.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram19_right = true :=
  Tree.checkToFrom_close_eq box26277_2_gram21_run (by decide +kernel)

def box26277_2_gram19 : Tree 12 := .split 12 0x80b787b373b8b340b34182b0b140b13080b7b270b340b320 0 7 (51275362146764) box26277_2_gram20 box26277_2_gram21
private theorem box26277_2_gram19_checked : box26277_2_gram19.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram17_right = true :=
  Tree.checkToFrom_split_eq box26277_2_gram19_run box26277_2_gram19_left_eq box26277_2_gram19_right_eq box26277_2_gram20_checked box26277_2_gram21_checked

def box26277_2_gram17 : Tree 12 := .split 2 0x71407130 0 11 (169427929455476) box26277_2_gram18 box26277_2_gram19
private theorem box26277_2_gram17_checked : box26277_2_gram17.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram16_left = true :=
  Tree.checkToFrom_split_eq box26277_2_gram17_run box26277_2_gram17_left_eq box26277_2_gram17_right_eq box26277_2_gram18_checked box26277_2_gram19_checked

private def box26277_2_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram16_right.bind (run row26277Orientation.signs 4 0x6072703254707640))).map Grid.toRows)
private def box26277_2_gram22_run0 : Option (Grid 12) := box26277_2_gram22_run0Rows.map Grid.ofRows
private theorem box26277_2_gram22_run0_eq : (box26277_2_gram16_right.bind (run row26277Orientation.signs 4 0x6072703254707640)) = box26277_2_gram22_run0 := by decide +kernel

private theorem box26277_2_gram22_run : box26277_2_gram16_right.bind (run row26277Orientation.signs 4 0x6072703254707640) = box26277_2_gram22_run0 :=
  box26277_2_gram22_run0_eq

private def box26277_2_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram22_run0 0 0 0 11 (169427929455476) false).map Grid.toRows)
private def box26277_2_gram22_left : Option (Grid 12) := box26277_2_gram22_leftRows.map Grid.ofRows
private theorem box26277_2_gram22_left_eq : splitChild? row26277Orientation.signs box26277_2_gram22_run0 0 0 0 11 (169427929455476) false = box26277_2_gram22_left := by decide +kernel

private def box26277_2_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram22_run0 0 0 0 11 (169427929455476) true).map Grid.toRows)
private def box26277_2_gram22_right : Option (Grid 12) := box26277_2_gram22_rightRows.map Grid.ofRows
private theorem box26277_2_gram22_right_eq : splitChild? row26277Orientation.signs box26277_2_gram22_run0 0 0 0 11 (169427929455476) true = box26277_2_gram22_right := by decide +kernel

private def box26277_2_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram22_left.bind (run row26277Orientation.signs 13 0x87b0b6408073b67273b880b3b273b340b541b341b270b140b130))).map Grid.toRows)
private def box26277_2_gram23_run0 : Option (Grid 12) := box26277_2_gram23_run0Rows.map Grid.ofRows
private theorem box26277_2_gram23_run0_eq : (box26277_2_gram22_left.bind (run row26277Orientation.signs 13 0x87b0b6408073b67273b880b3b273b340b541b341b270b140b130)) = box26277_2_gram23_run0 := by decide +kernel

private theorem box26277_2_gram23_run : box26277_2_gram22_left.bind (run row26277Orientation.signs 13 0x87b0b6408073b67273b880b3b273b340b541b341b270b140b130) = box26277_2_gram23_run0 :=
  box26277_2_gram23_run0_eq

private def box26277_2_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram23_run0 0 0 0 7 (106700503565212) false).map Grid.toRows)
private def box26277_2_gram23_left : Option (Grid 12) := box26277_2_gram23_leftRows.map Grid.ofRows
private theorem box26277_2_gram23_left_eq : splitChild? row26277Orientation.signs box26277_2_gram23_run0 0 0 0 7 (106700503565212) false = box26277_2_gram23_left := by decide +kernel

private def box26277_2_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram23_run0 0 0 0 7 (106700503565212) true).map Grid.toRows)
private def box26277_2_gram23_right : Option (Grid 12) := box26277_2_gram23_rightRows.map Grid.ofRows
private theorem box26277_2_gram23_right_eq : splitChild? row26277Orientation.signs box26277_2_gram23_run0 0 0 0 7 (106700503565212) true = box26277_2_gram23_right := by decide +kernel

private def box26277_2_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram23_left.bind (run row26277Orientation.signs 32 0x974094309410931093b891b891b790b798739073975393b894b793b7908790a69785a084a083807387b184b198708430b130a3b885b790b780b7b387a48697b5b375b57385738073814387b186b184b1b681b5418430b13080b7b3878073814387b184b18430b13080b7b387814387b184b08430b13080b7b387807387b186b15341b175547173407140))).map Grid.toRows)
private def box26277_2_gram24_run0 : Option (Grid 12) := box26277_2_gram24_run0Rows.map Grid.ofRows
private theorem box26277_2_gram24_run0_eq : (box26277_2_gram23_left.bind (run row26277Orientation.signs 32 0x974094309410931093b891b891b790b798739073975393b894b793b7908790a69785a084a083807387b184b198708430b130a3b885b790b780b7b387a48697b5b375b57385738073814387b186b184b1b681b5418430b13080b7b3878073814387b184b18430b13080b7b387814387b184b08430b13080b7b387807387b186b15341b175547173407140)) = box26277_2_gram24_run0 := by decide +kernel

private def box26277_2_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram24_run0.bind (run row26277Orientation.signs 32 0x974094309410931093b891b891b790b798739073975393b894b793b7908790a69785a084a083807387b184b198708430b130a3b885b790b780b7b387a48697b5b375b573857380738143))).map Grid.toRows)
private def box26277_2_gram24_run32 : Option (Grid 12) := box26277_2_gram24_run32Rows.map Grid.ofRows
private theorem box26277_2_gram24_run32_eq : (box26277_2_gram24_run0.bind (run row26277Orientation.signs 32 0x974094309410931093b891b891b790b798739073975393b894b793b7908790a69785a084a083807387b184b198708430b130a3b885b790b780b7b387a48697b5b375b573857380738143)) = box26277_2_gram24_run32 := by decide +kernel

private def box26277_2_gram24_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram24_run32.bind (run row26277Orientation.signs 5 0x974094309410931093b8))).map Grid.toRows)
private def box26277_2_gram24_run64 : Option (Grid 12) := box26277_2_gram24_run64Rows.map Grid.ofRows
private theorem box26277_2_gram24_run64_eq : (box26277_2_gram24_run32.bind (run row26277Orientation.signs 5 0x974094309410931093b8)) = box26277_2_gram24_run64 := by decide +kernel

private theorem box26277_2_gram24_run : box26277_2_gram23_left.bind (run row26277Orientation.signs 69 0x974094309410931093b891b891b790b798739073975393b894b793b7908790a69785a084a083807387b184b198708430b130a3b885b790b780b7b387a48697b5b375b57385738073814387b186b184b1b681b5418430b13080b7b3878073814387b184b18430b13080b7b387814387b184b08430b13080b7b387807387b186b15341b175547173407140) = box26277_2_gram24_run64 :=
  run_from_eq row26277Orientation.signs 32 37 0x974094309410931093b891b891b790b798739073975393b894b793b7908790a69785a084a083807387b184b198708430b130a3b885b790b780b7b387a48697b5b375b57385738073814387b186b184b1b681b5418430b13080b7b3878073814387b184b18430b13080b7b387814387b184b08430b13080b7b387807387b186b15341b175547173407140 box26277_2_gram24_run0_eq (run_from_eq row26277Orientation.signs 32 5 0x974094309410931093b891b891b790b798739073975393b894b793b7908790a69785a084a083807387b184b198708430b130a3b885b790b780b7b387a48697b5b375b573857380738143 box26277_2_gram24_run32_eq (box26277_2_gram24_run64_eq))

def box26277_2_gram24 : Tree 12 := .close 69 0x974094309410931093b891b891b790b798739073975393b894b793b7908790a69785a084a083807387b184b198708430b130a3b885b790b780b7b387a48697b5b375b57385738073814387b186b184b1b681b5418430b13080b7b3878073814387b184b18430b13080b7b387814387b184b08430b13080b7b387807387b186b15341b175547173407140
private theorem box26277_2_gram24_checked : box26277_2_gram24.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram23_left = true :=
  Tree.checkToFrom_close_eq box26277_2_gram24_run (by decide +kernel)

private def box26277_2_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram23_right.bind (run row26277Orientation.signs 32 0x61a9918798a6a18697b5a1659165b5738173a14387b196b186b1b681b6406140b130b387a486a386b175916573648173607287b186b184b1b6818471b54186b0b64076406540734063407140614065748173807371536072703287b16371534150415470327076407140))).map Grid.toRows)
private def box26277_2_gram25_run0 : Option (Grid 12) := box26277_2_gram25_run0Rows.map Grid.ofRows
private theorem box26277_2_gram25_run0_eq : (box26277_2_gram23_right.bind (run row26277Orientation.signs 32 0x61a9918798a6a18697b5a1659165b5738173a14387b196b186b1b681b6406140b130b387a486a386b175916573648173607287b186b184b1b6818471b54186b0b64076406540734063407140614065748173807371536072703287b16371534150415470327076407140)) = box26277_2_gram25_run0 := by decide +kernel

private def box26277_2_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram25_run0.bind (run row26277Orientation.signs 21 0x61a9918798a6a18697b5a1659165b5738173a14387b196b186b1b681b6406140b130b387a486a386b175))).map Grid.toRows)
private def box26277_2_gram25_run32 : Option (Grid 12) := box26277_2_gram25_run32Rows.map Grid.ofRows
private theorem box26277_2_gram25_run32_eq : (box26277_2_gram25_run0.bind (run row26277Orientation.signs 21 0x61a9918798a6a18697b5a1659165b5738173a14387b196b186b1b681b6406140b130b387a486a386b175)) = box26277_2_gram25_run32 := by decide +kernel

private theorem box26277_2_gram25_run : box26277_2_gram23_right.bind (run row26277Orientation.signs 53 0x61a9918798a6a18697b5a1659165b5738173a14387b196b186b1b681b6406140b130b387a486a386b175916573648173607287b186b184b1b6818471b54186b0b64076406540734063407140614065748173807371536072703287b16371534150415470327076407140) = box26277_2_gram25_run32 :=
  run_from_eq row26277Orientation.signs 32 21 0x61a9918798a6a18697b5a1659165b5738173a14387b196b186b1b681b6406140b130b387a486a386b175916573648173607287b186b184b1b6818471b54186b0b64076406540734063407140614065748173807371536072703287b16371534150415470327076407140 box26277_2_gram25_run0_eq (box26277_2_gram25_run32_eq)

def box26277_2_gram25 : Tree 12 := .close 53 0x61a9918798a6a18697b5a1659165b5738173a14387b196b186b1b681b6406140b130b387a486a386b175916573648173607287b186b184b1b6818471b54186b0b64076406540734063407140614065748173807371536072703287b16371534150415470327076407140
private theorem box26277_2_gram25_checked : box26277_2_gram25.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram23_right = true :=
  Tree.checkToFrom_close_eq box26277_2_gram25_run (by decide +kernel)

def box26277_2_gram23 : Tree 12 := .split 13 0x87b0b6408073b67273b880b3b273b340b541b341b270b140b130 0 7 (106700503565212) box26277_2_gram24 box26277_2_gram25
private theorem box26277_2_gram23_checked : box26277_2_gram23.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram22_left = true :=
  Tree.checkToFrom_split_eq box26277_2_gram23_run box26277_2_gram23_left_eq box26277_2_gram23_right_eq box26277_2_gram24_checked box26277_2_gram25_checked

private def box26277_2_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram22_right.bind (run row26277Orientation.signs 6 0xb340b341b140b130b340b320))).map Grid.toRows)
private def box26277_2_gram26_run0 : Option (Grid 12) := box26277_2_gram26_run0Rows.map Grid.ofRows
private theorem box26277_2_gram26_run0_eq : (box26277_2_gram22_right.bind (run row26277Orientation.signs 6 0xb340b341b140b130b340b320)) = box26277_2_gram26_run0 := by decide +kernel

private theorem box26277_2_gram26_run : box26277_2_gram22_right.bind (run row26277Orientation.signs 6 0xb340b341b140b130b340b320) = box26277_2_gram26_run0 :=
  box26277_2_gram26_run0_eq

private def box26277_2_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram26_run0 0 0 0 7 (106550780978928) false).map Grid.toRows)
private def box26277_2_gram26_left : Option (Grid 12) := box26277_2_gram26_leftRows.map Grid.ofRows
private theorem box26277_2_gram26_left_eq : splitChild? row26277Orientation.signs box26277_2_gram26_run0 0 0 0 7 (106550780978928) false = box26277_2_gram26_left := by decide +kernel

private def box26277_2_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram26_run0 0 0 0 7 (106550780978928) true).map Grid.toRows)
private def box26277_2_gram26_right : Option (Grid 12) := box26277_2_gram26_rightRows.map Grid.ofRows
private theorem box26277_2_gram26_right_eq : splitChild? row26277Orientation.signs box26277_2_gram26_run0 0 0 0 7 (106550780978928) true = box26277_2_gram26_right := by decide +kernel

private def box26277_2_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram26_left.bind (run row26277Orientation.signs 4 0x80b787b373407140))).map Grid.toRows)
private def box26277_2_gram27_run0 : Option (Grid 12) := box26277_2_gram27_run0Rows.map Grid.ofRows
private theorem box26277_2_gram27_run0_eq : (box26277_2_gram26_left.bind (run row26277Orientation.signs 4 0x80b787b373407140)) = box26277_2_gram27_run0 := by decide +kernel

private theorem box26277_2_gram27_run : box26277_2_gram26_left.bind (run row26277Orientation.signs 4 0x80b787b373407140) = box26277_2_gram27_run0 :=
  box26277_2_gram27_run0_eq

private def box26277_2_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram27_run0 0 0 0 11 (187162060157394) false).map Grid.toRows)
private def box26277_2_gram27_left : Option (Grid 12) := box26277_2_gram27_leftRows.map Grid.ofRows
private theorem box26277_2_gram27_left_eq : splitChild? row26277Orientation.signs box26277_2_gram27_run0 0 0 0 11 (187162060157394) false = box26277_2_gram27_left := by decide +kernel

private def box26277_2_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_2_gram27_run0 0 0 0 11 (187162060157394) true).map Grid.toRows)
private def box26277_2_gram27_right : Option (Grid 12) := box26277_2_gram27_rightRows.map Grid.ofRows
private theorem box26277_2_gram27_right_eq : splitChild? row26277Orientation.signs box26277_2_gram27_run0 0 0 0 11 (187162060157394) true = box26277_2_gram27_right := by decide +kernel

private def box26277_2_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram27_left.bind (run row26277Orientation.signs 14 0xb287827387b132708730b13073b880b7b38787b187b0b270b340b140))).map Grid.toRows)
private def box26277_2_gram28_run0 : Option (Grid 12) := box26277_2_gram28_run0Rows.map Grid.ofRows
private theorem box26277_2_gram28_run0_eq : (box26277_2_gram27_left.bind (run row26277Orientation.signs 14 0xb287827387b132708730b13073b880b7b38787b187b0b270b340b140)) = box26277_2_gram28_run0 := by decide +kernel

private theorem box26277_2_gram28_run : box26277_2_gram27_left.bind (run row26277Orientation.signs 14 0xb287827387b132708730b13073b880b7b38787b187b0b270b340b140) = box26277_2_gram28_run0 :=
  box26277_2_gram28_run0_eq

def box26277_2_gram28 : Tree 12 := .close 14 0xb287827387b132708730b13073b880b7b38787b187b0b270b340b140
private theorem box26277_2_gram28_checked : box26277_2_gram28.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram27_left = true :=
  Tree.checkToFrom_close_eq box26277_2_gram28_run (by decide +kernel)

private def box26277_2_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram27_right.bind (run row26277Orientation.signs 9 0x30b880b7b370873073b880b787b380b3b340))).map Grid.toRows)
private def box26277_2_gram29_run0 : Option (Grid 12) := box26277_2_gram29_run0Rows.map Grid.ofRows
private theorem box26277_2_gram29_run0_eq : (box26277_2_gram27_right.bind (run row26277Orientation.signs 9 0x30b880b7b370873073b880b787b380b3b340)) = box26277_2_gram29_run0 := by decide +kernel

private theorem box26277_2_gram29_run : box26277_2_gram27_right.bind (run row26277Orientation.signs 9 0x30b880b7b370873073b880b787b380b3b340) = box26277_2_gram29_run0 :=
  box26277_2_gram29_run0_eq

def box26277_2_gram29 : Tree 12 := .close 9 0x30b880b7b370873073b880b787b380b3b340
private theorem box26277_2_gram29_checked : box26277_2_gram29.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram27_right = true :=
  Tree.checkToFrom_close_eq box26277_2_gram29_run (by decide +kernel)

def box26277_2_gram27 : Tree 12 := .split 4 0x80b787b373407140 0 11 (187162060157394) box26277_2_gram28 box26277_2_gram29
private theorem box26277_2_gram27_checked : box26277_2_gram27.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram26_left = true :=
  Tree.checkToFrom_split_eq box26277_2_gram27_run box26277_2_gram27_left_eq box26277_2_gram27_right_eq box26277_2_gram28_checked box26277_2_gram29_checked

private def box26277_2_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram26_right.bind (run row26277Orientation.signs 32 0x8053538285b982b79873975387b198719371b230b13093b893b780b7b387918797b57364b57352738173b532703287b1987132507640b130b38782735273817387b17140b130b387703287b13250916573645273873282b18261b2707640654063407140614073646072703286b1b6813250b640764063406140213065747153b672607270326371534150415470b270327076407140))).map Grid.toRows)
private def box26277_2_gram30_run0 : Option (Grid 12) := box26277_2_gram30_run0Rows.map Grid.ofRows
private theorem box26277_2_gram30_run0_eq : (box26277_2_gram26_right.bind (run row26277Orientation.signs 32 0x8053538285b982b79873975387b198719371b230b13093b893b780b7b387918797b57364b57352738173b532703287b1987132507640b130b38782735273817387b17140b130b387703287b13250916573645273873282b18261b2707640654063407140614073646072703286b1b6813250b640764063406140213065747153b672607270326371534150415470b270327076407140)) = box26277_2_gram30_run0 := by decide +kernel

private def box26277_2_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram30_run0.bind (run row26277Orientation.signs 32 0x8053538285b982b79873975387b198719371b230b13093b893b780b7b387918797b57364b57352738173b532703287b1987132507640b130b38782735273817387b17140b130b387703287b132509165736452738732))).map Grid.toRows)
private def box26277_2_gram30_run32 : Option (Grid 12) := box26277_2_gram30_run32Rows.map Grid.ofRows
private theorem box26277_2_gram30_run32_eq : (box26277_2_gram30_run0.bind (run row26277Orientation.signs 32 0x8053538285b982b79873975387b198719371b230b13093b893b780b7b387918797b57364b57352738173b532703287b1987132507640b130b38782735273817387b17140b130b387703287b132509165736452738732)) = box26277_2_gram30_run32 := by decide +kernel

private def box26277_2_gram30_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_2_gram30_run32.bind (run row26277Orientation.signs 11 0x8053538285b982b79873975387b198719371b230b130))).map Grid.toRows)
private def box26277_2_gram30_run64 : Option (Grid 12) := box26277_2_gram30_run64Rows.map Grid.ofRows
private theorem box26277_2_gram30_run64_eq : (box26277_2_gram30_run32.bind (run row26277Orientation.signs 11 0x8053538285b982b79873975387b198719371b230b130)) = box26277_2_gram30_run64 := by decide +kernel

private theorem box26277_2_gram30_run : box26277_2_gram26_right.bind (run row26277Orientation.signs 75 0x8053538285b982b79873975387b198719371b230b13093b893b780b7b387918797b57364b57352738173b532703287b1987132507640b130b38782735273817387b17140b130b387703287b13250916573645273873282b18261b2707640654063407140614073646072703286b1b6813250b640764063406140213065747153b672607270326371534150415470b270327076407140) = box26277_2_gram30_run64 :=
  run_from_eq row26277Orientation.signs 32 43 0x8053538285b982b79873975387b198719371b230b13093b893b780b7b387918797b57364b57352738173b532703287b1987132507640b130b38782735273817387b17140b130b387703287b13250916573645273873282b18261b2707640654063407140614073646072703286b1b6813250b640764063406140213065747153b672607270326371534150415470b270327076407140 box26277_2_gram30_run0_eq (run_from_eq row26277Orientation.signs 32 11 0x8053538285b982b79873975387b198719371b230b13093b893b780b7b387918797b57364b57352738173b532703287b1987132507640b130b38782735273817387b17140b130b387703287b132509165736452738732 box26277_2_gram30_run32_eq (box26277_2_gram30_run64_eq))

def box26277_2_gram30 : Tree 12 := .close 75 0x8053538285b982b79873975387b198719371b230b13093b893b780b7b387918797b57364b57352738173b532703287b1987132507640b130b38782735273817387b17140b130b387703287b13250916573645273873282b18261b2707640654063407140614073646072703286b1b6813250b640764063406140213065747153b672607270326371534150415470b270327076407140
private theorem box26277_2_gram30_checked : box26277_2_gram30.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram26_right = true :=
  Tree.checkToFrom_close_eq box26277_2_gram30_run (by decide +kernel)

def box26277_2_gram26 : Tree 12 := .split 6 0xb340b341b140b130b340b320 0 7 (106550780978928) box26277_2_gram27 box26277_2_gram30
private theorem box26277_2_gram26_checked : box26277_2_gram26.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram22_right = true :=
  Tree.checkToFrom_split_eq box26277_2_gram26_run box26277_2_gram26_left_eq box26277_2_gram26_right_eq box26277_2_gram27_checked box26277_2_gram30_checked

def box26277_2_gram22 : Tree 12 := .split 4 0x6072703254707640 0 11 (169427929455476) box26277_2_gram23 box26277_2_gram26
private theorem box26277_2_gram22_checked : box26277_2_gram22.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram16_right = true :=
  Tree.checkToFrom_split_eq box26277_2_gram22_run box26277_2_gram22_left_eq box26277_2_gram22_right_eq box26277_2_gram23_checked box26277_2_gram26_checked

def box26277_2_gram16 : Tree 12 := .split 0 0x0 0 7 (77448641356741) box26277_2_gram17 box26277_2_gram22
private theorem box26277_2_gram16_checked : box26277_2_gram16.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram4_right = true :=
  Tree.checkToFrom_split_eq box26277_2_gram16_run box26277_2_gram16_left_eq box26277_2_gram16_right_eq box26277_2_gram17_checked box26277_2_gram22_checked

def box26277_2_gram4 : Tree 12 := .split 0 0x0 0 11 (133959668051641) box26277_2_gram5 box26277_2_gram16
private theorem box26277_2_gram4_checked : box26277_2_gram4.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box26277_2_gram4_run box26277_2_gram4_left_eq box26277_2_gram4_right_eq box26277_2_gram5_checked box26277_2_gram16_checked

def box26277_2_gram0 : Tree 12 := .split 6 0x547371539051853150212150 0 11 (63023145243971) box26277_2_gram1 box26277_2_gram4
private theorem box26277_2_gram0_checked : box26277_2_gram0.checkToFrom row26277Orientation.signs (fun _ => false) box26277_2_start = true :=
  Tree.checkToFrom_split_eq box26277_2_gram0_run box26277_2_gram0_left_eq box26277_2_gram0_right_eq box26277_2_gram1_checked box26277_2_gram4_checked

def box26277_2 : CoherenceTree 12 := .box box26277_2_gram0

theorem box26277_2_checked : box26277_2.withAngles row26277Pattern row26277Orientation.signs row26277Cuts
    (fun _ _ => false) (204526754952379, 204896190859312) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26277Pattern) (s := row26277Orientation.signs) (cuts := row26277Cuts)
    (finish := (fun _ _ => false)) (b := (204526754952379, 204896190859312)) (t := box26277_2_gram0)
    box26277_2_start_eq box26277_2_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
