module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26277 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26277_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26277Pattern row26277Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box26277_3_start : Option (Grid 12) := box26277_3_startRows.map Grid.ofRows
private theorem box26277_3_start_eq : (some (angleStart row26277Pattern row26277Cuts (204896190859312, 205265626766245))) = box26277_3_start := by decide +kernel

private def box26277_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_start.bind (run row26277Orientation.signs 5 0x54737153853150212150))).map Grid.toRows)
private def box26277_3_gram0_run0 : Option (Grid 12) := box26277_3_gram0_run0Rows.map Grid.ofRows
private theorem box26277_3_gram0_run0_eq : (box26277_3_start.bind (run row26277Orientation.signs 5 0x54737153853150212150)) = box26277_3_gram0_run0 := by decide +kernel

private theorem box26277_3_gram0_run : box26277_3_start.bind (run row26277Orientation.signs 5 0x54737153853150212150) = box26277_3_gram0_run0 :=
  box26277_3_gram0_run0_eq

private def box26277_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram0_run0 0 0 0 11 (64567642646808) false).map Grid.toRows)
private def box26277_3_gram0_left : Option (Grid 12) := box26277_3_gram0_leftRows.map Grid.ofRows
private theorem box26277_3_gram0_left_eq : splitChild? row26277Orientation.signs box26277_3_gram0_run0 0 0 0 11 (64567642646808) false = box26277_3_gram0_left := by decide +kernel

private def box26277_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram0_run0 0 0 0 11 (64567642646808) true).map Grid.toRows)
private def box26277_3_gram0_right : Option (Grid 12) := box26277_3_gram0_rightRows.map Grid.ofRows
private theorem box26277_3_gram0_right_eq : splitChild? row26277Orientation.signs box26277_3_gram0_run0 0 0 0 11 (64567642646808) true = box26277_3_gram0_right := by decide +kernel

private def box26277_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram0_left.bind (run row26277Orientation.signs 9 0xb175b540b043b375b540b340b043714070b4))).map Grid.toRows)
private def box26277_3_gram1_run0 : Option (Grid 12) := box26277_3_gram1_run0Rows.map Grid.ofRows
private theorem box26277_3_gram1_run0_eq : (box26277_3_gram0_left.bind (run row26277Orientation.signs 9 0xb175b540b043b375b540b340b043714070b4)) = box26277_3_gram1_run0 := by decide +kernel

private theorem box26277_3_gram1_run : box26277_3_gram0_left.bind (run row26277Orientation.signs 9 0xb175b540b043b375b540b340b043714070b4) = box26277_3_gram1_run0 :=
  box26277_3_gram1_run0_eq

private def box26277_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram1_run0 0 0 0 11 (5683697408725) false).map Grid.toRows)
private def box26277_3_gram1_left : Option (Grid 12) := box26277_3_gram1_leftRows.map Grid.ofRows
private theorem box26277_3_gram1_left_eq : splitChild? row26277Orientation.signs box26277_3_gram1_run0 0 0 0 11 (5683697408725) false = box26277_3_gram1_left := by decide +kernel

private def box26277_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram1_run0 0 0 0 11 (5683697408725) true).map Grid.toRows)
private def box26277_3_gram1_right : Option (Grid 12) := box26277_3_gram1_rightRows.map Grid.ofRows
private theorem box26277_3_gram1_right_eq : splitChild? row26277Orientation.signs box26277_3_gram1_run0 0 0 0 11 (5683697408725) true = box26277_3_gram1_right := by decide +kernel

private def box26277_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram1_left.bind (run row26277Orientation.signs 8 0xb054504354b1b04154b0b470b140b120))).map Grid.toRows)
private def box26277_3_gram2_run0 : Option (Grid 12) := box26277_3_gram2_run0Rows.map Grid.ofRows
private theorem box26277_3_gram2_run0_eq : (box26277_3_gram1_left.bind (run row26277Orientation.signs 8 0xb054504354b1b04154b0b470b140b120)) = box26277_3_gram2_run0 := by decide +kernel

private theorem box26277_3_gram2_run : box26277_3_gram1_left.bind (run row26277Orientation.signs 8 0xb054504354b1b04154b0b470b140b120) = box26277_3_gram2_run0 :=
  box26277_3_gram2_run0_eq

def box26277_3_gram2 : Tree 12 := .close 8 0xb054504354b1b04154b0b470b140b120
private theorem box26277_3_gram2_checked : box26277_3_gram2.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box26277_3_gram2_run (by decide +kernel)

private def box26277_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram1_right.bind (run row26277Orientation.signs 32 0x705454b150b1b541b0415470b140b410541050b7b17571b470b4b541b410b17571b4b541b0415470b140b41050b7b17571b4b541b041b1407140b17570b4b541b041b17571b4b541b140b130))).map Grid.toRows)
private def box26277_3_gram3_run0 : Option (Grid 12) := box26277_3_gram3_run0Rows.map Grid.ofRows
private theorem box26277_3_gram3_run0_eq : (box26277_3_gram1_right.bind (run row26277Orientation.signs 32 0x705454b150b1b541b0415470b140b410541050b7b17571b470b4b541b410b17571b4b541b0415470b140b41050b7b17571b4b541b041b1407140b17570b4b541b041b17571b4b541b140b130)) = box26277_3_gram3_run0 := by decide +kernel

private def box26277_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram3_run0.bind (run row26277Orientation.signs 6 0x705454b150b1b541b0415470))).map Grid.toRows)
private def box26277_3_gram3_run32 : Option (Grid 12) := box26277_3_gram3_run32Rows.map Grid.ofRows
private theorem box26277_3_gram3_run32_eq : (box26277_3_gram3_run0.bind (run row26277Orientation.signs 6 0x705454b150b1b541b0415470)) = box26277_3_gram3_run32 := by decide +kernel

private theorem box26277_3_gram3_run : box26277_3_gram1_right.bind (run row26277Orientation.signs 38 0x705454b150b1b541b0415470b140b410541050b7b17571b470b4b541b410b17571b4b541b0415470b140b41050b7b17571b4b541b041b1407140b17570b4b541b041b17571b4b541b140b130) = box26277_3_gram3_run32 :=
  run_from_eq row26277Orientation.signs 32 6 0x705454b150b1b541b0415470b140b410541050b7b17571b470b4b541b410b17571b4b541b0415470b140b41050b7b17571b4b541b041b1407140b17570b4b541b041b17571b4b541b140b130 box26277_3_gram3_run0_eq (box26277_3_gram3_run32_eq)

def box26277_3_gram3 : Tree 12 := .close 38 0x705454b150b1b541b0415470b140b410541050b7b17571b470b4b541b410b17571b4b541b0415470b140b41050b7b17571b4b541b041b1407140b17570b4b541b041b17571b4b541b140b130
private theorem box26277_3_gram3_checked : box26277_3_gram3.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box26277_3_gram3_run (by decide +kernel)

def box26277_3_gram1 : Tree 12 := .split 9 0xb175b540b043b375b540b340b043714070b4 0 11 (5683697408725) box26277_3_gram2 box26277_3_gram3
private theorem box26277_3_gram1_checked : box26277_3_gram1.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box26277_3_gram1_run box26277_3_gram1_left_eq box26277_3_gram1_right_eq box26277_3_gram2_checked box26277_3_gram3_checked

private theorem box26277_3_gram4_run : box26277_3_gram0_right.bind (run row26277Orientation.signs 0 0x0) = box26277_3_gram0_right :=
  run_from_zero row26277Orientation.signs 0 box26277_3_gram0_right

private def box26277_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram0_right 0 0 0 11 (134916634706526) false).map Grid.toRows)
private def box26277_3_gram4_left : Option (Grid 12) := box26277_3_gram4_leftRows.map Grid.ofRows
private theorem box26277_3_gram4_left_eq : splitChild? row26277Orientation.signs box26277_3_gram0_right 0 0 0 11 (134916634706526) false = box26277_3_gram4_left := by decide +kernel

private def box26277_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram0_right 0 0 0 11 (134916634706526) true).map Grid.toRows)
private def box26277_3_gram4_right : Option (Grid 12) := box26277_3_gram4_rightRows.map Grid.ofRows
private theorem box26277_3_gram4_right_eq : splitChild? row26277Orientation.signs box26277_3_gram0_right 0 0 0 11 (134916634706526) true = box26277_3_gram4_right := by decide +kernel

private def box26277_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram4_left.bind (run row26277Orientation.signs 3 0xb140b130b340))).map Grid.toRows)
private def box26277_3_gram5_run0 : Option (Grid 12) := box26277_3_gram5_run0Rows.map Grid.ofRows
private theorem box26277_3_gram5_run0_eq : (box26277_3_gram4_left.bind (run row26277Orientation.signs 3 0xb140b130b340)) = box26277_3_gram5_run0 := by decide +kernel

private theorem box26277_3_gram5_run : box26277_3_gram4_left.bind (run row26277Orientation.signs 3 0xb140b130b340) = box26277_3_gram5_run0 :=
  box26277_3_gram5_run0_eq

private def box26277_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram5_run0 0 0 0 7 (77890455522366) false).map Grid.toRows)
private def box26277_3_gram5_left : Option (Grid 12) := box26277_3_gram5_leftRows.map Grid.ofRows
private theorem box26277_3_gram5_left_eq : splitChild? row26277Orientation.signs box26277_3_gram5_run0 0 0 0 7 (77890455522366) false = box26277_3_gram5_left := by decide +kernel

private def box26277_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram5_run0 0 0 0 7 (77890455522366) true).map Grid.toRows)
private def box26277_3_gram5_right : Option (Grid 12) := box26277_3_gram5_rightRows.map Grid.ofRows
private theorem box26277_3_gram5_right_eq : splitChild? row26277Orientation.signs box26277_3_gram5_run0 0 0 0 7 (77890455522366) true = box26277_3_gram5_right := by decide +kernel

private def box26277_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram5_left.bind (run row26277Orientation.signs 2 0x71407130))).map Grid.toRows)
private def box26277_3_gram6_run0 : Option (Grid 12) := box26277_3_gram6_run0Rows.map Grid.ofRows
private theorem box26277_3_gram6_run0_eq : (box26277_3_gram5_left.bind (run row26277Orientation.signs 2 0x71407130)) = box26277_3_gram6_run0 := by decide +kernel

private theorem box26277_3_gram6_run : box26277_3_gram5_left.bind (run row26277Orientation.signs 2 0x71407130) = box26277_3_gram6_run0 :=
  box26277_3_gram6_run0_eq

private def box26277_3_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram6_run0 0 0 0 11 (99742138676667) false).map Grid.toRows)
private def box26277_3_gram6_left : Option (Grid 12) := box26277_3_gram6_leftRows.map Grid.ofRows
private theorem box26277_3_gram6_left_eq : splitChild? row26277Orientation.signs box26277_3_gram6_run0 0 0 0 11 (99742138676667) false = box26277_3_gram6_left := by decide +kernel

private def box26277_3_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram6_run0 0 0 0 11 (99742138676667) true).map Grid.toRows)
private def box26277_3_gram6_right : Option (Grid 12) := box26277_3_gram6_rightRows.map Grid.ofRows
private theorem box26277_3_gram6_right_eq : splitChild? row26277Orientation.signs box26277_3_gram6_run0 0 0 0 11 (99742138676667) true = box26277_3_gram6_right := by decide +kernel

private def box26277_3_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram6_left.bind (run row26277Orientation.signs 32 0xb175718585738143534187b084b05470714073b870b885b7804354b1b341b041843187b084b0b140b17581438043b041843184b0b540817585738143804354b1b14085b7b175b041502187b084b02150b540b175804354b1502184b02150b540541050b7b17585438043502184b054702150b540541050b780b3b541b540b340b140))).map Grid.toRows)
private def box26277_3_gram7_run0 : Option (Grid 12) := box26277_3_gram7_run0Rows.map Grid.ofRows
private theorem box26277_3_gram7_run0_eq : (box26277_3_gram6_left.bind (run row26277Orientation.signs 32 0xb175718585738143534187b084b05470714073b870b885b7804354b1b341b041843187b084b0b140b17581438043b041843184b0b540817585738143804354b1b14085b7b175b041502187b084b02150b540b175804354b1502184b02150b540541050b7b17585438043502184b054702150b540541050b780b3b541b540b340b140)) = box26277_3_gram7_run0 := by decide +kernel

private def box26277_3_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram7_run0.bind (run row26277Orientation.signs 32 0xb175718585738143534187b084b05470714073b870b885b7804354b1b341b041843187b084b0b140b17581438043b041843184b0b540817585738143804354b1b140))).map Grid.toRows)
private def box26277_3_gram7_run32 : Option (Grid 12) := box26277_3_gram7_run32Rows.map Grid.ofRows
private theorem box26277_3_gram7_run32_eq : (box26277_3_gram7_run0.bind (run row26277Orientation.signs 32 0xb175718585738143534187b084b05470714073b870b885b7804354b1b341b041843187b084b0b140b17581438043b041843184b0b540817585738143804354b1b140)) = box26277_3_gram7_run32 := by decide +kernel

private def box26277_3_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram7_run32.bind (run row26277Orientation.signs 1 0xb175))).map Grid.toRows)
private def box26277_3_gram7_run64 : Option (Grid 12) := box26277_3_gram7_run64Rows.map Grid.ofRows
private theorem box26277_3_gram7_run64_eq : (box26277_3_gram7_run32.bind (run row26277Orientation.signs 1 0xb175)) = box26277_3_gram7_run64 := by decide +kernel

private theorem box26277_3_gram7_run : box26277_3_gram6_left.bind (run row26277Orientation.signs 65 0xb175718585738143534187b084b05470714073b870b885b7804354b1b341b041843187b084b0b140b17581438043b041843184b0b540817585738143804354b1b14085b7b175b041502187b084b02150b540b175804354b1502184b02150b540541050b7b17585438043502184b054702150b540541050b780b3b541b540b340b140) = box26277_3_gram7_run64 :=
  run_from_eq row26277Orientation.signs 32 33 0xb175718585738143534187b084b05470714073b870b885b7804354b1b341b041843187b084b0b140b17581438043b041843184b0b540817585738143804354b1b14085b7b175b041502187b084b02150b540b175804354b1502184b02150b540541050b7b17585438043502184b054702150b540541050b780b3b541b540b340b140 box26277_3_gram7_run0_eq (run_from_eq row26277Orientation.signs 32 1 0xb175718585738143534187b084b05470714073b870b885b7804354b1b341b041843187b084b0b140b17581438043b041843184b0b540817585738143804354b1b140 box26277_3_gram7_run32_eq (box26277_3_gram7_run64_eq))

def box26277_3_gram7 : Tree 12 := .close 65 0xb175718585738143534187b084b05470714073b870b885b7804354b1b341b041843187b084b0b140b17581438043b041843184b0b540817585738143804354b1b14085b7b175b041502187b084b02150b540b175804354b1502184b02150b540541050b7b17585438043502184b054702150b540541050b780b3b541b540b340b140
private theorem box26277_3_gram7_checked : box26277_3_gram7.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram6_left = true :=
  Tree.checkToFrom_close_eq box26277_3_gram7_run (by decide +kernel)

private def box26277_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram6_right.bind (run row26277Orientation.signs 24 0x70b880b7804387b084b070b880b787b0804384b070b880b7804387b084b080b7804387b084b080b780b387b0b340b140))).map Grid.toRows)
private def box26277_3_gram8_run0 : Option (Grid 12) := box26277_3_gram8_run0Rows.map Grid.ofRows
private theorem box26277_3_gram8_run0_eq : (box26277_3_gram6_right.bind (run row26277Orientation.signs 24 0x70b880b7804387b084b070b880b787b0804384b070b880b7804387b084b080b7804387b084b080b780b387b0b340b140)) = box26277_3_gram8_run0 := by decide +kernel

private theorem box26277_3_gram8_run : box26277_3_gram6_right.bind (run row26277Orientation.signs 24 0x70b880b7804387b084b070b880b787b0804384b070b880b7804387b084b080b7804387b084b080b780b387b0b340b140) = box26277_3_gram8_run0 :=
  box26277_3_gram8_run0_eq

private def box26277_3_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram8_run0 0 0 0 7 (51211486785575) false).map Grid.toRows)
private def box26277_3_gram8_left : Option (Grid 12) := box26277_3_gram8_leftRows.map Grid.ofRows
private theorem box26277_3_gram8_left_eq : splitChild? row26277Orientation.signs box26277_3_gram8_run0 0 0 0 7 (51211486785575) false = box26277_3_gram8_left := by decide +kernel

private def box26277_3_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram8_run0 0 0 0 7 (51211486785575) true).map Grid.toRows)
private def box26277_3_gram8_right : Option (Grid 12) := box26277_3_gram8_rightRows.map Grid.ofRows
private theorem box26277_3_gram8_right_eq : splitChild? row26277Orientation.signs box26277_3_gram8_run0 0 0 0 7 (51211486785575) true = box26277_3_gram8_right := by decide +kernel

private def box26277_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram8_left.bind (run row26277Orientation.signs 11 0xb480b4708470843070b880b7804387b084b0b4708430))).map Grid.toRows)
private def box26277_3_gram9_run0 : Option (Grid 12) := box26277_3_gram9_run0Rows.map Grid.ofRows
private theorem box26277_3_gram9_run0_eq : (box26277_3_gram8_left.bind (run row26277Orientation.signs 11 0xb480b4708470843070b880b7804387b084b0b4708430)) = box26277_3_gram9_run0 := by decide +kernel

private theorem box26277_3_gram9_run : box26277_3_gram8_left.bind (run row26277Orientation.signs 11 0xb480b4708470843070b880b7804387b084b0b4708430) = box26277_3_gram9_run0 :=
  box26277_3_gram9_run0_eq

def box26277_3_gram9 : Tree 12 := .close 11 0xb480b4708470843070b880b7804387b084b0b4708430
private theorem box26277_3_gram9_checked : box26277_3_gram9.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram8_left = true :=
  Tree.checkToFrom_close_eq box26277_3_gram9_run (by decide +kernel)

private def box26277_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram8_right.bind (run row26277Orientation.signs 26 0x8043843180b78175875381435341b04184b05470b140843085b780b750b7b175857380435471b54187b084b0b470547073407140))).map Grid.toRows)
private def box26277_3_gram10_run0 : Option (Grid 12) := box26277_3_gram10_run0Rows.map Grid.ofRows
private theorem box26277_3_gram10_run0_eq : (box26277_3_gram8_right.bind (run row26277Orientation.signs 26 0x8043843180b78175875381435341b04184b05470b140843085b780b750b7b175857380435471b54187b084b0b470547073407140)) = box26277_3_gram10_run0 := by decide +kernel

private theorem box26277_3_gram10_run : box26277_3_gram8_right.bind (run row26277Orientation.signs 26 0x8043843180b78175875381435341b04184b05470b140843085b780b750b7b175857380435471b54187b084b0b470547073407140) = box26277_3_gram10_run0 :=
  box26277_3_gram10_run0_eq

def box26277_3_gram10 : Tree 12 := .close 26 0x8043843180b78175875381435341b04184b05470b140843085b780b750b7b175857380435471b54187b084b0b470547073407140
private theorem box26277_3_gram10_checked : box26277_3_gram10.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram8_right = true :=
  Tree.checkToFrom_close_eq box26277_3_gram10_run (by decide +kernel)

def box26277_3_gram8 : Tree 12 := .split 24 0x70b880b7804387b084b070b880b787b0804384b070b880b7804387b084b080b7804387b084b080b780b387b0b340b140 0 7 (51211486785575) box26277_3_gram9 box26277_3_gram10
private theorem box26277_3_gram8_checked : box26277_3_gram8.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram6_right = true :=
  Tree.checkToFrom_split_eq box26277_3_gram8_run box26277_3_gram8_left_eq box26277_3_gram8_right_eq box26277_3_gram9_checked box26277_3_gram10_checked

def box26277_3_gram6 : Tree 12 := .split 2 0x71407130 0 11 (99742138676667) box26277_3_gram7 box26277_3_gram8
private theorem box26277_3_gram6_checked : box26277_3_gram6.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram5_left = true :=
  Tree.checkToFrom_split_eq box26277_3_gram6_run box26277_3_gram6_left_eq box26277_3_gram6_right_eq box26277_3_gram7_checked box26277_3_gram8_checked

private def box26277_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram5_right.bind (run row26277Orientation.signs 11 0xb672b2707140a5b9b27360727032b541504154707640))).map Grid.toRows)
private def box26277_3_gram11_run0 : Option (Grid 12) := box26277_3_gram11_run0Rows.map Grid.ofRows
private theorem box26277_3_gram11_run0_eq : (box26277_3_gram5_right.bind (run row26277Orientation.signs 11 0xb672b2707140a5b9b27360727032b541504154707640)) = box26277_3_gram11_run0 := by decide +kernel

private theorem box26277_3_gram11_run : box26277_3_gram5_right.bind (run row26277Orientation.signs 11 0xb672b2707140a5b9b27360727032b541504154707640) = box26277_3_gram11_run0 :=
  box26277_3_gram11_run0_eq

private def box26277_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram11_run0 0 0 0 11 (99742138676667) false).map Grid.toRows)
private def box26277_3_gram11_left : Option (Grid 12) := box26277_3_gram11_leftRows.map Grid.ofRows
private theorem box26277_3_gram11_left_eq : splitChild? row26277Orientation.signs box26277_3_gram11_run0 0 0 0 11 (99742138676667) false = box26277_3_gram11_left := by decide +kernel

private def box26277_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram11_run0 0 0 0 11 (99742138676667) true).map Grid.toRows)
private def box26277_3_gram11_right : Option (Grid 12) := box26277_3_gram11_rightRows.map Grid.ofRows
private theorem box26277_3_gram11_right_eq : splitChild? row26277Orientation.signs box26277_3_gram11_run0 0 0 0 11 (99742138676667) true = box26277_3_gram11_right := by decide +kernel

private def box26277_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram11_left.bind (run row26277Orientation.signs 7 0x71b571b4b541b410b17571b4b140))).map Grid.toRows)
private def box26277_3_gram12_run0 : Option (Grid 12) := box26277_3_gram12_run0Rows.map Grid.ofRows
private theorem box26277_3_gram12_run0_eq : (box26277_3_gram11_left.bind (run row26277Orientation.signs 7 0x71b571b4b541b410b17571b4b140)) = box26277_3_gram12_run0 := by decide +kernel

private theorem box26277_3_gram12_run : box26277_3_gram11_left.bind (run row26277Orientation.signs 7 0x71b571b4b541b410b17571b4b140) = box26277_3_gram12_run0 :=
  box26277_3_gram12_run0_eq

def box26277_3_gram12 : Tree 12 := .close 7 0x71b571b4b541b410b17571b4b140
private theorem box26277_3_gram12_checked : box26277_3_gram12.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box26277_3_gram12_run (by decide +kernel)

private def box26277_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram11_right.bind (run row26277Orientation.signs 11 0x804386b184b08610b1758073804384b080b3b640b340))).map Grid.toRows)
private def box26277_3_gram13_run0 : Option (Grid 12) := box26277_3_gram13_run0Rows.map Grid.ofRows
private theorem box26277_3_gram13_run0_eq : (box26277_3_gram11_right.bind (run row26277Orientation.signs 11 0x804386b184b08610b1758073804384b080b3b640b340)) = box26277_3_gram13_run0 := by decide +kernel

private theorem box26277_3_gram13_run : box26277_3_gram11_right.bind (run row26277Orientation.signs 11 0x804386b184b08610b1758073804384b080b3b640b340) = box26277_3_gram13_run0 :=
  box26277_3_gram13_run0_eq

private def box26277_3_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram13_run0 0 0 0 7 (106950830984072) false).map Grid.toRows)
private def box26277_3_gram13_left : Option (Grid 12) := box26277_3_gram13_leftRows.map Grid.ofRows
private theorem box26277_3_gram13_left_eq : splitChild? row26277Orientation.signs box26277_3_gram13_run0 0 0 0 7 (106950830984072) false = box26277_3_gram13_left := by decide +kernel

private def box26277_3_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram13_run0 0 0 0 7 (106950830984072) true).map Grid.toRows)
private def box26277_3_gram13_right : Option (Grid 12) := box26277_3_gram13_rightRows.map Grid.ofRows
private theorem box26277_3_gram13_right_eq : splitChild? row26277Orientation.signs box26277_3_gram13_run0 0 0 0 7 (106950830984072) true = box26277_3_gram13_right := by decide +kernel

private def box26277_3_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram13_left.bind (run row26277Orientation.signs 32 0x90a696b5a095908590b460b485739073975387538053a562a06194519051b5415341b0415041b4315431b6406540b130b410541093b853b865a898b785b793b750b7b387918797b5a285a165916561b460b46574b5738573527381736072a15287b186b176b182b1b681b3415341b04150415470b140b410541085b721b750b7b387b1758273817387b0b2703270764073407140))).map Grid.toRows)
private def box26277_3_gram14_run0 : Option (Grid 12) := box26277_3_gram14_run0Rows.map Grid.ofRows
private theorem box26277_3_gram14_run0_eq : (box26277_3_gram13_left.bind (run row26277Orientation.signs 32 0x90a696b5a095908590b460b485739073975387538053a562a06194519051b5415341b0415041b4315431b6406540b130b410541093b853b865a898b785b793b750b7b387918797b5a285a165916561b460b46574b5738573527381736072a15287b186b176b182b1b681b3415341b04150415470b140b410541085b721b750b7b387b1758273817387b0b2703270764073407140)) = box26277_3_gram14_run0 := by decide +kernel

private def box26277_3_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram14_run0.bind (run row26277Orientation.signs 32 0x90a696b5a095908590b460b485739073975387538053a562a06194519051b5415341b0415041b4315431b6406540b130b410541093b853b865a898b785b793b750b7b387918797b5a285a165916561b460b46574))).map Grid.toRows)
private def box26277_3_gram14_run32 : Option (Grid 12) := box26277_3_gram14_run32Rows.map Grid.ofRows
private theorem box26277_3_gram14_run32_eq : (box26277_3_gram14_run0.bind (run row26277Orientation.signs 32 0x90a696b5a095908590b460b485739073975387538053a562a06194519051b5415341b0415041b4315431b6406540b130b410541093b853b865a898b785b793b750b7b387918797b5a285a165916561b460b46574)) = box26277_3_gram14_run32 := by decide +kernel

private def box26277_3_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram14_run32.bind (run row26277Orientation.signs 10 0x90a696b5a095908590b460b48573907397538753))).map Grid.toRows)
private def box26277_3_gram14_run64 : Option (Grid 12) := box26277_3_gram14_run64Rows.map Grid.ofRows
private theorem box26277_3_gram14_run64_eq : (box26277_3_gram14_run32.bind (run row26277Orientation.signs 10 0x90a696b5a095908590b460b48573907397538753)) = box26277_3_gram14_run64 := by decide +kernel

private theorem box26277_3_gram14_run : box26277_3_gram13_left.bind (run row26277Orientation.signs 74 0x90a696b5a095908590b460b485739073975387538053a562a06194519051b5415341b0415041b4315431b6406540b130b410541093b853b865a898b785b793b750b7b387918797b5a285a165916561b460b46574b5738573527381736072a15287b186b176b182b1b681b3415341b04150415470b140b410541085b721b750b7b387b1758273817387b0b2703270764073407140) = box26277_3_gram14_run64 :=
  run_from_eq row26277Orientation.signs 32 42 0x90a696b5a095908590b460b485739073975387538053a562a06194519051b5415341b0415041b4315431b6406540b130b410541093b853b865a898b785b793b750b7b387918797b5a285a165916561b460b46574b5738573527381736072a15287b186b176b182b1b681b3415341b04150415470b140b410541085b721b750b7b387b1758273817387b0b2703270764073407140 box26277_3_gram14_run0_eq (run_from_eq row26277Orientation.signs 32 10 0x90a696b5a095908590b460b485739073975387538053a562a06194519051b5415341b0415041b4315431b6406540b130b410541093b853b865a898b785b793b750b7b387918797b5a285a165916561b460b46574 box26277_3_gram14_run32_eq (box26277_3_gram14_run64_eq))

def box26277_3_gram14 : Tree 12 := .close 74 0x90a696b5a095908590b460b485739073975387538053a562a06194519051b5415341b0415041b4315431b6406540b130b410541093b853b865a898b785b793b750b7b387918797b5a285a165916561b460b46574b5738573527381736072a15287b186b176b182b1b681b3415341b04150415470b140b410541085b721b750b7b387b1758273817387b0b2703270764073407140
private theorem box26277_3_gram14_checked : box26277_3_gram14.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram13_left = true :=
  Tree.checkToFrom_close_eq box26277_3_gram14_run (by decide +kernel)

private def box26277_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram13_right.bind (run row26277Orientation.signs 26 0x613063b8b387b3757364864387b1b681b541534187b084b05470b64076406340b1406310b1758073607270323270764071407320))).map Grid.toRows)
private def box26277_3_gram15_run0 : Option (Grid 12) := box26277_3_gram15_run0Rows.map Grid.ofRows
private theorem box26277_3_gram15_run0_eq : (box26277_3_gram13_right.bind (run row26277Orientation.signs 26 0x613063b8b387b3757364864387b1b681b541534187b084b05470b64076406340b1406310b1758073607270323270764071407320)) = box26277_3_gram15_run0 := by decide +kernel

private theorem box26277_3_gram15_run : box26277_3_gram13_right.bind (run row26277Orientation.signs 26 0x613063b8b387b3757364864387b1b681b541534187b084b05470b64076406340b1406310b1758073607270323270764071407320) = box26277_3_gram15_run0 :=
  box26277_3_gram15_run0_eq

def box26277_3_gram15 : Tree 12 := .close 26 0x613063b8b387b3757364864387b1b681b541534187b084b05470b64076406340b1406310b1758073607270323270764071407320
private theorem box26277_3_gram15_checked : box26277_3_gram15.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram13_right = true :=
  Tree.checkToFrom_close_eq box26277_3_gram15_run (by decide +kernel)

def box26277_3_gram13 : Tree 12 := .split 11 0x804386b184b08610b1758073804384b080b3b640b340 0 7 (106950830984072) box26277_3_gram14 box26277_3_gram15
private theorem box26277_3_gram13_checked : box26277_3_gram13.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram11_right = true :=
  Tree.checkToFrom_split_eq box26277_3_gram13_run box26277_3_gram13_left_eq box26277_3_gram13_right_eq box26277_3_gram14_checked box26277_3_gram15_checked

def box26277_3_gram11 : Tree 12 := .split 11 0xb672b2707140a5b9b27360727032b541504154707640 0 11 (99742138676667) box26277_3_gram12 box26277_3_gram13
private theorem box26277_3_gram11_checked : box26277_3_gram11.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box26277_3_gram11_run box26277_3_gram11_left_eq box26277_3_gram11_right_eq box26277_3_gram12_checked box26277_3_gram13_checked

def box26277_3_gram5 : Tree 12 := .split 3 0xb140b130b340 0 7 (77890455522366) box26277_3_gram6 box26277_3_gram11
private theorem box26277_3_gram5_checked : box26277_3_gram5.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram4_left = true :=
  Tree.checkToFrom_split_eq box26277_3_gram5_run box26277_3_gram5_left_eq box26277_3_gram5_right_eq box26277_3_gram6_checked box26277_3_gram11_checked

private theorem box26277_3_gram16_run : box26277_3_gram4_right.bind (run row26277Orientation.signs 0 0x0) = box26277_3_gram4_right :=
  run_from_zero row26277Orientation.signs 0 box26277_3_gram4_right

private def box26277_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram4_right 0 0 0 7 (77890455522366) false).map Grid.toRows)
private def box26277_3_gram16_left : Option (Grid 12) := box26277_3_gram16_leftRows.map Grid.ofRows
private theorem box26277_3_gram16_left_eq : splitChild? row26277Orientation.signs box26277_3_gram4_right 0 0 0 7 (77890455522366) false = box26277_3_gram16_left := by decide +kernel

private def box26277_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram4_right 0 0 0 7 (77890455522366) true).map Grid.toRows)
private def box26277_3_gram16_right : Option (Grid 12) := box26277_3_gram16_rightRows.map Grid.ofRows
private theorem box26277_3_gram16_right_eq : splitChild? row26277Orientation.signs box26277_3_gram4_right 0 0 0 7 (77890455522366) true = box26277_3_gram16_right := by decide +kernel

private theorem box26277_3_gram17_run : box26277_3_gram16_left.bind (run row26277Orientation.signs 0 0x0) = box26277_3_gram16_left :=
  run_from_zero row26277Orientation.signs 0 box26277_3_gram16_left

private def box26277_3_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram16_left 0 0 0 11 (170091130736385) false).map Grid.toRows)
private def box26277_3_gram17_left : Option (Grid 12) := box26277_3_gram17_leftRows.map Grid.ofRows
private theorem box26277_3_gram17_left_eq : splitChild? row26277Orientation.signs box26277_3_gram16_left 0 0 0 11 (170091130736385) false = box26277_3_gram17_left := by decide +kernel

private def box26277_3_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram16_left 0 0 0 11 (170091130736385) true).map Grid.toRows)
private def box26277_3_gram17_right : Option (Grid 12) := box26277_3_gram17_rightRows.map Grid.ofRows
private theorem box26277_3_gram17_right_eq : splitChild? row26277Orientation.signs box26277_3_gram16_left 0 0 0 11 (170091130736385) true = box26277_3_gram17_right := by decide +kernel

private def box26277_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram17_left.bind (run row26277Orientation.signs 32 0x70b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b080b787b080b7804387b084b080b787b080b7804387b080b7847387b073b880b787b380b3b34084b1b341b140b130))).map Grid.toRows)
private def box26277_3_gram18_run0 : Option (Grid 12) := box26277_3_gram18_run0Rows.map Grid.ofRows
private theorem box26277_3_gram18_run0_eq : (box26277_3_gram17_left.bind (run row26277Orientation.signs 32 0x70b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b080b787b080b7804387b084b080b787b080b7804387b080b7847387b073b880b787b380b3b34084b1b341b140b130)) = box26277_3_gram18_run0 := by decide +kernel

private def box26277_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram18_run0.bind (run row26277Orientation.signs 11 0x70b880b7804387b084b070b880b7804387b084b070b8))).map Grid.toRows)
private def box26277_3_gram18_run32 : Option (Grid 12) := box26277_3_gram18_run32Rows.map Grid.ofRows
private theorem box26277_3_gram18_run32_eq : (box26277_3_gram18_run0.bind (run row26277Orientation.signs 11 0x70b880b7804387b084b070b880b7804387b084b070b8)) = box26277_3_gram18_run32 := by decide +kernel

private theorem box26277_3_gram18_run : box26277_3_gram17_left.bind (run row26277Orientation.signs 43 0x70b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b080b787b080b7804387b084b080b787b080b7804387b080b7847387b073b880b787b380b3b34084b1b341b140b130) = box26277_3_gram18_run32 :=
  run_from_eq row26277Orientation.signs 32 11 0x70b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b080b787b080b7804387b084b080b787b080b7804387b080b7847387b073b880b787b380b3b34084b1b341b140b130 box26277_3_gram18_run0_eq (box26277_3_gram18_run32_eq)

private def box26277_3_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram18_run32 0 0 0 7 (51213762804584) false).map Grid.toRows)
private def box26277_3_gram18_left : Option (Grid 12) := box26277_3_gram18_leftRows.map Grid.ofRows
private theorem box26277_3_gram18_left_eq : splitChild? row26277Orientation.signs box26277_3_gram18_run32 0 0 0 7 (51213762804584) false = box26277_3_gram18_left := by decide +kernel

private def box26277_3_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram18_run32 0 0 0 7 (51213762804584) true).map Grid.toRows)
private def box26277_3_gram18_right : Option (Grid 12) := box26277_3_gram18_rightRows.map Grid.ofRows
private theorem box26277_3_gram18_right_eq : splitChild? row26277Orientation.signs box26277_3_gram18_run32 0 0 0 7 (51213762804584) true = box26277_3_gram18_right := by decide +kernel

private def box26277_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram18_left.bind (run row26277Orientation.signs 7 0x70b880b7804387b084b0b4708730))).map Grid.toRows)
private def box26277_3_gram19_run0 : Option (Grid 12) := box26277_3_gram19_run0Rows.map Grid.ofRows
private theorem box26277_3_gram19_run0_eq : (box26277_3_gram18_left.bind (run row26277Orientation.signs 7 0x70b880b7804387b084b0b4708730)) = box26277_3_gram19_run0 := by decide +kernel

private theorem box26277_3_gram19_run : box26277_3_gram18_left.bind (run row26277Orientation.signs 7 0x70b880b7804387b084b0b4708730) = box26277_3_gram19_run0 :=
  box26277_3_gram19_run0_eq

def box26277_3_gram19 : Tree 12 := .close 7 0x70b880b7804387b084b0b4708730
private theorem box26277_3_gram19_checked : box26277_3_gram19.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram18_left = true :=
  Tree.checkToFrom_close_eq box26277_3_gram19_run (by decide +kernel)

private def box26277_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram18_right.bind (run row26277Orientation.signs 9 0x80b787b08740843080b7804387b084b0b470))).map Grid.toRows)
private def box26277_3_gram20_run0 : Option (Grid 12) := box26277_3_gram20_run0Rows.map Grid.ofRows
private theorem box26277_3_gram20_run0_eq : (box26277_3_gram18_right.bind (run row26277Orientation.signs 9 0x80b787b08740843080b7804387b084b0b470)) = box26277_3_gram20_run0 := by decide +kernel

private theorem box26277_3_gram20_run : box26277_3_gram18_right.bind (run row26277Orientation.signs 9 0x80b787b08740843080b7804387b084b0b470) = box26277_3_gram20_run0 :=
  box26277_3_gram20_run0_eq

def box26277_3_gram20 : Tree 12 := .close 9 0x80b787b08740843080b7804387b084b0b470
private theorem box26277_3_gram20_checked : box26277_3_gram20.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram18_right = true :=
  Tree.checkToFrom_close_eq box26277_3_gram20_run (by decide +kernel)

def box26277_3_gram18 : Tree 12 := .split 43 0x70b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b080b787b080b7804387b084b080b787b080b7804387b080b7847387b073b880b787b380b3b34084b1b341b140b130 0 7 (51213762804584) box26277_3_gram19 box26277_3_gram20
private theorem box26277_3_gram18_checked : box26277_3_gram18.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram17_left = true :=
  Tree.checkToFrom_split_eq box26277_3_gram18_run box26277_3_gram18_left_eq box26277_3_gram18_right_eq box26277_3_gram19_checked box26277_3_gram20_checked

private def box26277_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram17_right.bind (run row26277Orientation.signs 13 0x80b787b3704382b073b880b7b340b341b140b130b270b340b320))).map Grid.toRows)
private def box26277_3_gram21_run0 : Option (Grid 12) := box26277_3_gram21_run0Rows.map Grid.ofRows
private theorem box26277_3_gram21_run0_eq : (box26277_3_gram17_right.bind (run row26277Orientation.signs 13 0x80b787b3704382b073b880b7b340b341b140b130b270b340b320)) = box26277_3_gram21_run0 := by decide +kernel

private theorem box26277_3_gram21_run : box26277_3_gram17_right.bind (run row26277Orientation.signs 13 0x80b787b3704382b073b880b7b340b341b140b130b270b340b320) = box26277_3_gram21_run0 :=
  box26277_3_gram21_run0_eq

private def box26277_3_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram21_run0 0 0 0 7 (50153321465049) false).map Grid.toRows)
private def box26277_3_gram21_left : Option (Grid 12) := box26277_3_gram21_leftRows.map Grid.ofRows
private theorem box26277_3_gram21_left_eq : splitChild? row26277Orientation.signs box26277_3_gram21_run0 0 0 0 7 (50153321465049) false = box26277_3_gram21_left := by decide +kernel

private def box26277_3_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram21_run0 0 0 0 7 (50153321465049) true).map Grid.toRows)
private def box26277_3_gram21_right : Option (Grid 12) := box26277_3_gram21_rightRows.map Grid.ofRows
private theorem box26277_3_gram21_right_eq : splitChild? row26277Orientation.signs box26277_3_gram21_run0 0 0 0 7 (50153321465049) true = box26277_3_gram21_right := by decide +kernel

private def box26277_3_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram21_left.bind (run row26277Orientation.signs 7 0x82b782b1b2702170714087307130))).map Grid.toRows)
private def box26277_3_gram22_run0 : Option (Grid 12) := box26277_3_gram22_run0Rows.map Grid.ofRows
private theorem box26277_3_gram22_run0_eq : (box26277_3_gram21_left.bind (run row26277Orientation.signs 7 0x82b782b1b2702170714087307130)) = box26277_3_gram22_run0 := by decide +kernel

private theorem box26277_3_gram22_run : box26277_3_gram21_left.bind (run row26277Orientation.signs 7 0x82b782b1b2702170714087307130) = box26277_3_gram22_run0 :=
  box26277_3_gram22_run0_eq

def box26277_3_gram22 : Tree 12 := .close 7 0x82b782b1b2702170714087307130
private theorem box26277_3_gram22_checked : box26277_3_gram22.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram21_left = true :=
  Tree.checkToFrom_close_eq box26277_3_gram22_run (by decide +kernel)

private def box26277_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram21_right.bind (run row26277Orientation.signs 20 0x73b8873282b1826121744270425353415473527386b1534182b7b67254717621b270327071407130))).map Grid.toRows)
private def box26277_3_gram23_run0 : Option (Grid 12) := box26277_3_gram23_run0Rows.map Grid.ofRows
private theorem box26277_3_gram23_run0_eq : (box26277_3_gram21_right.bind (run row26277Orientation.signs 20 0x73b8873282b1826121744270425353415473527386b1534182b7b67254717621b270327071407130)) = box26277_3_gram23_run0 := by decide +kernel

private theorem box26277_3_gram23_run : box26277_3_gram21_right.bind (run row26277Orientation.signs 20 0x73b8873282b1826121744270425353415473527386b1534182b7b67254717621b270327071407130) = box26277_3_gram23_run0 :=
  box26277_3_gram23_run0_eq

def box26277_3_gram23 : Tree 12 := .close 20 0x73b8873282b1826121744270425353415473527386b1534182b7b67254717621b270327071407130
private theorem box26277_3_gram23_checked : box26277_3_gram23.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram21_right = true :=
  Tree.checkToFrom_close_eq box26277_3_gram23_run (by decide +kernel)

def box26277_3_gram21 : Tree 12 := .split 13 0x80b787b3704382b073b880b7b340b341b140b130b270b340b320 0 7 (50153321465049) box26277_3_gram22 box26277_3_gram23
private theorem box26277_3_gram21_checked : box26277_3_gram21.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram17_right = true :=
  Tree.checkToFrom_split_eq box26277_3_gram21_run box26277_3_gram21_left_eq box26277_3_gram21_right_eq box26277_3_gram22_checked box26277_3_gram23_checked

def box26277_3_gram17 : Tree 12 := .split 0 0x0 0 11 (170091130736385) box26277_3_gram18 box26277_3_gram21
private theorem box26277_3_gram17_checked : box26277_3_gram17.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram16_left = true :=
  Tree.checkToFrom_split_eq box26277_3_gram17_run box26277_3_gram17_left_eq box26277_3_gram17_right_eq box26277_3_gram18_checked box26277_3_gram21_checked

private def box26277_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram16_right.bind (run row26277Orientation.signs 4 0x6072504154707640))).map Grid.toRows)
private def box26277_3_gram24_run0 : Option (Grid 12) := box26277_3_gram24_run0Rows.map Grid.ofRows
private theorem box26277_3_gram24_run0_eq : (box26277_3_gram16_right.bind (run row26277Orientation.signs 4 0x6072504154707640)) = box26277_3_gram24_run0 := by decide +kernel

private theorem box26277_3_gram24_run : box26277_3_gram16_right.bind (run row26277Orientation.signs 4 0x6072504154707640) = box26277_3_gram24_run0 :=
  box26277_3_gram24_run0_eq

private def box26277_3_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram24_run0 0 0 0 11 (170091130736385) false).map Grid.toRows)
private def box26277_3_gram24_left : Option (Grid 12) := box26277_3_gram24_leftRows.map Grid.ofRows
private theorem box26277_3_gram24_left_eq : splitChild? row26277Orientation.signs box26277_3_gram24_run0 0 0 0 11 (170091130736385) false = box26277_3_gram24_left := by decide +kernel

private def box26277_3_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram24_run0 0 0 0 11 (170091130736385) true).map Grid.toRows)
private def box26277_3_gram24_right : Option (Grid 12) := box26277_3_gram24_rightRows.map Grid.ofRows
private theorem box26277_3_gram24_right_eq : splitChild? row26277Orientation.signs box26277_3_gram24_run0 0 0 0 11 (170091130736385) true = box26277_3_gram24_right := by decide +kernel

private def box26277_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram24_left.bind (run row26277Orientation.signs 15 0x703287b032708073b6727032327073b880b3b273b340b541b341b140b130))).map Grid.toRows)
private def box26277_3_gram25_run0 : Option (Grid 12) := box26277_3_gram25_run0Rows.map Grid.ofRows
private theorem box26277_3_gram25_run0_eq : (box26277_3_gram24_left.bind (run row26277Orientation.signs 15 0x703287b032708073b6727032327073b880b3b273b340b541b341b140b130)) = box26277_3_gram25_run0 := by decide +kernel

private theorem box26277_3_gram25_run : box26277_3_gram24_left.bind (run row26277Orientation.signs 15 0x703287b032708073b6727032327073b880b3b273b340b541b341b140b130) = box26277_3_gram25_run0 :=
  box26277_3_gram25_run0_eq

private def box26277_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram25_run0 0 0 0 7 (106744792294543) false).map Grid.toRows)
private def box26277_3_gram25_left : Option (Grid 12) := box26277_3_gram25_leftRows.map Grid.ofRows
private theorem box26277_3_gram25_left_eq : splitChild? row26277Orientation.signs box26277_3_gram25_run0 0 0 0 7 (106744792294543) false = box26277_3_gram25_left := by decide +kernel

private def box26277_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram25_run0 0 0 0 7 (106744792294543) true).map Grid.toRows)
private def box26277_3_gram25_right : Option (Grid 12) := box26277_3_gram25_rightRows.map Grid.ofRows
private theorem box26277_3_gram25_right_eq : splitChild? row26277Orientation.signs box26277_3_gram25_run0 0 0 0 7 (106744792294543) true = box26277_3_gram25_right := by decide +kernel

private def box26277_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram25_left.bind (run row26277Orientation.signs 32 0xb9759753935093b893b790b7b387908790759873975387b1b13093b893b79871b387918797b5b5738073814387b184b1b5418430b13080b7b3878073814387b184b18430b13080b7b3878073814387b184b18430b13080b7b38791658173807387b165212140b130b38787b15341504142704250b1756574527354713270764073407140))).map Grid.toRows)
private def box26277_3_gram26_run0 : Option (Grid 12) := box26277_3_gram26_run0Rows.map Grid.ofRows
private theorem box26277_3_gram26_run0_eq : (box26277_3_gram25_left.bind (run row26277Orientation.signs 32 0xb9759753935093b893b790b7b387908790759873975387b1b13093b893b79871b387918797b5b5738073814387b184b1b5418430b13080b7b3878073814387b184b18430b13080b7b3878073814387b184b18430b13080b7b38791658173807387b165212140b130b38787b15341504142704250b1756574527354713270764073407140)) = box26277_3_gram26_run0 := by decide +kernel

private def box26277_3_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram26_run0.bind (run row26277Orientation.signs 32 0xb9759753935093b893b790b7b387908790759873975387b1b13093b893b79871b387918797b5b5738073814387b184b1b5418430b13080b7b3878073814387b184b18430))).map Grid.toRows)
private def box26277_3_gram26_run32 : Option (Grid 12) := box26277_3_gram26_run32Rows.map Grid.ofRows
private theorem box26277_3_gram26_run32_eq : (box26277_3_gram26_run0.bind (run row26277Orientation.signs 32 0xb9759753935093b893b790b7b387908790759873975387b1b13093b893b79871b387918797b5b5738073814387b184b1b5418430b13080b7b3878073814387b184b18430)) = box26277_3_gram26_run32 := by decide +kernel

private def box26277_3_gram26_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram26_run32.bind (run row26277Orientation.signs 2 0xb9759753))).map Grid.toRows)
private def box26277_3_gram26_run64 : Option (Grid 12) := box26277_3_gram26_run64Rows.map Grid.ofRows
private theorem box26277_3_gram26_run64_eq : (box26277_3_gram26_run32.bind (run row26277Orientation.signs 2 0xb9759753)) = box26277_3_gram26_run64 := by decide +kernel

private theorem box26277_3_gram26_run : box26277_3_gram25_left.bind (run row26277Orientation.signs 66 0xb9759753935093b893b790b7b387908790759873975387b1b13093b893b79871b387918797b5b5738073814387b184b1b5418430b13080b7b3878073814387b184b18430b13080b7b3878073814387b184b18430b13080b7b38791658173807387b165212140b130b38787b15341504142704250b1756574527354713270764073407140) = box26277_3_gram26_run64 :=
  run_from_eq row26277Orientation.signs 32 34 0xb9759753935093b893b790b7b387908790759873975387b1b13093b893b79871b387918797b5b5738073814387b184b1b5418430b13080b7b3878073814387b184b18430b13080b7b3878073814387b184b18430b13080b7b38791658173807387b165212140b130b38787b15341504142704250b1756574527354713270764073407140 box26277_3_gram26_run0_eq (run_from_eq row26277Orientation.signs 32 2 0xb9759753935093b893b790b7b387908790759873975387b1b13093b893b79871b387918797b5b5738073814387b184b1b5418430b13080b7b3878073814387b184b18430 box26277_3_gram26_run32_eq (box26277_3_gram26_run64_eq))

def box26277_3_gram26 : Tree 12 := .close 66 0xb9759753935093b893b790b7b387908790759873975387b1b13093b893b79871b387918797b5b5738073814387b184b1b5418430b13080b7b3878073814387b184b18430b13080b7b3878073814387b184b18430b13080b7b38791658173807387b165212140b130b38787b15341504142704250b1756574527354713270764073407140
private theorem box26277_3_gram26_checked : box26277_3_gram26.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box26277_3_gram26_run (by decide +kernel)

private def box26277_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram25_right.bind (run row26277Orientation.signs 32 0x61a9918798a6a18697b5a1659165b5738173a14387b196b186b1b6819871b640654071406140b130b387a486a38697b5b17591657364817384636072b532703287b186b1b68186b084b0b2703250b640764065407340634071406140b1306310a5b9b387657452738173807371536072703287b1b541504154703270764073407140))).map Grid.toRows)
private def box26277_3_gram27_run0 : Option (Grid 12) := box26277_3_gram27_run0Rows.map Grid.ofRows
private theorem box26277_3_gram27_run0_eq : (box26277_3_gram25_right.bind (run row26277Orientation.signs 32 0x61a9918798a6a18697b5a1659165b5738173a14387b196b186b1b6819871b640654071406140b130b387a486a38697b5b17591657364817384636072b532703287b186b1b68186b084b0b2703250b640764065407340634071406140b1306310a5b9b387657452738173807371536072703287b1b541504154703270764073407140)) = box26277_3_gram27_run0 := by decide +kernel

private def box26277_3_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram27_run0.bind (run row26277Orientation.signs 32 0x61a9918798a6a18697b5a1659165b5738173a14387b196b186b1b6819871b640654071406140b130b387a486a38697b5b17591657364817384636072b532703287b1))).map Grid.toRows)
private def box26277_3_gram27_run32 : Option (Grid 12) := box26277_3_gram27_run32Rows.map Grid.ofRows
private theorem box26277_3_gram27_run32_eq : (box26277_3_gram27_run0.bind (run row26277Orientation.signs 32 0x61a9918798a6a18697b5a1659165b5738173a14387b196b186b1b6819871b640654071406140b130b387a486a38697b5b17591657364817384636072b532703287b1)) = box26277_3_gram27_run32 := by decide +kernel

private def box26277_3_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram27_run32.bind (run row26277Orientation.signs 1 0x61a9))).map Grid.toRows)
private def box26277_3_gram27_run64 : Option (Grid 12) := box26277_3_gram27_run64Rows.map Grid.ofRows
private theorem box26277_3_gram27_run64_eq : (box26277_3_gram27_run32.bind (run row26277Orientation.signs 1 0x61a9)) = box26277_3_gram27_run64 := by decide +kernel

private theorem box26277_3_gram27_run : box26277_3_gram25_right.bind (run row26277Orientation.signs 65 0x61a9918798a6a18697b5a1659165b5738173a14387b196b186b1b6819871b640654071406140b130b387a486a38697b5b17591657364817384636072b532703287b186b1b68186b084b0b2703250b640764065407340634071406140b1306310a5b9b387657452738173807371536072703287b1b541504154703270764073407140) = box26277_3_gram27_run64 :=
  run_from_eq row26277Orientation.signs 32 33 0x61a9918798a6a18697b5a1659165b5738173a14387b196b186b1b6819871b640654071406140b130b387a486a38697b5b17591657364817384636072b532703287b186b1b68186b084b0b2703250b640764065407340634071406140b1306310a5b9b387657452738173807371536072703287b1b541504154703270764073407140 box26277_3_gram27_run0_eq (run_from_eq row26277Orientation.signs 32 1 0x61a9918798a6a18697b5a1659165b5738173a14387b196b186b1b6819871b640654071406140b130b387a486a38697b5b17591657364817384636072b532703287b1 box26277_3_gram27_run32_eq (box26277_3_gram27_run64_eq))

def box26277_3_gram27 : Tree 12 := .close 65 0x61a9918798a6a18697b5a1659165b5738173a14387b196b186b1b6819871b640654071406140b130b387a486a38697b5b17591657364817384636072b532703287b186b1b68186b084b0b2703250b640764065407340634071406140b1306310a5b9b387657452738173807371536072703287b1b541504154703270764073407140
private theorem box26277_3_gram27_checked : box26277_3_gram27.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box26277_3_gram27_run (by decide +kernel)

def box26277_3_gram25 : Tree 12 := .split 15 0x703287b032708073b6727032327073b880b3b273b340b541b341b140b130 0 7 (106744792294543) box26277_3_gram26 box26277_3_gram27
private theorem box26277_3_gram25_checked : box26277_3_gram25.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram24_left = true :=
  Tree.checkToFrom_split_eq box26277_3_gram25_run box26277_3_gram25_left_eq box26277_3_gram25_right_eq box26277_3_gram26_checked box26277_3_gram27_checked

private def box26277_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram24_right.bind (run row26277Orientation.signs 8 0x70323270b340b341b140b130b340b320))).map Grid.toRows)
private def box26277_3_gram28_run0 : Option (Grid 12) := box26277_3_gram28_run0Rows.map Grid.ofRows
private theorem box26277_3_gram28_run0_eq : (box26277_3_gram24_right.bind (run row26277Orientation.signs 8 0x70323270b340b341b140b130b340b320)) = box26277_3_gram28_run0 := by decide +kernel

private theorem box26277_3_gram28_run : box26277_3_gram24_right.bind (run row26277Orientation.signs 8 0x70323270b340b341b140b130b340b320) = box26277_3_gram28_run0 :=
  box26277_3_gram28_run0_eq

private def box26277_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram28_run0 0 0 0 7 (106585466738564) false).map Grid.toRows)
private def box26277_3_gram28_left : Option (Grid 12) := box26277_3_gram28_leftRows.map Grid.ofRows
private theorem box26277_3_gram28_left_eq : splitChild? row26277Orientation.signs box26277_3_gram28_run0 0 0 0 7 (106585466738564) false = box26277_3_gram28_left := by decide +kernel

private def box26277_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram28_run0 0 0 0 7 (106585466738564) true).map Grid.toRows)
private def box26277_3_gram28_right : Option (Grid 12) := box26277_3_gram28_rightRows.map Grid.ofRows
private theorem box26277_3_gram28_right_eq : splitChild? row26277Orientation.signs box26277_3_gram28_run0 0 0 0 7 (106585466738564) true = box26277_3_gram28_right := by decide +kernel

private def box26277_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram28_left.bind (run row26277Orientation.signs 4 0x80b787b373407140))).map Grid.toRows)
private def box26277_3_gram29_run0 : Option (Grid 12) := box26277_3_gram29_run0Rows.map Grid.ofRows
private theorem box26277_3_gram29_run0_eq : (box26277_3_gram28_left.bind (run row26277Orientation.signs 4 0x80b787b373407140)) = box26277_3_gram29_run0 := by decide +kernel

private theorem box26277_3_gram29_run : box26277_3_gram28_left.bind (run row26277Orientation.signs 4 0x80b787b373407140) = box26277_3_gram29_run0 :=
  box26277_3_gram29_run0_eq

private def box26277_3_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram29_run0 0 0 0 11 (187678378751315) false).map Grid.toRows)
private def box26277_3_gram29_left : Option (Grid 12) := box26277_3_gram29_leftRows.map Grid.ofRows
private theorem box26277_3_gram29_left_eq : splitChild? row26277Orientation.signs box26277_3_gram29_run0 0 0 0 11 (187678378751315) false = box26277_3_gram29_left := by decide +kernel

private def box26277_3_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_3_gram29_run0 0 0 0 11 (187678378751315) true).map Grid.toRows)
private def box26277_3_gram29_right : Option (Grid 12) := box26277_3_gram29_rightRows.map Grid.ofRows
private theorem box26277_3_gram29_right_eq : splitChild? row26277Orientation.signs box26277_3_gram29_run0 0 0 0 11 (187678378751315) true = box26277_3_gram29_right := by decide +kernel

private def box26277_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram29_left.bind (run row26277Orientation.signs 16 0xb28787b3827387b132708730b13073b882b780b7b38787b187b0b270b340b140))).map Grid.toRows)
private def box26277_3_gram30_run0 : Option (Grid 12) := box26277_3_gram30_run0Rows.map Grid.ofRows
private theorem box26277_3_gram30_run0_eq : (box26277_3_gram29_left.bind (run row26277Orientation.signs 16 0xb28787b3827387b132708730b13073b882b780b7b38787b187b0b270b340b140)) = box26277_3_gram30_run0 := by decide +kernel

private theorem box26277_3_gram30_run : box26277_3_gram29_left.bind (run row26277Orientation.signs 16 0xb28787b3827387b132708730b13073b882b780b7b38787b187b0b270b340b140) = box26277_3_gram30_run0 :=
  box26277_3_gram30_run0_eq

def box26277_3_gram30 : Tree 12 := .close 16 0xb28787b3827387b132708730b13073b882b780b7b38787b187b0b270b340b140
private theorem box26277_3_gram30_checked : box26277_3_gram30.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram29_left = true :=
  Tree.checkToFrom_close_eq box26277_3_gram30_run (by decide +kernel)

private def box26277_3_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram29_right.bind (run row26277Orientation.signs 10 0x30b880b787b3b370873073b880b787b380b3b340))).map Grid.toRows)
private def box26277_3_gram31_run0 : Option (Grid 12) := box26277_3_gram31_run0Rows.map Grid.ofRows
private theorem box26277_3_gram31_run0_eq : (box26277_3_gram29_right.bind (run row26277Orientation.signs 10 0x30b880b787b3b370873073b880b787b380b3b340)) = box26277_3_gram31_run0 := by decide +kernel

private theorem box26277_3_gram31_run : box26277_3_gram29_right.bind (run row26277Orientation.signs 10 0x30b880b787b3b370873073b880b787b380b3b340) = box26277_3_gram31_run0 :=
  box26277_3_gram31_run0_eq

def box26277_3_gram31 : Tree 12 := .close 10 0x30b880b787b3b370873073b880b787b380b3b340
private theorem box26277_3_gram31_checked : box26277_3_gram31.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram29_right = true :=
  Tree.checkToFrom_close_eq box26277_3_gram31_run (by decide +kernel)

def box26277_3_gram29 : Tree 12 := .split 4 0x80b787b373407140 0 11 (187678378751315) box26277_3_gram30 box26277_3_gram31
private theorem box26277_3_gram29_checked : box26277_3_gram29.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram28_left = true :=
  Tree.checkToFrom_split_eq box26277_3_gram29_run box26277_3_gram29_left_eq box26277_3_gram29_right_eq box26277_3_gram30_checked box26277_3_gram31_checked

private def box26277_3_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram28_right.bind (run row26277Orientation.signs 32 0x8053538285b99873975387b1987193717140b13093b893b782b780b7b387918797b5b57352738173b532703287b198713250b230b130b387b287736482735273817387b176407140b130b387703287b13250916573645273873282b18261764065406340714061402130736421736072703286b13250b6407640634065747153b672607270326371534150415470b270327076407140))).map Grid.toRows)
private def box26277_3_gram32_run0 : Option (Grid 12) := box26277_3_gram32_run0Rows.map Grid.ofRows
private theorem box26277_3_gram32_run0_eq : (box26277_3_gram28_right.bind (run row26277Orientation.signs 32 0x8053538285b99873975387b1987193717140b13093b893b782b780b7b387918797b5b57352738173b532703287b198713250b230b130b387b287736482735273817387b176407140b130b387703287b13250916573645273873282b18261764065406340714061402130736421736072703286b13250b6407640634065747153b672607270326371534150415470b270327076407140)) = box26277_3_gram32_run0 := by decide +kernel

private def box26277_3_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram32_run0.bind (run row26277Orientation.signs 32 0x8053538285b99873975387b1987193717140b13093b893b782b780b7b387918797b5b57352738173b532703287b198713250b230b130b387b287736482735273817387b176407140b130b387703287b1325091657364))).map Grid.toRows)
private def box26277_3_gram32_run32 : Option (Grid 12) := box26277_3_gram32_run32Rows.map Grid.ofRows
private theorem box26277_3_gram32_run32_eq : (box26277_3_gram32_run0.bind (run row26277Orientation.signs 32 0x8053538285b99873975387b1987193717140b13093b893b782b780b7b387918797b5b57352738173b532703287b198713250b230b130b387b287736482735273817387b176407140b130b387703287b1325091657364)) = box26277_3_gram32_run32 := by decide +kernel

private def box26277_3_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_3_gram32_run32.bind (run row26277Orientation.signs 11 0x8053538285b99873975387b1987193717140b13093b8))).map Grid.toRows)
private def box26277_3_gram32_run64 : Option (Grid 12) := box26277_3_gram32_run64Rows.map Grid.ofRows
private theorem box26277_3_gram32_run64_eq : (box26277_3_gram32_run32.bind (run row26277Orientation.signs 11 0x8053538285b99873975387b1987193717140b13093b8)) = box26277_3_gram32_run64 := by decide +kernel

private theorem box26277_3_gram32_run : box26277_3_gram28_right.bind (run row26277Orientation.signs 75 0x8053538285b99873975387b1987193717140b13093b893b782b780b7b387918797b5b57352738173b532703287b198713250b230b130b387b287736482735273817387b176407140b130b387703287b13250916573645273873282b18261764065406340714061402130736421736072703286b13250b6407640634065747153b672607270326371534150415470b270327076407140) = box26277_3_gram32_run64 :=
  run_from_eq row26277Orientation.signs 32 43 0x8053538285b99873975387b1987193717140b13093b893b782b780b7b387918797b5b57352738173b532703287b198713250b230b130b387b287736482735273817387b176407140b130b387703287b13250916573645273873282b18261764065406340714061402130736421736072703286b13250b6407640634065747153b672607270326371534150415470b270327076407140 box26277_3_gram32_run0_eq (run_from_eq row26277Orientation.signs 32 11 0x8053538285b99873975387b1987193717140b13093b893b782b780b7b387918797b5b57352738173b532703287b198713250b230b130b387b287736482735273817387b176407140b130b387703287b1325091657364 box26277_3_gram32_run32_eq (box26277_3_gram32_run64_eq))

def box26277_3_gram32 : Tree 12 := .close 75 0x8053538285b99873975387b1987193717140b13093b893b782b780b7b387918797b5b57352738173b532703287b198713250b230b130b387b287736482735273817387b176407140b130b387703287b13250916573645273873282b18261764065406340714061402130736421736072703286b13250b6407640634065747153b672607270326371534150415470b270327076407140
private theorem box26277_3_gram32_checked : box26277_3_gram32.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box26277_3_gram32_run (by decide +kernel)

def box26277_3_gram28 : Tree 12 := .split 8 0x70323270b340b341b140b130b340b320 0 7 (106585466738564) box26277_3_gram29 box26277_3_gram32
private theorem box26277_3_gram28_checked : box26277_3_gram28.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram24_right = true :=
  Tree.checkToFrom_split_eq box26277_3_gram28_run box26277_3_gram28_left_eq box26277_3_gram28_right_eq box26277_3_gram29_checked box26277_3_gram32_checked

def box26277_3_gram24 : Tree 12 := .split 4 0x6072504154707640 0 11 (170091130736385) box26277_3_gram25 box26277_3_gram28
private theorem box26277_3_gram24_checked : box26277_3_gram24.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram16_right = true :=
  Tree.checkToFrom_split_eq box26277_3_gram24_run box26277_3_gram24_left_eq box26277_3_gram24_right_eq box26277_3_gram25_checked box26277_3_gram28_checked

def box26277_3_gram16 : Tree 12 := .split 0 0x0 0 7 (77890455522366) box26277_3_gram17 box26277_3_gram24
private theorem box26277_3_gram16_checked : box26277_3_gram16.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram4_right = true :=
  Tree.checkToFrom_split_eq box26277_3_gram16_run box26277_3_gram16_left_eq box26277_3_gram16_right_eq box26277_3_gram17_checked box26277_3_gram24_checked

def box26277_3_gram4 : Tree 12 := .split 0 0x0 0 11 (134916634706526) box26277_3_gram5 box26277_3_gram16
private theorem box26277_3_gram4_checked : box26277_3_gram4.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box26277_3_gram4_run box26277_3_gram4_left_eq box26277_3_gram4_right_eq box26277_3_gram5_checked box26277_3_gram16_checked

def box26277_3_gram0 : Tree 12 := .split 5 0x54737153853150212150 0 11 (64567642646808) box26277_3_gram1 box26277_3_gram4
private theorem box26277_3_gram0_checked : box26277_3_gram0.checkToFrom row26277Orientation.signs (fun _ => false) box26277_3_start = true :=
  Tree.checkToFrom_split_eq box26277_3_gram0_run box26277_3_gram0_left_eq box26277_3_gram0_right_eq box26277_3_gram1_checked box26277_3_gram4_checked

def box26277_3 : CoherenceTree 12 := .box box26277_3_gram0

theorem box26277_3_checked : box26277_3.withAngles row26277Pattern row26277Orientation.signs row26277Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26277Pattern) (s := row26277Orientation.signs) (cuts := row26277Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box26277_3_gram0)
    box26277_3_start_eq box26277_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
