module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26277 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26277_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26277Pattern row26277Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box26277_0_start : Option (Grid 12) := box26277_0_startRows.map Grid.ofRows
private theorem box26277_0_start_eq : (some (angleStart row26277Pattern row26277Cuts (203787883138514, 204157319045446))) = box26277_0_start := by decide +kernel

private def box26277_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_start.bind (run row26277Orientation.signs 4 0x5473715385315021))).map Grid.toRows)
private def box26277_0_gram0_run0 : Option (Grid 12) := box26277_0_gram0_run0Rows.map Grid.ofRows
private theorem box26277_0_gram0_run0_eq : (box26277_0_start.bind (run row26277Orientation.signs 4 0x5473715385315021)) = box26277_0_gram0_run0 := by decide +kernel

private theorem box26277_0_gram0_run : box26277_0_start.bind (run row26277Orientation.signs 4 0x5473715385315021) = box26277_0_gram0_run0 :=
  box26277_0_gram0_run0_eq

private def box26277_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_0_gram0_run0 0 0 0 11 (59980391618217) false).map Grid.toRows)
private def box26277_0_gram0_left : Option (Grid 12) := box26277_0_gram0_leftRows.map Grid.ofRows
private theorem box26277_0_gram0_left_eq : splitChild? row26277Orientation.signs box26277_0_gram0_run0 0 0 0 11 (59980391618217) false = box26277_0_gram0_left := by decide +kernel

private def box26277_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_0_gram0_run0 0 0 0 11 (59980391618217) true).map Grid.toRows)
private def box26277_0_gram0_right : Option (Grid 12) := box26277_0_gram0_rightRows.map Grid.ofRows
private theorem box26277_0_gram0_right_eq : splitChild? row26277Orientation.signs box26277_0_gram0_run0 0 0 0 11 (59980391618217) true = box26277_0_gram0_right := by decide +kernel

private def box26277_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram0_left.bind (run row26277Orientation.signs 11 0xb043b375b540b043b375b540b043b375b540b04370b4))).map Grid.toRows)
private def box26277_0_gram1_run0 : Option (Grid 12) := box26277_0_gram1_run0Rows.map Grid.ofRows
private theorem box26277_0_gram1_run0_eq : (box26277_0_gram0_left.bind (run row26277Orientation.signs 11 0xb043b375b540b043b375b540b043b375b540b04370b4)) = box26277_0_gram1_run0 := by decide +kernel

private theorem box26277_0_gram1_run : box26277_0_gram0_left.bind (run row26277Orientation.signs 11 0xb043b375b540b043b375b540b043b375b540b04370b4) = box26277_0_gram1_run0 :=
  box26277_0_gram1_run0_eq

private def box26277_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_0_gram1_run0 0 0 0 7 (68386398444934) false).map Grid.toRows)
private def box26277_0_gram1_left : Option (Grid 12) := box26277_0_gram1_leftRows.map Grid.ofRows
private theorem box26277_0_gram1_left_eq : splitChild? row26277Orientation.signs box26277_0_gram1_run0 0 0 0 7 (68386398444934) false = box26277_0_gram1_left := by decide +kernel

private def box26277_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_0_gram1_run0 0 0 0 7 (68386398444934) true).map Grid.toRows)
private def box26277_0_gram1_right : Option (Grid 12) := box26277_0_gram1_rightRows.map Grid.ofRows
private theorem box26277_0_gram1_right_eq : splitChild? row26277Orientation.signs box26277_0_gram1_run0 0 0 0 7 (68386398444934) true = box26277_0_gram1_right := by decide +kernel

private def box26277_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram1_left.bind (run row26277Orientation.signs 13 0xb410b175b054504154b05470b540541050b75021217071407130))).map Grid.toRows)
private def box26277_0_gram2_run0 : Option (Grid 12) := box26277_0_gram2_run0Rows.map Grid.ofRows
private theorem box26277_0_gram2_run0_eq : (box26277_0_gram1_left.bind (run row26277Orientation.signs 13 0xb410b175b054504154b05470b540541050b75021217071407130)) = box26277_0_gram2_run0 := by decide +kernel

private theorem box26277_0_gram2_run : box26277_0_gram1_left.bind (run row26277Orientation.signs 13 0xb410b175b054504154b05470b540541050b75021217071407130) = box26277_0_gram2_run0 :=
  box26277_0_gram2_run0_eq

def box26277_0_gram2 : Tree 12 := .close 13 0xb410b175b054504154b05470b540541050b75021217071407130
private theorem box26277_0_gram2_checked : box26277_0_gram2.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box26277_0_gram2_run (by decide +kernel)

private def box26277_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram1_right.bind (run row26277Orientation.signs 7 0xb041b470b130b175b074b3707140))).map Grid.toRows)
private def box26277_0_gram3_run0 : Option (Grid 12) := box26277_0_gram3_run0Rows.map Grid.ofRows
private theorem box26277_0_gram3_run0_eq : (box26277_0_gram1_right.bind (run row26277Orientation.signs 7 0xb041b470b130b175b074b3707140)) = box26277_0_gram3_run0 := by decide +kernel

private theorem box26277_0_gram3_run : box26277_0_gram1_right.bind (run row26277Orientation.signs 7 0xb041b470b130b175b074b3707140) = box26277_0_gram3_run0 :=
  box26277_0_gram3_run0_eq

def box26277_0_gram3 : Tree 12 := .close 7 0xb041b470b130b175b074b3707140
private theorem box26277_0_gram3_checked : box26277_0_gram3.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box26277_0_gram3_run (by decide +kernel)

def box26277_0_gram1 : Tree 12 := .split 11 0xb043b375b540b043b375b540b043b375b540b04370b4 0 7 (68386398444934) box26277_0_gram2 box26277_0_gram3
private theorem box26277_0_gram1_checked : box26277_0_gram1.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box26277_0_gram1_run box26277_0_gram1_left_eq box26277_0_gram1_right_eq box26277_0_gram2_checked box26277_0_gram3_checked

private theorem box26277_0_gram4_run : box26277_0_gram0_right.bind (run row26277Orientation.signs 0 0x0) = box26277_0_gram0_right :=
  run_from_zero row26277Orientation.signs 0 box26277_0_gram0_right

private def box26277_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_0_gram0_right 0 0 0 11 (132068855331831) false).map Grid.toRows)
private def box26277_0_gram4_left : Option (Grid 12) := box26277_0_gram4_leftRows.map Grid.ofRows
private theorem box26277_0_gram4_left_eq : splitChild? row26277Orientation.signs box26277_0_gram0_right 0 0 0 11 (132068855331831) false = box26277_0_gram4_left := by decide +kernel

private def box26277_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_0_gram0_right 0 0 0 11 (132068855331831) true).map Grid.toRows)
private def box26277_0_gram4_right : Option (Grid 12) := box26277_0_gram4_rightRows.map Grid.ofRows
private theorem box26277_0_gram4_right_eq : splitChild? row26277Orientation.signs box26277_0_gram0_right 0 0 0 11 (132068855331831) true = box26277_0_gram4_right := by decide +kernel

private def box26277_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram4_left.bind (run row26277Orientation.signs 3 0xb140b130b340))).map Grid.toRows)
private def box26277_0_gram5_run0 : Option (Grid 12) := box26277_0_gram5_run0Rows.map Grid.ofRows
private theorem box26277_0_gram5_run0_eq : (box26277_0_gram4_left.bind (run row26277Orientation.signs 3 0xb140b130b340)) = box26277_0_gram5_run0 := by decide +kernel

private theorem box26277_0_gram5_run : box26277_0_gram4_left.bind (run row26277Orientation.signs 3 0xb140b130b340) = box26277_0_gram5_run0 :=
  box26277_0_gram5_run0_eq

private def box26277_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_0_gram5_run0 0 0 0 7 (76557402444852) false).map Grid.toRows)
private def box26277_0_gram5_left : Option (Grid 12) := box26277_0_gram5_leftRows.map Grid.ofRows
private theorem box26277_0_gram5_left_eq : splitChild? row26277Orientation.signs box26277_0_gram5_run0 0 0 0 7 (76557402444852) false = box26277_0_gram5_left := by decide +kernel

private def box26277_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_0_gram5_run0 0 0 0 7 (76557402444852) true).map Grid.toRows)
private def box26277_0_gram5_right : Option (Grid 12) := box26277_0_gram5_rightRows.map Grid.ofRows
private theorem box26277_0_gram5_right_eq : splitChild? row26277Orientation.signs box26277_0_gram5_run0 0 0 0 7 (76557402444852) true = box26277_0_gram5_right := by decide +kernel

private def box26277_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram5_left.bind (run row26277Orientation.signs 2 0x71407130))).map Grid.toRows)
private def box26277_0_gram6_run0 : Option (Grid 12) := box26277_0_gram6_run0Rows.map Grid.ofRows
private theorem box26277_0_gram6_run0_eq : (box26277_0_gram5_left.bind (run row26277Orientation.signs 2 0x71407130)) = box26277_0_gram6_run0 := by decide +kernel

private theorem box26277_0_gram6_run : box26277_0_gram5_left.bind (run row26277Orientation.signs 2 0x71407130) = box26277_0_gram6_run0 :=
  box26277_0_gram6_run0_eq

private def box26277_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_0_gram6_run0 0 0 0 11 (96024623475024) false).map Grid.toRows)
private def box26277_0_gram6_left : Option (Grid 12) := box26277_0_gram6_leftRows.map Grid.ofRows
private theorem box26277_0_gram6_left_eq : splitChild? row26277Orientation.signs box26277_0_gram6_run0 0 0 0 11 (96024623475024) false = box26277_0_gram6_left := by decide +kernel

private def box26277_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_0_gram6_run0 0 0 0 11 (96024623475024) true).map Grid.toRows)
private def box26277_0_gram6_right : Option (Grid 12) := box26277_0_gram6_rightRows.map Grid.ofRows
private theorem box26277_0_gram6_right_eq : splitChild? row26277Orientation.signs box26277_0_gram6_run0 0 0 0 11 (96024623475024) true = box26277_0_gram6_right := by decide +kernel

private def box26277_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram6_left.bind (run row26277Orientation.signs 32 0x51b771b57185857387538143534184b0b540b140b41073b885b7b175804354b15081b341b04187b084b0b540b140b41085b7b1758573804354b1b04187b084b0b540b175804354b1502184b054702150b540541050b7b17580b3b541b540b340b140))).map Grid.toRows)
private def box26277_0_gram7_run0 : Option (Grid 12) := box26277_0_gram7_run0Rows.map Grid.ofRows
private theorem box26277_0_gram7_run0_eq : (box26277_0_gram6_left.bind (run row26277Orientation.signs 32 0x51b771b57185857387538143534184b0b540b140b41073b885b7b175804354b15081b341b04187b084b0b540b140b41085b7b1758573804354b1b04187b084b0b540b175804354b1502184b054702150b540541050b7b17580b3b541b540b340b140)) = box26277_0_gram7_run0 := by decide +kernel

private def box26277_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram7_run0.bind (run row26277Orientation.signs 17 0x51b771b57185857387538143534184b0b540b140b41073b885b7b175804354b15081))).map Grid.toRows)
private def box26277_0_gram7_run32 : Option (Grid 12) := box26277_0_gram7_run32Rows.map Grid.ofRows
private theorem box26277_0_gram7_run32_eq : (box26277_0_gram7_run0.bind (run row26277Orientation.signs 17 0x51b771b57185857387538143534184b0b540b140b41073b885b7b175804354b15081)) = box26277_0_gram7_run32 := by decide +kernel

private theorem box26277_0_gram7_run : box26277_0_gram6_left.bind (run row26277Orientation.signs 49 0x51b771b57185857387538143534184b0b540b140b41073b885b7b175804354b15081b341b04187b084b0b540b140b41085b7b1758573804354b1b04187b084b0b540b175804354b1502184b054702150b540541050b7b17580b3b541b540b340b140) = box26277_0_gram7_run32 :=
  run_from_eq row26277Orientation.signs 32 17 0x51b771b57185857387538143534184b0b540b140b41073b885b7b175804354b15081b341b04187b084b0b540b140b41085b7b1758573804354b1b04187b084b0b540b175804354b1502184b054702150b540541050b7b17580b3b541b540b340b140 box26277_0_gram7_run0_eq (box26277_0_gram7_run32_eq)

def box26277_0_gram7 : Tree 12 := .close 49 0x51b771b57185857387538143534184b0b540b140b41073b885b7b175804354b15081b341b04187b084b0b540b140b41085b7b1758573804354b1b04187b084b0b540b175804354b1502184b054702150b540541050b7b17580b3b541b540b340b140
private theorem box26277_0_gram7_checked : box26277_0_gram7.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box26277_0_gram7_run (by decide +kernel)

private def box26277_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram6_right.bind (run row26277Orientation.signs 32 0x875185b781438751843185b781758573814387b084b07140843070b885b780b78043853187b084b070b880b78143804387b084b0843070b880b7804387b084b080b780b387b0b340))).map Grid.toRows)
private def box26277_0_gram8_run0 : Option (Grid 12) := box26277_0_gram8_run0Rows.map Grid.ofRows
private theorem box26277_0_gram8_run0_eq : (box26277_0_gram6_right.bind (run row26277Orientation.signs 32 0x875185b781438751843185b781758573814387b084b07140843070b885b780b78043853187b084b070b880b78143804387b084b0843070b880b7804387b084b080b780b387b0b340)) = box26277_0_gram8_run0 := by decide +kernel

private def box26277_0_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram8_run0.bind (run row26277Orientation.signs 4 0x875185b781438751))).map Grid.toRows)
private def box26277_0_gram8_run32 : Option (Grid 12) := box26277_0_gram8_run32Rows.map Grid.ofRows
private theorem box26277_0_gram8_run32_eq : (box26277_0_gram8_run0.bind (run row26277Orientation.signs 4 0x875185b781438751)) = box26277_0_gram8_run32 := by decide +kernel

private theorem box26277_0_gram8_run : box26277_0_gram6_right.bind (run row26277Orientation.signs 36 0x875185b781438751843185b781758573814387b084b07140843070b885b780b78043853187b084b070b880b78143804387b084b0843070b880b7804387b084b080b780b387b0b340) = box26277_0_gram8_run32 :=
  run_from_eq row26277Orientation.signs 32 4 0x875185b781438751843185b781758573814387b084b07140843070b885b780b78043853187b084b070b880b78143804387b084b0843070b880b7804387b084b080b780b387b0b340 box26277_0_gram8_run0_eq (box26277_0_gram8_run32_eq)

def box26277_0_gram8 : Tree 12 := .close 36 0x875185b781438751843185b781758573814387b084b07140843070b885b780b78043853187b084b070b880b78143804387b084b0843070b880b7804387b084b080b780b387b0b340
private theorem box26277_0_gram8_checked : box26277_0_gram8.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box26277_0_gram8_run (by decide +kernel)

def box26277_0_gram6 : Tree 12 := .split 2 0x71407130 0 11 (96024623475024) box26277_0_gram7 box26277_0_gram8
private theorem box26277_0_gram6_checked : box26277_0_gram6.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box26277_0_gram6_run box26277_0_gram6_left_eq box26277_0_gram6_right_eq box26277_0_gram7_checked box26277_0_gram8_checked

private def box26277_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram5_right.bind (run row26277Orientation.signs 14 0xb6728041b27384b1b341b175b541b270714060727032547032707640))).map Grid.toRows)
private def box26277_0_gram9_run0 : Option (Grid 12) := box26277_0_gram9_run0Rows.map Grid.ofRows
private theorem box26277_0_gram9_run0_eq : (box26277_0_gram5_right.bind (run row26277Orientation.signs 14 0xb6728041b27384b1b341b175b541b270714060727032547032707640)) = box26277_0_gram9_run0 := by decide +kernel

private theorem box26277_0_gram9_run : box26277_0_gram5_right.bind (run row26277Orientation.signs 14 0xb6728041b27384b1b341b175b541b270714060727032547032707640) = box26277_0_gram9_run0 :=
  box26277_0_gram9_run0_eq

private def box26277_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_0_gram9_run0 0 0 0 11 (96024623475024) false).map Grid.toRows)
private def box26277_0_gram9_left : Option (Grid 12) := box26277_0_gram9_leftRows.map Grid.ofRows
private theorem box26277_0_gram9_left_eq : splitChild? row26277Orientation.signs box26277_0_gram9_run0 0 0 0 11 (96024623475024) false = box26277_0_gram9_left := by decide +kernel

private def box26277_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_0_gram9_run0 0 0 0 11 (96024623475024) true).map Grid.toRows)
private def box26277_0_gram9_right : Option (Grid 12) := box26277_0_gram9_rightRows.map Grid.ofRows
private theorem box26277_0_gram9_right_eq : splitChild? row26277Orientation.signs box26277_0_gram9_run0 0 0 0 11 (96024623475024) true = box26277_0_gram9_right := by decide +kernel

private def box26277_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram9_left.bind (run row26277Orientation.signs 11 0xb07570b450b1b54150415470b41050b7b17571b4b140))).map Grid.toRows)
private def box26277_0_gram10_run0 : Option (Grid 12) := box26277_0_gram10_run0Rows.map Grid.ofRows
private theorem box26277_0_gram10_run0_eq : (box26277_0_gram9_left.bind (run row26277Orientation.signs 11 0xb07570b450b1b54150415470b41050b7b17571b4b140)) = box26277_0_gram10_run0 := by decide +kernel

private theorem box26277_0_gram10_run : box26277_0_gram9_left.bind (run row26277Orientation.signs 11 0xb07570b450b1b54150415470b41050b7b17571b4b140) = box26277_0_gram10_run0 :=
  box26277_0_gram10_run0_eq

def box26277_0_gram10 : Tree 12 := .close 11 0xb07570b450b1b54150415470b41050b7b17571b4b140
private theorem box26277_0_gram10_checked : box26277_0_gram10.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box26277_0_gram10_run (by decide +kernel)

private def box26277_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram9_right.bind (run row26277Orientation.signs 17 0x60b4b681b175804386b184b0861080738043703284b0327071b4804384b1b640b140))).map Grid.toRows)
private def box26277_0_gram11_run0 : Option (Grid 12) := box26277_0_gram11_run0Rows.map Grid.ofRows
private theorem box26277_0_gram11_run0_eq : (box26277_0_gram9_right.bind (run row26277Orientation.signs 17 0x60b4b681b175804386b184b0861080738043703284b0327071b4804384b1b640b140)) = box26277_0_gram11_run0 := by decide +kernel

private theorem box26277_0_gram11_run : box26277_0_gram9_right.bind (run row26277Orientation.signs 17 0x60b4b681b175804386b184b0861080738043703284b0327071b4804384b1b640b140) = box26277_0_gram11_run0 :=
  box26277_0_gram11_run0_eq

private def box26277_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_0_gram11_run0 0 0 0 7 (106901390298491) false).map Grid.toRows)
private def box26277_0_gram11_left : Option (Grid 12) := box26277_0_gram11_leftRows.map Grid.ofRows
private theorem box26277_0_gram11_left_eq : splitChild? row26277Orientation.signs box26277_0_gram11_run0 0 0 0 7 (106901390298491) false = box26277_0_gram11_left := by decide +kernel

private def box26277_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_0_gram11_run0 0 0 0 7 (106901390298491) true).map Grid.toRows)
private def box26277_0_gram11_right : Option (Grid 12) := box26277_0_gram11_rightRows.map Grid.ofRows
private theorem box26277_0_gram11_right_eq : splitChild? row26277Orientation.signs box26277_0_gram11_run0 0 0 0 7 (106901390298491) true = box26277_0_gram11_right := by decide +kernel

private def box26277_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram11_left.bind (run row26277Orientation.signs 17 0xb640b410b064607276b1b681b130b410b310b387b175817386b187b0764073407140))).map Grid.toRows)
private def box26277_0_gram12_run0 : Option (Grid 12) := box26277_0_gram12_run0Rows.map Grid.ofRows
private theorem box26277_0_gram12_run0_eq : (box26277_0_gram11_left.bind (run row26277Orientation.signs 17 0xb640b410b064607276b1b681b130b410b310b387b175817386b187b0764073407140)) = box26277_0_gram12_run0 := by decide +kernel

private theorem box26277_0_gram12_run : box26277_0_gram11_left.bind (run row26277Orientation.signs 17 0xb640b410b064607276b1b681b130b410b310b387b175817386b187b0764073407140) = box26277_0_gram12_run0 :=
  box26277_0_gram12_run0_eq

def box26277_0_gram12 : Tree 12 := .close 17 0xb640b410b064607276b1b681b130b410b310b387b175817386b187b0764073407140
private theorem box26277_0_gram12_checked : box26277_0_gram12.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box26277_0_gram12_run (by decide +kernel)

private def box26277_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram11_right.bind (run row26277Orientation.signs 28 0x80648043607286b176b1b68184b0b460b160b640764071406140b175b0648173807371536072703287b187b0327076407340714076207320))).map Grid.toRows)
private def box26277_0_gram13_run0 : Option (Grid 12) := box26277_0_gram13_run0Rows.map Grid.ofRows
private theorem box26277_0_gram13_run0_eq : (box26277_0_gram11_right.bind (run row26277Orientation.signs 28 0x80648043607286b176b1b68184b0b460b160b640764071406140b175b0648173807371536072703287b187b0327076407340714076207320)) = box26277_0_gram13_run0 := by decide +kernel

private theorem box26277_0_gram13_run : box26277_0_gram11_right.bind (run row26277Orientation.signs 28 0x80648043607286b176b1b68184b0b460b160b640764071406140b175b0648173807371536072703287b187b0327076407340714076207320) = box26277_0_gram13_run0 :=
  box26277_0_gram13_run0_eq

def box26277_0_gram13 : Tree 12 := .close 28 0x80648043607286b176b1b68184b0b460b160b640764071406140b175b0648173807371536072703287b187b0327076407340714076207320
private theorem box26277_0_gram13_checked : box26277_0_gram13.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box26277_0_gram13_run (by decide +kernel)

def box26277_0_gram11 : Tree 12 := .split 17 0x60b4b681b175804386b184b0861080738043703284b0327071b4804384b1b640b140 0 7 (106901390298491) box26277_0_gram12 box26277_0_gram13
private theorem box26277_0_gram11_checked : box26277_0_gram11.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box26277_0_gram11_run box26277_0_gram11_left_eq box26277_0_gram11_right_eq box26277_0_gram12_checked box26277_0_gram13_checked

def box26277_0_gram9 : Tree 12 := .split 14 0xb6728041b27384b1b341b175b541b270714060727032547032707640 0 11 (96024623475024) box26277_0_gram10 box26277_0_gram11
private theorem box26277_0_gram9_checked : box26277_0_gram9.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box26277_0_gram9_run box26277_0_gram9_left_eq box26277_0_gram9_right_eq box26277_0_gram10_checked box26277_0_gram11_checked

def box26277_0_gram5 : Tree 12 := .split 3 0xb140b130b340 0 7 (76557402444852) box26277_0_gram6 box26277_0_gram9
private theorem box26277_0_gram5_checked : box26277_0_gram5.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box26277_0_gram5_run box26277_0_gram5_left_eq box26277_0_gram5_right_eq box26277_0_gram6_checked box26277_0_gram9_checked

private theorem box26277_0_gram14_run : box26277_0_gram4_right.bind (run row26277Orientation.signs 0 0x0) = box26277_0_gram4_right :=
  run_from_zero row26277Orientation.signs 0 box26277_0_gram4_right

private def box26277_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_0_gram4_right 0 0 0 7 (76557402444852) false).map Grid.toRows)
private def box26277_0_gram14_left : Option (Grid 12) := box26277_0_gram14_leftRows.map Grid.ofRows
private theorem box26277_0_gram14_left_eq : splitChild? row26277Orientation.signs box26277_0_gram4_right 0 0 0 7 (76557402444852) false = box26277_0_gram14_left := by decide +kernel

private def box26277_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_0_gram4_right 0 0 0 7 (76557402444852) true).map Grid.toRows)
private def box26277_0_gram14_right : Option (Grid 12) := box26277_0_gram14_rightRows.map Grid.ofRows
private theorem box26277_0_gram14_right_eq : splitChild? row26277Orientation.signs box26277_0_gram4_right 0 0 0 7 (76557402444852) true = box26277_0_gram14_right := by decide +kernel

private theorem box26277_0_gram15_run : box26277_0_gram14_left.bind (run row26277Orientation.signs 0 0x0) = box26277_0_gram14_left :=
  run_from_zero row26277Orientation.signs 0 box26277_0_gram14_left

private def box26277_0_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_0_gram14_left 0 0 0 11 (168113087188638) false).map Grid.toRows)
private def box26277_0_gram15_left : Option (Grid 12) := box26277_0_gram15_leftRows.map Grid.ofRows
private theorem box26277_0_gram15_left_eq : splitChild? row26277Orientation.signs box26277_0_gram14_left 0 0 0 11 (168113087188638) false = box26277_0_gram15_left := by decide +kernel

private def box26277_0_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_0_gram14_left 0 0 0 11 (168113087188638) true).map Grid.toRows)
private def box26277_0_gram15_right : Option (Grid 12) := box26277_0_gram15_rightRows.map Grid.ofRows
private theorem box26277_0_gram15_right_eq : splitChild? row26277Orientation.signs box26277_0_gram14_left 0 0 0 11 (168113087188638) true = box26277_0_gram15_right := by decide +kernel

private def box26277_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram15_left.bind (run row26277Orientation.signs 30 0x80b78740843070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b080b780b38741b34084b1b341b140b130))).map Grid.toRows)
private def box26277_0_gram16_run0 : Option (Grid 12) := box26277_0_gram16_run0Rows.map Grid.ofRows
private theorem box26277_0_gram16_run0_eq : (box26277_0_gram15_left.bind (run row26277Orientation.signs 30 0x80b78740843070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b080b780b38741b34084b1b341b140b130)) = box26277_0_gram16_run0 := by decide +kernel

private theorem box26277_0_gram16_run : box26277_0_gram15_left.bind (run row26277Orientation.signs 30 0x80b78740843070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b080b780b38741b34084b1b341b140b130) = box26277_0_gram16_run0 :=
  box26277_0_gram16_run0_eq

def box26277_0_gram16 : Tree 12 := .close 30 0x80b78740843070b880b7804387b084b070b880b7804387b084b070b880b7804387b084b070b880b7804387b080b780b38741b34084b1b341b140b130
private theorem box26277_0_gram16_checked : box26277_0_gram16.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_gram15_left = true :=
  Tree.checkToFrom_close_eq box26277_0_gram16_run (by decide +kernel)

private def box26277_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram15_right.bind (run row26277Orientation.signs 12 0x80b787b3704382b073b880b7b340b341b270b140b130b320))).map Grid.toRows)
private def box26277_0_gram17_run0 : Option (Grid 12) := box26277_0_gram17_run0Rows.map Grid.ofRows
private theorem box26277_0_gram17_run0_eq : (box26277_0_gram15_right.bind (run row26277Orientation.signs 12 0x80b787b3704382b073b880b7b340b341b270b140b130b320)) = box26277_0_gram17_run0 := by decide +kernel

private theorem box26277_0_gram17_run : box26277_0_gram15_right.bind (run row26277Orientation.signs 12 0x80b787b3704382b073b880b7b340b341b270b140b130b320) = box26277_0_gram17_run0 :=
  box26277_0_gram17_run0_eq

private def box26277_0_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_0_gram17_run0 0 0 0 7 (53452232002651) false).map Grid.toRows)
private def box26277_0_gram17_left : Option (Grid 12) := box26277_0_gram17_leftRows.map Grid.ofRows
private theorem box26277_0_gram17_left_eq : splitChild? row26277Orientation.signs box26277_0_gram17_run0 0 0 0 7 (53452232002651) false = box26277_0_gram17_left := by decide +kernel

private def box26277_0_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_0_gram17_run0 0 0 0 7 (53452232002651) true).map Grid.toRows)
private def box26277_0_gram17_right : Option (Grid 12) := box26277_0_gram17_rightRows.map Grid.ofRows
private theorem box26277_0_gram17_right_eq : splitChild? row26277Orientation.signs box26277_0_gram17_run0 0 0 0 7 (53452232002651) true = box26277_0_gram17_right := by decide +kernel

private def box26277_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram17_left.bind (run row26277Orientation.signs 6 0x82b782b1b270217087307130))).map Grid.toRows)
private def box26277_0_gram18_run0 : Option (Grid 12) := box26277_0_gram18_run0Rows.map Grid.ofRows
private theorem box26277_0_gram18_run0_eq : (box26277_0_gram17_left.bind (run row26277Orientation.signs 6 0x82b782b1b270217087307130)) = box26277_0_gram18_run0 := by decide +kernel

private theorem box26277_0_gram18_run : box26277_0_gram17_left.bind (run row26277Orientation.signs 6 0x82b782b1b270217087307130) = box26277_0_gram18_run0 :=
  box26277_0_gram18_run0_eq

def box26277_0_gram18 : Tree 12 := .close 6 0x82b782b1b270217087307130
private theorem box26277_0_gram18_checked : box26277_0_gram18.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_gram17_left = true :=
  Tree.checkToFrom_close_eq box26277_0_gram18_run (by decide +kernel)

private def box26277_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram17_right.bind (run row26277Orientation.signs 2 0x73b88730))).map Grid.toRows)
private def box26277_0_gram19_run0 : Option (Grid 12) := box26277_0_gram19_run0Rows.map Grid.ofRows
private theorem box26277_0_gram19_run0_eq : (box26277_0_gram17_right.bind (run row26277Orientation.signs 2 0x73b88730)) = box26277_0_gram19_run0 := by decide +kernel

private theorem box26277_0_gram19_run : box26277_0_gram17_right.bind (run row26277Orientation.signs 2 0x73b88730) = box26277_0_gram19_run0 :=
  box26277_0_gram19_run0_eq

def box26277_0_gram19 : Tree 12 := .close 2 0x73b88730
private theorem box26277_0_gram19_checked : box26277_0_gram19.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_gram17_right = true :=
  Tree.checkToFrom_close_eq box26277_0_gram19_run (by decide +kernel)

def box26277_0_gram17 : Tree 12 := .split 12 0x80b787b3704382b073b880b7b340b341b270b140b130b320 0 7 (53452232002651) box26277_0_gram18 box26277_0_gram19
private theorem box26277_0_gram17_checked : box26277_0_gram17.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_gram15_right = true :=
  Tree.checkToFrom_split_eq box26277_0_gram17_run box26277_0_gram17_left_eq box26277_0_gram17_right_eq box26277_0_gram18_checked box26277_0_gram19_checked

def box26277_0_gram15 : Tree 12 := .split 0 0x0 0 11 (168113087188638) box26277_0_gram16 box26277_0_gram17
private theorem box26277_0_gram15_checked : box26277_0_gram15.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_gram14_left = true :=
  Tree.checkToFrom_split_eq box26277_0_gram15_run box26277_0_gram15_left_eq box26277_0_gram15_right_eq box26277_0_gram16_checked box26277_0_gram17_checked

private def box26277_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram14_right.bind (run row26277Orientation.signs 4 0x7032547032707640))).map Grid.toRows)
private def box26277_0_gram20_run0 : Option (Grid 12) := box26277_0_gram20_run0Rows.map Grid.ofRows
private theorem box26277_0_gram20_run0_eq : (box26277_0_gram14_right.bind (run row26277Orientation.signs 4 0x7032547032707640)) = box26277_0_gram20_run0 := by decide +kernel

private theorem box26277_0_gram20_run : box26277_0_gram14_right.bind (run row26277Orientation.signs 4 0x7032547032707640) = box26277_0_gram20_run0 :=
  box26277_0_gram20_run0_eq

private def box26277_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_0_gram20_run0 0 0 0 11 (168113087188638) false).map Grid.toRows)
private def box26277_0_gram20_left : Option (Grid 12) := box26277_0_gram20_leftRows.map Grid.ofRows
private theorem box26277_0_gram20_left_eq : splitChild? row26277Orientation.signs box26277_0_gram20_run0 0 0 0 11 (168113087188638) false = box26277_0_gram20_left := by decide +kernel

private def box26277_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_0_gram20_run0 0 0 0 11 (168113087188638) true).map Grid.toRows)
private def box26277_0_gram20_right : Option (Grid 12) := box26277_0_gram20_rightRows.map Grid.ofRows
private theorem box26277_0_gram20_right_eq : splitChild? row26277Orientation.signs box26277_0_gram20_run0 0 0 0 11 (168113087188638) true = box26277_0_gram20_right := by decide +kernel

private def box26277_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram20_left.bind (run row26277Orientation.signs 14 0xb640b672703287b0327073b880b3b273b340b541b341b270b140b130))).map Grid.toRows)
private def box26277_0_gram21_run0 : Option (Grid 12) := box26277_0_gram21_run0Rows.map Grid.ofRows
private theorem box26277_0_gram21_run0_eq : (box26277_0_gram20_left.bind (run row26277Orientation.signs 14 0xb640b672703287b0327073b880b3b273b340b541b341b270b140b130)) = box26277_0_gram21_run0 := by decide +kernel

private theorem box26277_0_gram21_run : box26277_0_gram20_left.bind (run row26277Orientation.signs 14 0xb640b672703287b0327073b880b3b273b340b541b341b270b140b130) = box26277_0_gram21_run0 :=
  box26277_0_gram21_run0_eq

private def box26277_0_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_0_gram21_run0 0 0 0 7 (106611400590779) false).map Grid.toRows)
private def box26277_0_gram21_left : Option (Grid 12) := box26277_0_gram21_leftRows.map Grid.ofRows
private theorem box26277_0_gram21_left_eq : splitChild? row26277Orientation.signs box26277_0_gram21_run0 0 0 0 7 (106611400590779) false = box26277_0_gram21_left := by decide +kernel

private def box26277_0_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_0_gram21_run0 0 0 0 7 (106611400590779) true).map Grid.toRows)
private def box26277_0_gram21_right : Option (Grid 12) := box26277_0_gram21_rightRows.map Grid.ofRows
private theorem box26277_0_gram21_right_eq : splitChild? row26277Orientation.signs box26277_0_gram21_run0 0 0 0 7 (106611400590779) true = box26277_0_gram21_right := by decide +kernel

private def box26277_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram21_left.bind (run row26277Orientation.signs 32 0x93b793a7a387a795b375b5739753a76287b176b1b6817640b130a3b893b893b7b3879785a285b37561b4b573857382538143607287b186b176b184b1b6819870b6408430b130a5b985b790b780b7b38797b5b5738273807381436072b53287b186b184b08430b13080b7b3875273807387b190515341b1755471b270327073407140))).map Grid.toRows)
private def box26277_0_gram22_run0 : Option (Grid 12) := box26277_0_gram22_run0Rows.map Grid.ofRows
private theorem box26277_0_gram22_run0_eq : (box26277_0_gram21_left.bind (run row26277Orientation.signs 32 0x93b793a7a387a795b375b5739753a76287b176b1b6817640b130a3b893b893b7b3879785a285b37561b4b573857382538143607287b186b176b184b1b6819870b6408430b130a5b985b790b780b7b38797b5b5738273807381436072b53287b186b184b08430b13080b7b3875273807387b190515341b1755471b270327073407140)) = box26277_0_gram22_run0 := by decide +kernel

private def box26277_0_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram22_run0.bind (run row26277Orientation.signs 32 0x93b793a7a387a795b375b5739753a76287b176b1b6817640b130a3b893b893b7b3879785a285b37561b4b573857382538143607287b186b176b184b1b6819870b640))).map Grid.toRows)
private def box26277_0_gram22_run32 : Option (Grid 12) := box26277_0_gram22_run32Rows.map Grid.ofRows
private theorem box26277_0_gram22_run32_eq : (box26277_0_gram22_run0.bind (run row26277Orientation.signs 32 0x93b793a7a387a795b375b5739753a76287b176b1b6817640b130a3b893b893b7b3879785a285b37561b4b573857382538143607287b186b176b184b1b6819870b640)) = box26277_0_gram22_run32 := by decide +kernel

private def box26277_0_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram22_run32.bind (run row26277Orientation.signs 1 0x93b7))).map Grid.toRows)
private def box26277_0_gram22_run64 : Option (Grid 12) := box26277_0_gram22_run64Rows.map Grid.ofRows
private theorem box26277_0_gram22_run64_eq : (box26277_0_gram22_run32.bind (run row26277Orientation.signs 1 0x93b7)) = box26277_0_gram22_run64 := by decide +kernel

private theorem box26277_0_gram22_run : box26277_0_gram21_left.bind (run row26277Orientation.signs 65 0x93b793a7a387a795b375b5739753a76287b176b1b6817640b130a3b893b893b7b3879785a285b37561b4b573857382538143607287b186b176b184b1b6819870b6408430b130a5b985b790b780b7b38797b5b5738273807381436072b53287b186b184b08430b13080b7b3875273807387b190515341b1755471b270327073407140) = box26277_0_gram22_run64 :=
  run_from_eq row26277Orientation.signs 32 33 0x93b793a7a387a795b375b5739753a76287b176b1b6817640b130a3b893b893b7b3879785a285b37561b4b573857382538143607287b186b176b184b1b6819870b6408430b130a5b985b790b780b7b38797b5b5738273807381436072b53287b186b184b08430b13080b7b3875273807387b190515341b1755471b270327073407140 box26277_0_gram22_run0_eq (run_from_eq row26277Orientation.signs 32 1 0x93b793a7a387a795b375b5739753a76287b176b1b6817640b130a3b893b893b7b3879785a285b37561b4b573857382538143607287b186b176b184b1b6819870b640 box26277_0_gram22_run32_eq (box26277_0_gram22_run64_eq))

def box26277_0_gram22 : Tree 12 := .close 65 0x93b793a7a387a795b375b5739753a76287b176b1b6817640b130a3b893b893b7b3879785a285b37561b4b573857382538143607287b186b176b184b1b6819870b6408430b130a5b985b790b780b7b38797b5b5738273807381436072b53287b186b184b08430b13080b7b3875273807387b190515341b1755471b270327073407140
private theorem box26277_0_gram22_checked : box26277_0_gram22.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_gram21_left = true :=
  Tree.checkToFrom_close_eq box26277_0_gram22_run (by decide +kernel)

private def box26277_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram21_right.bind (run row26277Orientation.signs 32 0x10a9918798a690a6a186a08697b5a165916590b460b4a084b064a083b5738173a1438043607287b196b186b176b184b1b6819871a061a160b6406140b13094b7b387a486a38697b5b175a16591657364a083b573817384638043607287b186b184b1b640764065407340634071406140b1306310a5b9b3876574817371536072703287b1b541504154703270764073407140))).map Grid.toRows)
private def box26277_0_gram23_run0 : Option (Grid 12) := box26277_0_gram23_run0Rows.map Grid.ofRows
private theorem box26277_0_gram23_run0_eq : (box26277_0_gram21_right.bind (run row26277Orientation.signs 32 0x10a9918798a690a6a186a08697b5a165916590b460b4a084b064a083b5738173a1438043607287b196b186b176b184b1b6819871a061a160b6406140b13094b7b387a486a38697b5b175a16591657364a083b573817384638043607287b186b184b1b640764065407340634071406140b1306310a5b9b3876574817371536072703287b1b541504154703270764073407140)) = box26277_0_gram23_run0 := by decide +kernel

private def box26277_0_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram23_run0.bind (run row26277Orientation.signs 32 0x10a9918798a690a6a186a08697b5a165916590b460b4a084b064a083b5738173a1438043607287b196b186b176b184b1b6819871a061a160b6406140b13094b7b387a486a38697b5b175a16591657364a083))).map Grid.toRows)
private def box26277_0_gram23_run32 : Option (Grid 12) := box26277_0_gram23_run32Rows.map Grid.ofRows
private theorem box26277_0_gram23_run32_eq : (box26277_0_gram23_run0.bind (run row26277Orientation.signs 32 0x10a9918798a690a6a186a08697b5a165916590b460b4a084b064a083b5738173a1438043607287b196b186b176b184b1b6819871a061a160b6406140b13094b7b387a486a38697b5b175a16591657364a083)) = box26277_0_gram23_run32 := by decide +kernel

private def box26277_0_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram23_run32.bind (run row26277Orientation.signs 9 0x10a9918798a690a6a186a08697b5a1659165))).map Grid.toRows)
private def box26277_0_gram23_run64 : Option (Grid 12) := box26277_0_gram23_run64Rows.map Grid.ofRows
private theorem box26277_0_gram23_run64_eq : (box26277_0_gram23_run32.bind (run row26277Orientation.signs 9 0x10a9918798a690a6a186a08697b5a1659165)) = box26277_0_gram23_run64 := by decide +kernel

private theorem box26277_0_gram23_run : box26277_0_gram21_right.bind (run row26277Orientation.signs 73 0x10a9918798a690a6a186a08697b5a165916590b460b4a084b064a083b5738173a1438043607287b196b186b176b184b1b6819871a061a160b6406140b13094b7b387a486a38697b5b175a16591657364a083b573817384638043607287b186b184b1b640764065407340634071406140b1306310a5b9b3876574817371536072703287b1b541504154703270764073407140) = box26277_0_gram23_run64 :=
  run_from_eq row26277Orientation.signs 32 41 0x10a9918798a690a6a186a08697b5a165916590b460b4a084b064a083b5738173a1438043607287b196b186b176b184b1b6819871a061a160b6406140b13094b7b387a486a38697b5b175a16591657364a083b573817384638043607287b186b184b1b640764065407340634071406140b1306310a5b9b3876574817371536072703287b1b541504154703270764073407140 box26277_0_gram23_run0_eq (run_from_eq row26277Orientation.signs 32 9 0x10a9918798a690a6a186a08697b5a165916590b460b4a084b064a083b5738173a1438043607287b196b186b176b184b1b6819871a061a160b6406140b13094b7b387a486a38697b5b175a16591657364a083 box26277_0_gram23_run32_eq (box26277_0_gram23_run64_eq))

def box26277_0_gram23 : Tree 12 := .close 73 0x10a9918798a690a6a186a08697b5a165916590b460b4a084b064a083b5738173a1438043607287b196b186b176b184b1b6819871a061a160b6406140b13094b7b387a486a38697b5b175a16591657364a083b573817384638043607287b186b184b1b640764065407340634071406140b1306310a5b9b3876574817371536072703287b1b541504154703270764073407140
private theorem box26277_0_gram23_checked : box26277_0_gram23.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_gram21_right = true :=
  Tree.checkToFrom_close_eq box26277_0_gram23_run (by decide +kernel)

def box26277_0_gram21 : Tree 12 := .split 14 0xb640b672703287b0327073b880b3b273b340b541b341b270b140b130 0 7 (106611400590779) box26277_0_gram22 box26277_0_gram23
private theorem box26277_0_gram21_checked : box26277_0_gram21.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_gram20_left = true :=
  Tree.checkToFrom_split_eq box26277_0_gram21_run box26277_0_gram21_left_eq box26277_0_gram21_right_eq box26277_0_gram22_checked box26277_0_gram23_checked

private def box26277_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram20_right.bind (run row26277Orientation.signs 6 0x73b8b340b341b140b130b320))).map Grid.toRows)
private def box26277_0_gram24_run0 : Option (Grid 12) := box26277_0_gram24_run0Rows.map Grid.ofRows
private theorem box26277_0_gram24_run0_eq : (box26277_0_gram20_right.bind (run row26277Orientation.signs 6 0x73b8b340b341b140b130b320)) = box26277_0_gram24_run0 := by decide +kernel

private theorem box26277_0_gram24_run : box26277_0_gram20_right.bind (run row26277Orientation.signs 6 0x73b8b340b341b140b130b320) = box26277_0_gram24_run0 :=
  box26277_0_gram24_run0_eq

private def box26277_0_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_0_gram24_run0 0 0 0 7 (106481440280073) false).map Grid.toRows)
private def box26277_0_gram24_left : Option (Grid 12) := box26277_0_gram24_leftRows.map Grid.ofRows
private theorem box26277_0_gram24_left_eq : splitChild? row26277Orientation.signs box26277_0_gram24_run0 0 0 0 7 (106481440280073) false = box26277_0_gram24_left := by decide +kernel

private def box26277_0_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_0_gram24_run0 0 0 0 7 (106481440280073) true).map Grid.toRows)
private def box26277_0_gram24_right : Option (Grid 12) := box26277_0_gram24_rightRows.map Grid.ofRows
private theorem box26277_0_gram24_right_eq : splitChild? row26277Orientation.signs box26277_0_gram24_run0 0 0 0 7 (106481440280073) true = box26277_0_gram24_right := by decide +kernel

private def box26277_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram24_left.bind (run row26277Orientation.signs 2 0x80b77140))).map Grid.toRows)
private def box26277_0_gram25_run0 : Option (Grid 12) := box26277_0_gram25_run0Rows.map Grid.ofRows
private theorem box26277_0_gram25_run0_eq : (box26277_0_gram24_left.bind (run row26277Orientation.signs 2 0x80b77140)) = box26277_0_gram25_run0 := by decide +kernel

private theorem box26277_0_gram25_run : box26277_0_gram24_left.bind (run row26277Orientation.signs 2 0x80b77140) = box26277_0_gram25_run0 :=
  box26277_0_gram25_run0_eq

private def box26277_0_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_0_gram25_run0 0 0 0 11 (186135203117042) false).map Grid.toRows)
private def box26277_0_gram25_left : Option (Grid 12) := box26277_0_gram25_leftRows.map Grid.ofRows
private theorem box26277_0_gram25_left_eq : splitChild? row26277Orientation.signs box26277_0_gram25_run0 0 0 0 11 (186135203117042) false = box26277_0_gram25_left := by decide +kernel

private def box26277_0_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_0_gram25_run0 0 0 0 11 (186135203117042) true).map Grid.toRows)
private def box26277_0_gram25_right : Option (Grid 12) := box26277_0_gram25_rightRows.map Grid.ofRows
private theorem box26277_0_gram25_right_eq : splitChild? row26277Orientation.signs box26277_0_gram25_run0 0 0 0 11 (186135203117042) true = box26277_0_gram25_right := by decide +kernel

private def box26277_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram25_left.bind (run row26277Orientation.signs 10 0xb083b073b37073b880b7b38787b187b0b340b140))).map Grid.toRows)
private def box26277_0_gram26_run0 : Option (Grid 12) := box26277_0_gram26_run0Rows.map Grid.ofRows
private theorem box26277_0_gram26_run0_eq : (box26277_0_gram25_left.bind (run row26277Orientation.signs 10 0xb083b073b37073b880b7b38787b187b0b340b140)) = box26277_0_gram26_run0 := by decide +kernel

private theorem box26277_0_gram26_run : box26277_0_gram25_left.bind (run row26277Orientation.signs 10 0xb083b073b37073b880b7b38787b187b0b340b140) = box26277_0_gram26_run0 :=
  box26277_0_gram26_run0_eq

def box26277_0_gram26 : Tree 12 := .close 10 0xb083b073b37073b880b7b38787b187b0b340b140
private theorem box26277_0_gram26_checked : box26277_0_gram26.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_gram25_left = true :=
  Tree.checkToFrom_close_eq box26277_0_gram26_run (by decide +kernel)

private def box26277_0_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram25_right.bind (run row26277Orientation.signs 13 0x80b787b38043704384b1b140873073b880b787b380b3b470b340))).map Grid.toRows)
private def box26277_0_gram27_run0 : Option (Grid 12) := box26277_0_gram27_run0Rows.map Grid.ofRows
private theorem box26277_0_gram27_run0_eq : (box26277_0_gram25_right.bind (run row26277Orientation.signs 13 0x80b787b38043704384b1b140873073b880b787b380b3b470b340)) = box26277_0_gram27_run0 := by decide +kernel

private theorem box26277_0_gram27_run : box26277_0_gram25_right.bind (run row26277Orientation.signs 13 0x80b787b38043704384b1b140873073b880b787b380b3b470b340) = box26277_0_gram27_run0 :=
  box26277_0_gram27_run0_eq

def box26277_0_gram27 : Tree 12 := .close 13 0x80b787b38043704384b1b140873073b880b787b380b3b470b340
private theorem box26277_0_gram27_checked : box26277_0_gram27.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_gram25_right = true :=
  Tree.checkToFrom_close_eq box26277_0_gram27_run (by decide +kernel)

def box26277_0_gram25 : Tree 12 := .split 2 0x80b77140 0 11 (186135203117042) box26277_0_gram26 box26277_0_gram27
private theorem box26277_0_gram25_checked : box26277_0_gram25.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_gram24_left = true :=
  Tree.checkToFrom_split_eq box26277_0_gram25_run box26277_0_gram25_left_eq box26277_0_gram25_right_eq box26277_0_gram26_checked box26277_0_gram27_checked

private def box26277_0_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram24_right.bind (run row26277Orientation.signs 32 0x90a690b4a0848073703287b184b1a061a4609650945094b780b790a697b596b5a165a084a083b57381738073a143a062b53287b184b1b6815041325065408430b130a5b980b7b38790b6a486a386a26565747364527381738073b53287b186b184b17640b230b130b38787b1873282b1b68154718261b270b640634071406140213084636072703286b13250b640764063405273b6726372607250415470b27032707640))).map Grid.toRows)
private def box26277_0_gram28_run0 : Option (Grid 12) := box26277_0_gram28_run0Rows.map Grid.ofRows
private theorem box26277_0_gram28_run0_eq : (box26277_0_gram24_right.bind (run row26277Orientation.signs 32 0x90a690b4a0848073703287b184b1a061a4609650945094b780b790a697b596b5a165a084a083b57381738073a143a062b53287b184b1b6815041325065408430b130a5b980b7b38790b6a486a386a26565747364527381738073b53287b186b184b17640b230b130b38787b1873282b1b68154718261b270b640634071406140213084636072703286b13250b640764063405273b6726372607250415470b27032707640)) = box26277_0_gram28_run0 := by decide +kernel

private def box26277_0_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram28_run0.bind (run row26277Orientation.signs 32 0x90a690b4a0848073703287b184b1a061a4609650945094b780b790a697b596b5a165a084a083b57381738073a143a062b53287b184b1b6815041325065408430b130a5b980b7b38790b6a486a386a26565747364527381738073b53287b186b184b17640))).map Grid.toRows)
private def box26277_0_gram28_run32 : Option (Grid 12) := box26277_0_gram28_run32Rows.map Grid.ofRows
private theorem box26277_0_gram28_run32_eq : (box26277_0_gram28_run0.bind (run row26277Orientation.signs 32 0x90a690b4a0848073703287b184b1a061a4609650945094b780b790a697b596b5a165a084a083b57381738073a143a062b53287b184b1b6815041325065408430b130a5b980b7b38790b6a486a386a26565747364527381738073b53287b186b184b17640)) = box26277_0_gram28_run32 := by decide +kernel

private def box26277_0_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_0_gram28_run32.bind (run row26277Orientation.signs 18 0x90a690b4a0848073703287b184b1a061a4609650945094b780b790a697b596b5a165a084))).map Grid.toRows)
private def box26277_0_gram28_run64 : Option (Grid 12) := box26277_0_gram28_run64Rows.map Grid.ofRows
private theorem box26277_0_gram28_run64_eq : (box26277_0_gram28_run32.bind (run row26277Orientation.signs 18 0x90a690b4a0848073703287b184b1a061a4609650945094b780b790a697b596b5a165a084)) = box26277_0_gram28_run64 := by decide +kernel

private theorem box26277_0_gram28_run : box26277_0_gram24_right.bind (run row26277Orientation.signs 82 0x90a690b4a0848073703287b184b1a061a4609650945094b780b790a697b596b5a165a084a083b57381738073a143a062b53287b184b1b6815041325065408430b130a5b980b7b38790b6a486a386a26565747364527381738073b53287b186b184b17640b230b130b38787b1873282b1b68154718261b270b640634071406140213084636072703286b13250b640764063405273b6726372607250415470b27032707640) = box26277_0_gram28_run64 :=
  run_from_eq row26277Orientation.signs 32 50 0x90a690b4a0848073703287b184b1a061a4609650945094b780b790a697b596b5a165a084a083b57381738073a143a062b53287b184b1b6815041325065408430b130a5b980b7b38790b6a486a386a26565747364527381738073b53287b186b184b17640b230b130b38787b1873282b1b68154718261b270b640634071406140213084636072703286b13250b640764063405273b6726372607250415470b27032707640 box26277_0_gram28_run0_eq (run_from_eq row26277Orientation.signs 32 18 0x90a690b4a0848073703287b184b1a061a4609650945094b780b790a697b596b5a165a084a083b57381738073a143a062b53287b184b1b6815041325065408430b130a5b980b7b38790b6a486a386a26565747364527381738073b53287b186b184b17640 box26277_0_gram28_run32_eq (box26277_0_gram28_run64_eq))

def box26277_0_gram28 : Tree 12 := .close 82 0x90a690b4a0848073703287b184b1a061a4609650945094b780b790a697b596b5a165a084a083b57381738073a143a062b53287b184b1b6815041325065408430b130a5b980b7b38790b6a486a386a26565747364527381738073b53287b186b184b17640b230b130b38787b1873282b1b68154718261b270b640634071406140213084636072703286b13250b640764063405273b6726372607250415470b27032707640
private theorem box26277_0_gram28_checked : box26277_0_gram28.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_gram24_right = true :=
  Tree.checkToFrom_close_eq box26277_0_gram28_run (by decide +kernel)

def box26277_0_gram24 : Tree 12 := .split 6 0x73b8b340b341b140b130b320 0 7 (106481440280073) box26277_0_gram25 box26277_0_gram28
private theorem box26277_0_gram24_checked : box26277_0_gram24.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_gram20_right = true :=
  Tree.checkToFrom_split_eq box26277_0_gram24_run box26277_0_gram24_left_eq box26277_0_gram24_right_eq box26277_0_gram25_checked box26277_0_gram28_checked

def box26277_0_gram20 : Tree 12 := .split 4 0x7032547032707640 0 11 (168113087188638) box26277_0_gram21 box26277_0_gram24
private theorem box26277_0_gram20_checked : box26277_0_gram20.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box26277_0_gram20_run box26277_0_gram20_left_eq box26277_0_gram20_right_eq box26277_0_gram21_checked box26277_0_gram24_checked

def box26277_0_gram14 : Tree 12 := .split 0 0x0 0 7 (76557402444852) box26277_0_gram15 box26277_0_gram20
private theorem box26277_0_gram14_checked : box26277_0_gram14.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box26277_0_gram14_run box26277_0_gram14_left_eq box26277_0_gram14_right_eq box26277_0_gram15_checked box26277_0_gram20_checked

def box26277_0_gram4 : Tree 12 := .split 0 0x0 0 11 (132068855331831) box26277_0_gram5 box26277_0_gram14
private theorem box26277_0_gram4_checked : box26277_0_gram4.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box26277_0_gram4_run box26277_0_gram4_left_eq box26277_0_gram4_right_eq box26277_0_gram5_checked box26277_0_gram14_checked

def box26277_0_gram0 : Tree 12 := .split 4 0x5473715385315021 0 11 (59980391618217) box26277_0_gram1 box26277_0_gram4
private theorem box26277_0_gram0_checked : box26277_0_gram0.checkToFrom row26277Orientation.signs (fun _ => false) box26277_0_start = true :=
  Tree.checkToFrom_split_eq box26277_0_gram0_run box26277_0_gram0_left_eq box26277_0_gram0_right_eq box26277_0_gram1_checked box26277_0_gram4_checked

def box26277_0 : CoherenceTree 12 := .box box26277_0_gram0

theorem box26277_0_checked : box26277_0.withAngles row26277Pattern row26277Orientation.signs row26277Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26277Pattern) (s := row26277Orientation.signs) (cuts := row26277Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box26277_0_gram0)
    box26277_0_start_eq box26277_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
