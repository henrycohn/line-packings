module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box09.Bounds

/-! # Gram checks for row 26277 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26277_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram6_left.bind (run row26277Orientation.signs 3 0xb130b273b340))).map Grid.toRows)
private def box26277_9_gram7_run0 : Option (Grid 12) := box26277_9_gram7_run0Rows.map Grid.ofRows
private theorem box26277_9_gram7_run0_eq : (box26277_9_gram6_left.bind (run row26277Orientation.signs 3 0xb130b273b340)) = box26277_9_gram7_run0 := by decide +kernel

private theorem box26277_9_gram7_run : box26277_9_gram6_left.bind (run row26277Orientation.signs 3 0xb130b273b340) = box26277_9_gram7_run0 :=
  box26277_9_gram7_run0_eq

private def box26277_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram7_run0 0 0 0 7 (80480235959032) false).map Grid.toRows)
private def box26277_9_gram7_left : Option (Grid 12) := box26277_9_gram7_leftRows.map Grid.ofRows
private theorem box26277_9_gram7_left_eq : splitChild? row26277Orientation.signs box26277_9_gram7_run0 0 0 0 7 (80480235959032) false = box26277_9_gram7_left := by decide +kernel

private def box26277_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram7_run0 0 0 0 7 (80480235959032) true).map Grid.toRows)
private def box26277_9_gram7_right : Option (Grid 12) := box26277_9_gram7_rightRows.map Grid.ofRows
private theorem box26277_9_gram7_right_eq : splitChild? row26277Orientation.signs box26277_9_gram7_run0 0 0 0 7 (80480235959032) true = box26277_9_gram7_right := by decide +kernel

private theorem box26277_9_gram8_run : box26277_9_gram7_left.bind (run row26277Orientation.signs 0 0x0) = box26277_9_gram7_left :=
  run_from_zero row26277Orientation.signs 0 box26277_9_gram7_left

private def box26277_9_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram7_left 0 0 0 11 (107506071887657) false).map Grid.toRows)
private def box26277_9_gram8_left : Option (Grid 12) := box26277_9_gram8_leftRows.map Grid.ofRows
private theorem box26277_9_gram8_left_eq : splitChild? row26277Orientation.signs box26277_9_gram7_left 0 0 0 11 (107506071887657) false = box26277_9_gram8_left := by decide +kernel

private def box26277_9_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram7_left 0 0 0 11 (107506071887657) true).map Grid.toRows)
private def box26277_9_gram8_right : Option (Grid 12) := box26277_9_gram8_rightRows.map Grid.ofRows
private theorem box26277_9_gram8_right_eq : splitChild? row26277Orientation.signs box26277_9_gram7_left 0 0 0 11 (107506071887657) true = box26277_9_gram8_right := by decide +kernel

private def box26277_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram8_left.bind (run row26277Orientation.signs 17 0x804384b0804384b0804384b0804384b0804384b0804384b050b780b3b541b340b140))).map Grid.toRows)
private def box26277_9_gram9_run0 : Option (Grid 12) := box26277_9_gram9_run0Rows.map Grid.ofRows
private theorem box26277_9_gram9_run0_eq : (box26277_9_gram8_left.bind (run row26277Orientation.signs 17 0x804384b0804384b0804384b0804384b0804384b0804384b050b780b3b541b340b140)) = box26277_9_gram9_run0 := by decide +kernel

private theorem box26277_9_gram9_run : box26277_9_gram8_left.bind (run row26277Orientation.signs 17 0x804384b0804384b0804384b0804384b0804384b0804384b050b780b3b541b340b140) = box26277_9_gram9_run0 :=
  box26277_9_gram9_run0_eq

private def box26277_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram9_run0 0 0 0 7 (51898821410473) false).map Grid.toRows)
private def box26277_9_gram9_left : Option (Grid 12) := box26277_9_gram9_leftRows.map Grid.ofRows
private theorem box26277_9_gram9_left_eq : splitChild? row26277Orientation.signs box26277_9_gram9_run0 0 0 0 7 (51898821410473) false = box26277_9_gram9_left := by decide +kernel

private def box26277_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram9_run0 0 0 0 7 (51898821410473) true).map Grid.toRows)
private def box26277_9_gram9_right : Option (Grid 12) := box26277_9_gram9_rightRows.map Grid.ofRows
private theorem box26277_9_gram9_right_eq : splitChild? row26277Orientation.signs box26277_9_gram9_run0 0 0 0 7 (51898821410473) true = box26277_9_gram9_right := by decide +kernel

private def box26277_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram9_left.bind (run row26277Orientation.signs 32 0x7185857381435341843187b08430541085b780b78175857381438043b041504187b084b05470b140843085b780b750b7b1758043b571b54187b084b0b4705470734071407130))).map Grid.toRows)
private def box26277_9_gram10_run0 : Option (Grid 12) := box26277_9_gram10_run0Rows.map Grid.ofRows
private theorem box26277_9_gram10_run0_eq : (box26277_9_gram9_left.bind (run row26277Orientation.signs 32 0x7185857381435341843187b08430541085b780b78175857381438043b041504187b084b05470b140843085b780b750b7b1758043b571b54187b084b0b4705470734071407130)) = box26277_9_gram10_run0 := by decide +kernel

private def box26277_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram10_run0.bind (run row26277Orientation.signs 3 0x718585738143))).map Grid.toRows)
private def box26277_9_gram10_run32 : Option (Grid 12) := box26277_9_gram10_run32Rows.map Grid.ofRows
private theorem box26277_9_gram10_run32_eq : (box26277_9_gram10_run0.bind (run row26277Orientation.signs 3 0x718585738143)) = box26277_9_gram10_run32 := by decide +kernel

private theorem box26277_9_gram10_run : box26277_9_gram9_left.bind (run row26277Orientation.signs 35 0x7185857381435341843187b08430541085b780b78175857381438043b041504187b084b05470b140843085b780b750b7b1758043b571b54187b084b0b4705470734071407130) = box26277_9_gram10_run32 :=
  run_from_eq row26277Orientation.signs 32 3 0x7185857381435341843187b08430541085b780b78175857381438043b041504187b084b05470b140843085b780b750b7b1758043b571b54187b084b0b4705470734071407130 box26277_9_gram10_run0_eq (box26277_9_gram10_run32_eq)

def box26277_9_gram10 : Tree 12 := .close 35 0x7185857381435341843187b08430541085b780b78175857381438043b041504187b084b05470b140843085b780b750b7b1758043b571b54187b084b0b4705470734071407130
private theorem box26277_9_gram10_checked : box26277_9_gram10.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box26277_9_gram10_run (by decide +kernel)

private def box26277_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram9_right.bind (run row26277Orientation.signs 26 0x908798b597b590b5857387538543804384b154b1b54153415470b140b410541085b750b7b175b541504187b05470734071407130))).map Grid.toRows)
private def box26277_9_gram11_run0 : Option (Grid 12) := box26277_9_gram11_run0Rows.map Grid.ofRows
private theorem box26277_9_gram11_run0_eq : (box26277_9_gram9_right.bind (run row26277Orientation.signs 26 0x908798b597b590b5857387538543804384b154b1b54153415470b140b410541085b750b7b175b541504187b05470734071407130)) = box26277_9_gram11_run0 := by decide +kernel

private theorem box26277_9_gram11_run : box26277_9_gram9_right.bind (run row26277Orientation.signs 26 0x908798b597b590b5857387538543804384b154b1b54153415470b140b410541085b750b7b175b541504187b05470734071407130) = box26277_9_gram11_run0 :=
  box26277_9_gram11_run0_eq

def box26277_9_gram11 : Tree 12 := .close 26 0x908798b597b590b5857387538543804384b154b1b54153415470b140b410541085b750b7b175b541504187b05470734071407130
private theorem box26277_9_gram11_checked : box26277_9_gram11.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box26277_9_gram11_run (by decide +kernel)

def box26277_9_gram9 : Tree 12 := .split 17 0x804384b0804384b0804384b0804384b0804384b0804384b050b780b3b541b340b140 0 7 (51898821410473) box26277_9_gram10 box26277_9_gram11
private theorem box26277_9_gram9_checked : box26277_9_gram9.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram8_left = true :=
  Tree.checkToFrom_split_eq box26277_9_gram9_run box26277_9_gram9_left_eq box26277_9_gram9_right_eq box26277_9_gram10_checked box26277_9_gram11_checked

private def box26277_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram8_right.bind (run row26277Orientation.signs 28 0x80b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b0804384b080b7804387b084b0804384b080b787b080b3b340))).map Grid.toRows)
private def box26277_9_gram12_run0 : Option (Grid 12) := box26277_9_gram12_run0Rows.map Grid.ofRows
private theorem box26277_9_gram12_run0_eq : (box26277_9_gram8_right.bind (run row26277Orientation.signs 28 0x80b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b0804384b080b7804387b084b0804384b080b787b080b3b340)) = box26277_9_gram12_run0 := by decide +kernel

private theorem box26277_9_gram12_run : box26277_9_gram8_right.bind (run row26277Orientation.signs 28 0x80b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b0804384b080b7804387b084b0804384b080b787b080b3b340) = box26277_9_gram12_run0 :=
  box26277_9_gram12_run0_eq

private def box26277_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram12_run0 0 0 0 7 (51898821410473) false).map Grid.toRows)
private def box26277_9_gram12_left : Option (Grid 12) := box26277_9_gram12_leftRows.map Grid.ofRows
private theorem box26277_9_gram12_left_eq : splitChild? row26277Orientation.signs box26277_9_gram12_run0 0 0 0 7 (51898821410473) false = box26277_9_gram12_left := by decide +kernel

private def box26277_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram12_run0 0 0 0 7 (51898821410473) true).map Grid.toRows)
private def box26277_9_gram12_right : Option (Grid 12) := box26277_9_gram12_rightRows.map Grid.ofRows
private theorem box26277_9_gram12_right_eq : splitChild? row26277Orientation.signs box26277_9_gram12_run0 0 0 0 7 (51898821410473) true = box26277_9_gram12_right := by decide +kernel

private def box26277_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram12_left.bind (run row26277Orientation.signs 18 0xb074b083b480b4708470b3707340843070b880b7804387b084b080b7804387b084b0b470))).map Grid.toRows)
private def box26277_9_gram13_run0 : Option (Grid 12) := box26277_9_gram13_run0Rows.map Grid.ofRows
private theorem box26277_9_gram13_run0_eq : (box26277_9_gram12_left.bind (run row26277Orientation.signs 18 0xb074b083b480b4708470b3707340843070b880b7804387b084b080b7804387b084b0b470)) = box26277_9_gram13_run0 := by decide +kernel

private theorem box26277_9_gram13_run : box26277_9_gram12_left.bind (run row26277Orientation.signs 18 0xb074b083b480b4708470b3707340843070b880b7804387b084b080b7804387b084b0b470) = box26277_9_gram13_run0 :=
  box26277_9_gram13_run0_eq

def box26277_9_gram13 : Tree 12 := .close 18 0xb074b083b480b4708470b3707340843070b880b7804387b084b080b7804387b084b0b470
private theorem box26277_9_gram13_checked : box26277_9_gram13.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box26277_9_gram13_run (by decide +kernel)

private def box26277_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram12_right.bind (run row26277Orientation.signs 23 0x80b7b175804387b084b080b7804387b084b080b780439051b541504187b084b0b1408043547184b0b47071407130))).map Grid.toRows)
private def box26277_9_gram14_run0 : Option (Grid 12) := box26277_9_gram14_run0Rows.map Grid.ofRows
private theorem box26277_9_gram14_run0_eq : (box26277_9_gram12_right.bind (run row26277Orientation.signs 23 0x80b7b175804387b084b080b7804387b084b080b780439051b541504187b084b0b1408043547184b0b47071407130)) = box26277_9_gram14_run0 := by decide +kernel

private theorem box26277_9_gram14_run : box26277_9_gram12_right.bind (run row26277Orientation.signs 23 0x80b7b175804387b084b080b7804387b084b080b780439051b541504187b084b0b1408043547184b0b47071407130) = box26277_9_gram14_run0 :=
  box26277_9_gram14_run0_eq

private def box26277_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram14_run0 0 0 0 11 (124168766941021) false).map Grid.toRows)
private def box26277_9_gram14_left : Option (Grid 12) := box26277_9_gram14_leftRows.map Grid.ofRows
private theorem box26277_9_gram14_left_eq : splitChild? row26277Orientation.signs box26277_9_gram14_run0 0 0 0 11 (124168766941021) false = box26277_9_gram14_left := by decide +kernel

private def box26277_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram14_run0 0 0 0 11 (124168766941021) true).map Grid.toRows)
private def box26277_9_gram14_right : Option (Grid 12) := box26277_9_gram14_rightRows.map Grid.ofRows
private theorem box26277_9_gram14_right_eq : splitChild? row26277Orientation.signs box26277_9_gram14_run0 0 0 0 11 (124168766941021) true = box26277_9_gram14_right := by decide +kernel

private def box26277_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram14_left.bind (run row26277Orientation.signs 31 0x8751714085b970b898b797858175857381438043534187b084b0987054708430541073b885b790b780b750b797b58043b541b34187b084b0b470b140b410))).map Grid.toRows)
private def box26277_9_gram15_run0 : Option (Grid 12) := box26277_9_gram15_run0Rows.map Grid.ofRows
private theorem box26277_9_gram15_run0_eq : (box26277_9_gram14_left.bind (run row26277Orientation.signs 31 0x8751714085b970b898b797858175857381438043534187b084b0987054708430541073b885b790b780b750b797b58043b541b34187b084b0b470b140b410)) = box26277_9_gram15_run0 := by decide +kernel

private theorem box26277_9_gram15_run : box26277_9_gram14_left.bind (run row26277Orientation.signs 31 0x8751714085b970b898b797858175857381438043534187b084b0987054708430541073b885b790b780b750b797b58043b541b34187b084b0b470b140b410) = box26277_9_gram15_run0 :=
  box26277_9_gram15_run0_eq

def box26277_9_gram15 : Tree 12 := .close 31 0x8751714085b970b898b797858175857381438043534187b084b0987054708430541073b885b790b780b750b797b58043b541b34187b084b0b470b140b410
private theorem box26277_9_gram15_checked : box26277_9_gram15.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram14_left = true :=
  Tree.checkToFrom_close_eq box26277_9_gram15_run (by decide +kernel)

private def box26277_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram14_right.bind (run row26277Orientation.signs 11 0xb38787b08740b3407340843080b7804387b084b0b470))).map Grid.toRows)
private def box26277_9_gram16_run0 : Option (Grid 12) := box26277_9_gram16_run0Rows.map Grid.ofRows
private theorem box26277_9_gram16_run0_eq : (box26277_9_gram14_right.bind (run row26277Orientation.signs 11 0xb38787b08740b3407340843080b7804387b084b0b470)) = box26277_9_gram16_run0 := by decide +kernel

private theorem box26277_9_gram16_run : box26277_9_gram14_right.bind (run row26277Orientation.signs 11 0xb38787b08740b3407340843080b7804387b084b0b470) = box26277_9_gram16_run0 :=
  box26277_9_gram16_run0_eq

def box26277_9_gram16 : Tree 12 := .close 11 0xb38787b08740b3407340843080b7804387b084b0b470
private theorem box26277_9_gram16_checked : box26277_9_gram16.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box26277_9_gram16_run (by decide +kernel)

def box26277_9_gram14 : Tree 12 := .split 23 0x80b7b175804387b084b080b7804387b084b080b780439051b541504187b084b0b1408043547184b0b47071407130 0 11 (124168766941021) box26277_9_gram15 box26277_9_gram16
private theorem box26277_9_gram14_checked : box26277_9_gram14.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box26277_9_gram14_run box26277_9_gram14_left_eq box26277_9_gram14_right_eq box26277_9_gram15_checked box26277_9_gram16_checked

def box26277_9_gram12 : Tree 12 := .split 28 0x80b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b0804384b080b7804387b084b0804384b080b787b080b3b340 0 7 (51898821410473) box26277_9_gram13 box26277_9_gram14
private theorem box26277_9_gram12_checked : box26277_9_gram12.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram8_right = true :=
  Tree.checkToFrom_split_eq box26277_9_gram12_run box26277_9_gram12_left_eq box26277_9_gram12_right_eq box26277_9_gram13_checked box26277_9_gram14_checked

def box26277_9_gram8 : Tree 12 := .split 0 0x0 0 11 (107506071887657) box26277_9_gram9 box26277_9_gram12
private theorem box26277_9_gram8_checked : box26277_9_gram8.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram7_left = true :=
  Tree.checkToFrom_split_eq box26277_9_gram8_run box26277_9_gram8_left_eq box26277_9_gram8_right_eq box26277_9_gram9_checked box26277_9_gram12_checked

private def box26277_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram7_right.bind (run row26277Orientation.signs 6 0xb67260725470b27032707640))).map Grid.toRows)
private def box26277_9_gram17_run0 : Option (Grid 12) := box26277_9_gram17_run0Rows.map Grid.ofRows
private theorem box26277_9_gram17_run0_eq : (box26277_9_gram7_right.bind (run row26277Orientation.signs 6 0xb67260725470b27032707640)) = box26277_9_gram17_run0 := by decide +kernel

private theorem box26277_9_gram17_run : box26277_9_gram7_right.bind (run row26277Orientation.signs 6 0xb67260725470b27032707640) = box26277_9_gram17_run0 :=
  box26277_9_gram17_run0_eq

private def box26277_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram17_run0 0 0 0 11 (107506071887657) false).map Grid.toRows)
private def box26277_9_gram17_left : Option (Grid 12) := box26277_9_gram17_leftRows.map Grid.ofRows
private theorem box26277_9_gram17_left_eq : splitChild? row26277Orientation.signs box26277_9_gram17_run0 0 0 0 11 (107506071887657) false = box26277_9_gram17_left := by decide +kernel

private def box26277_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram17_run0 0 0 0 11 (107506071887657) true).map Grid.toRows)
private def box26277_9_gram17_right : Option (Grid 12) := box26277_9_gram17_rightRows.map Grid.ofRows
private theorem box26277_9_gram17_right_eq : splitChild? row26277Orientation.signs box26277_9_gram17_run0 0 0 0 11 (107506071887657) true = box26277_9_gram17_right := by decide +kernel

private def box26277_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram17_left.bind (run row26277Orientation.signs 3 0x7032b541b140))).map Grid.toRows)
private def box26277_9_gram18_run0 : Option (Grid 12) := box26277_9_gram18_run0Rows.map Grid.ofRows
private theorem box26277_9_gram18_run0_eq : (box26277_9_gram17_left.bind (run row26277Orientation.signs 3 0x7032b541b140)) = box26277_9_gram18_run0 := by decide +kernel

private theorem box26277_9_gram18_run : box26277_9_gram17_left.bind (run row26277Orientation.signs 3 0x7032b541b140) = box26277_9_gram18_run0 :=
  box26277_9_gram18_run0_eq

private def box26277_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram18_run0 0 0 0 7 (106979321788011) false).map Grid.toRows)
private def box26277_9_gram18_left : Option (Grid 12) := box26277_9_gram18_leftRows.map Grid.ofRows
private theorem box26277_9_gram18_left_eq : splitChild? row26277Orientation.signs box26277_9_gram18_run0 0 0 0 7 (106979321788011) false = box26277_9_gram18_left := by decide +kernel

private def box26277_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram18_run0 0 0 0 7 (106979321788011) true).map Grid.toRows)
private def box26277_9_gram18_right : Option (Grid 12) := box26277_9_gram18_rightRows.map Grid.ofRows
private theorem box26277_9_gram18_right_eq : splitChild? row26277Orientation.signs box26277_9_gram18_run0 0 0 0 7 (106979321788011) true = box26277_9_gram18_right := by decide +kernel

private def box26277_9_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram18_left.bind (run row26277Orientation.signs 5 0xb041b410b175b4707140))).map Grid.toRows)
private def box26277_9_gram19_run0 : Option (Grid 12) := box26277_9_gram19_run0Rows.map Grid.ofRows
private theorem box26277_9_gram19_run0_eq : (box26277_9_gram18_left.bind (run row26277Orientation.signs 5 0xb041b410b175b4707140)) = box26277_9_gram19_run0 := by decide +kernel

private theorem box26277_9_gram19_run : box26277_9_gram18_left.bind (run row26277Orientation.signs 5 0xb041b410b175b4707140) = box26277_9_gram19_run0 :=
  box26277_9_gram19_run0_eq

def box26277_9_gram19 : Tree 12 := .close 5 0xb041b410b175b4707140
private theorem box26277_9_gram19_checked : box26277_9_gram19.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram18_left = true :=
  Tree.checkToFrom_close_eq box26277_9_gram19_run (by decide +kernel)

private def box26277_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram18_right.bind (run row26277Orientation.signs 7 0xb310b17571b4b074b470b3707140))).map Grid.toRows)
private def box26277_9_gram20_run0 : Option (Grid 12) := box26277_9_gram20_run0Rows.map Grid.ofRows
private theorem box26277_9_gram20_run0_eq : (box26277_9_gram18_right.bind (run row26277Orientation.signs 7 0xb310b17571b4b074b470b3707140)) = box26277_9_gram20_run0 := by decide +kernel

private theorem box26277_9_gram20_run : box26277_9_gram18_right.bind (run row26277Orientation.signs 7 0xb310b17571b4b074b470b3707140) = box26277_9_gram20_run0 :=
  box26277_9_gram20_run0_eq

def box26277_9_gram20 : Tree 12 := .close 7 0xb310b17571b4b074b470b3707140
private theorem box26277_9_gram20_checked : box26277_9_gram20.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box26277_9_gram20_run (by decide +kernel)

def box26277_9_gram18 : Tree 12 := .split 3 0x7032b541b140 0 7 (106979321788011) box26277_9_gram19 box26277_9_gram20
private theorem box26277_9_gram18_checked : box26277_9_gram18.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box26277_9_gram18_run box26277_9_gram18_left_eq box26277_9_gram18_right_eq box26277_9_gram19_checked box26277_9_gram20_checked

private def box26277_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram17_right.bind (run row26277Orientation.signs 17 0x804384b0804384b0804384b0804384b0804384b0804384b0807380b3b541b340b140))).map Grid.toRows)
private def box26277_9_gram21_run0 : Option (Grid 12) := box26277_9_gram21_run0Rows.map Grid.ofRows
private theorem box26277_9_gram21_run0_eq : (box26277_9_gram17_right.bind (run row26277Orientation.signs 17 0x804384b0804384b0804384b0804384b0804384b0804384b0807380b3b541b340b140)) = box26277_9_gram21_run0 := by decide +kernel

private theorem box26277_9_gram21_run : box26277_9_gram17_right.bind (run row26277Orientation.signs 17 0x804384b0804384b0804384b0804384b0804384b0804384b0807380b3b541b340b140) = box26277_9_gram21_run0 :=
  box26277_9_gram21_run0_eq

private def box26277_9_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram21_run0 0 0 0 7 (107068169988378) false).map Grid.toRows)
private def box26277_9_gram21_left : Option (Grid 12) := box26277_9_gram21_leftRows.map Grid.ofRows
private theorem box26277_9_gram21_left_eq : splitChild? row26277Orientation.signs box26277_9_gram21_run0 0 0 0 7 (107068169988378) false = box26277_9_gram21_left := by decide +kernel

private def box26277_9_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_9_gram21_run0 0 0 0 7 (107068169988378) true).map Grid.toRows)
private def box26277_9_gram21_right : Option (Grid 12) := box26277_9_gram21_rightRows.map Grid.ofRows
private theorem box26277_9_gram21_right_eq : splitChild? row26277Orientation.signs box26277_9_gram21_run0 0 0 0 7 (107068169988378) true = box26277_9_gram21_right := by decide +kernel

private def box26277_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram21_left.bind (run row26277Orientation.signs 32 0x938798a6739598759375967497b39753875386b194b185b993b891b896a894b793b798738173975387b193b893b79785987385738173975387b186b1b6819871b341b13093b885b793b7b38797b5b57387b186b19871b341b130b38797b5b573817387b1b341b130b38791656574817387b15470b640764050b7b17581736072547187b0764073407140))).map Grid.toRows)
private def box26277_9_gram22_run0 : Option (Grid 12) := box26277_9_gram22_run0Rows.map Grid.ofRows
private theorem box26277_9_gram22_run0_eq : (box26277_9_gram21_left.bind (run row26277Orientation.signs 32 0x938798a6739598759375967497b39753875386b194b185b993b891b896a894b793b798738173975387b193b893b79785987385738173975387b186b1b6819871b341b13093b885b793b7b38797b5b57387b186b19871b341b130b38797b5b573817387b1b341b130b38791656574817387b15470b640764050b7b17581736072547187b0764073407140)) = box26277_9_gram22_run0 := by decide +kernel

private def box26277_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram22_run0.bind (run row26277Orientation.signs 32 0x938798a6739598759375967497b39753875386b194b185b993b891b896a894b793b798738173975387b193b893b79785987385738173975387b186b1b6819871b341b13093b885b793b7))).map Grid.toRows)
private def box26277_9_gram22_run32 : Option (Grid 12) := box26277_9_gram22_run32Rows.map Grid.ofRows
private theorem box26277_9_gram22_run32_eq : (box26277_9_gram22_run0.bind (run row26277Orientation.signs 32 0x938798a6739598759375967497b39753875386b194b185b993b891b896a894b793b798738173975387b193b893b79785987385738173975387b186b1b6819871b341b13093b885b793b7)) = box26277_9_gram22_run32 := by decide +kernel

private def box26277_9_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram22_run32.bind (run row26277Orientation.signs 5 0x938798a6739598759375))).map Grid.toRows)
private def box26277_9_gram22_run64 : Option (Grid 12) := box26277_9_gram22_run64Rows.map Grid.ofRows
private theorem box26277_9_gram22_run64_eq : (box26277_9_gram22_run32.bind (run row26277Orientation.signs 5 0x938798a6739598759375)) = box26277_9_gram22_run64 := by decide +kernel

private theorem box26277_9_gram22_run : box26277_9_gram21_left.bind (run row26277Orientation.signs 69 0x938798a6739598759375967497b39753875386b194b185b993b891b896a894b793b798738173975387b193b893b79785987385738173975387b186b1b6819871b341b13093b885b793b7b38797b5b57387b186b19871b341b130b38797b5b573817387b1b341b130b38791656574817387b15470b640764050b7b17581736072547187b0764073407140) = box26277_9_gram22_run64 :=
  run_from_eq row26277Orientation.signs 32 37 0x938798a6739598759375967497b39753875386b194b185b993b891b896a894b793b798738173975387b193b893b79785987385738173975387b186b1b6819871b341b13093b885b793b7b38797b5b57387b186b19871b341b130b38797b5b573817387b1b341b130b38791656574817387b15470b640764050b7b17581736072547187b0764073407140 box26277_9_gram22_run0_eq (run_from_eq row26277Orientation.signs 32 5 0x938798a6739598759375967497b39753875386b194b185b993b891b896a894b793b798738173975387b193b893b79785987385738173975387b186b1b6819871b341b13093b885b793b7 box26277_9_gram22_run32_eq (box26277_9_gram22_run64_eq))

def box26277_9_gram22 : Tree 12 := .close 69 0x938798a6739598759375967497b39753875386b194b185b993b891b896a894b793b798738173975387b193b893b79785987385738173975387b186b1b6819871b341b13093b885b793b7b38797b5b57387b186b19871b341b130b38797b5b573817387b1b341b130b38791656574817387b15470b640764050b7b17581736072547187b0764073407140
private theorem box26277_9_gram22_checked : box26277_9_gram22.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram21_left = true :=
  Tree.checkToFrom_close_eq box26277_9_gram22_run (by decide +kernel)

private def box26277_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram21_right.bind (run row26277Orientation.signs 32 0x90a6a09590b490536072a0629451b470a56096507640654093b891b896a8b38790a6b375b175a26590b4a0847364a0835273814380436072a062703287b196b186b1b681987184b0b470325076407140843094b793b7a48697b5a2659165527381438043703287b186b1b681b54187b086b084b03250b64065406340b140614084306310b175657480737153607253415041b4705470764071407320))).map Grid.toRows)
private def box26277_9_gram23_run0 : Option (Grid 12) := box26277_9_gram23_run0Rows.map Grid.ofRows
private theorem box26277_9_gram23_run0_eq : (box26277_9_gram21_right.bind (run row26277Orientation.signs 32 0x90a6a09590b490536072a0629451b470a56096507640654093b891b896a8b38790a6b375b175a26590b4a0847364a0835273814380436072a062703287b196b186b1b681987184b0b470325076407140843094b793b7a48697b5a2659165527381438043703287b186b1b681b54187b086b084b03250b64065406340b140614084306310b175657480737153607253415041b4705470764071407320)) = box26277_9_gram23_run0 := by decide +kernel

private def box26277_9_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram23_run0.bind (run row26277Orientation.signs 32 0x90a6a09590b490536072a0629451b470a56096507640654093b891b896a8b38790a6b375b175a26590b4a0847364a0835273814380436072a062703287b196b186b1b681987184b0b470325076407140843094b793b7a48697b5a265))).map Grid.toRows)
private def box26277_9_gram23_run32 : Option (Grid 12) := box26277_9_gram23_run32Rows.map Grid.ofRows
private theorem box26277_9_gram23_run32_eq : (box26277_9_gram23_run0.bind (run row26277Orientation.signs 32 0x90a6a09590b490536072a0629451b470a56096507640654093b891b896a8b38790a6b375b175a26590b4a0847364a0835273814380436072a062703287b196b186b1b681987184b0b470325076407140843094b793b7a48697b5a265)) = box26277_9_gram23_run32 := by decide +kernel

private def box26277_9_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_9_gram23_run32.bind (run row26277Orientation.signs 14 0x90a6a09590b490536072a0629451b470a56096507640654093b891b8))).map Grid.toRows)
private def box26277_9_gram23_run64 : Option (Grid 12) := box26277_9_gram23_run64Rows.map Grid.ofRows
private theorem box26277_9_gram23_run64_eq : (box26277_9_gram23_run32.bind (run row26277Orientation.signs 14 0x90a6a09590b490536072a0629451b470a56096507640654093b891b8)) = box26277_9_gram23_run64 := by decide +kernel

private theorem box26277_9_gram23_run : box26277_9_gram21_right.bind (run row26277Orientation.signs 78 0x90a6a09590b490536072a0629451b470a56096507640654093b891b896a8b38790a6b375b175a26590b4a0847364a0835273814380436072a062703287b196b186b1b681987184b0b470325076407140843094b793b7a48697b5a2659165527381438043703287b186b1b681b54187b086b084b03250b64065406340b140614084306310b175657480737153607253415041b4705470764071407320) = box26277_9_gram23_run64 :=
  run_from_eq row26277Orientation.signs 32 46 0x90a6a09590b490536072a0629451b470a56096507640654093b891b896a8b38790a6b375b175a26590b4a0847364a0835273814380436072a062703287b196b186b1b681987184b0b470325076407140843094b793b7a48697b5a2659165527381438043703287b186b1b681b54187b086b084b03250b64065406340b140614084306310b175657480737153607253415041b4705470764071407320 box26277_9_gram23_run0_eq (run_from_eq row26277Orientation.signs 32 14 0x90a6a09590b490536072a0629451b470a56096507640654093b891b896a8b38790a6b375b175a26590b4a0847364a0835273814380436072a062703287b196b186b1b681987184b0b470325076407140843094b793b7a48697b5a265 box26277_9_gram23_run32_eq (box26277_9_gram23_run64_eq))

def box26277_9_gram23 : Tree 12 := .close 78 0x90a6a09590b490536072a0629451b470a56096507640654093b891b896a8b38790a6b375b175a26590b4a0847364a0835273814380436072a062703287b196b186b1b681987184b0b470325076407140843094b793b7a48697b5a2659165527381438043703287b186b1b681b54187b086b084b03250b64065406340b140614084306310b175657480737153607253415041b4705470764071407320
private theorem box26277_9_gram23_checked : box26277_9_gram23.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram21_right = true :=
  Tree.checkToFrom_close_eq box26277_9_gram23_run (by decide +kernel)

def box26277_9_gram21 : Tree 12 := .split 17 0x804384b0804384b0804384b0804384b0804384b0804384b0807380b3b541b340b140 0 7 (107068169988378) box26277_9_gram22 box26277_9_gram23
private theorem box26277_9_gram21_checked : box26277_9_gram21.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box26277_9_gram21_run box26277_9_gram21_left_eq box26277_9_gram21_right_eq box26277_9_gram22_checked box26277_9_gram23_checked

def box26277_9_gram17 : Tree 12 := .split 6 0xb67260725470b27032707640 0 11 (107506071887657) box26277_9_gram18 box26277_9_gram21
private theorem box26277_9_gram17_checked : box26277_9_gram17.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box26277_9_gram17_run box26277_9_gram17_left_eq box26277_9_gram17_right_eq box26277_9_gram18_checked box26277_9_gram21_checked

def box26277_9_gram7 : Tree 12 := .split 3 0xb130b273b340 0 7 (80480235959032) box26277_9_gram8 box26277_9_gram17
theorem box26277_9_gram7_checked : box26277_9_gram7.checkToFrom row26277Orientation.signs (fun _ => false) box26277_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box26277_9_gram7_run box26277_9_gram7_left_eq box26277_9_gram7_right_eq box26277_9_gram8_checked box26277_9_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
