module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box10.Bounds

/-! # Gram checks for row 26277 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26277_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram6_left.bind (run row26277Orientation.signs 3 0xb130b273b340))).map Grid.toRows)
private def box26277_10_gram7_run0 : Option (Grid 12) := box26277_10_gram7_run0Rows.map Grid.ofRows
private theorem box26277_10_gram7_run0_eq : (box26277_10_gram6_left.bind (run row26277Orientation.signs 3 0xb130b273b340)) = box26277_10_gram7_run0 := by decide +kernel

private theorem box26277_10_gram7_run : box26277_10_gram6_left.bind (run row26277Orientation.signs 3 0xb130b273b340) = box26277_10_gram7_run0 :=
  box26277_10_gram7_run0_eq

private def box26277_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram7_run0 0 0 0 7 (80900397867442) false).map Grid.toRows)
private def box26277_10_gram7_left : Option (Grid 12) := box26277_10_gram7_leftRows.map Grid.ofRows
private theorem box26277_10_gram7_left_eq : splitChild? row26277Orientation.signs box26277_10_gram7_run0 0 0 0 7 (80900397867442) false = box26277_10_gram7_left := by decide +kernel

private def box26277_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram7_run0 0 0 0 7 (80900397867442) true).map Grid.toRows)
private def box26277_10_gram7_right : Option (Grid 12) := box26277_10_gram7_rightRows.map Grid.ofRows
private theorem box26277_10_gram7_right_eq : splitChild? row26277Orientation.signs box26277_10_gram7_run0 0 0 0 7 (80900397867442) true = box26277_10_gram7_right := by decide +kernel

private def box26277_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram7_left.bind (run row26277Orientation.signs 3 0x807371407130))).map Grid.toRows)
private def box26277_10_gram8_run0 : Option (Grid 12) := box26277_10_gram8_run0Rows.map Grid.ofRows
private theorem box26277_10_gram8_run0_eq : (box26277_10_gram7_left.bind (run row26277Orientation.signs 3 0x807371407130)) = box26277_10_gram8_run0 := by decide +kernel

private theorem box26277_10_gram8_run : box26277_10_gram7_left.bind (run row26277Orientation.signs 3 0x807371407130) = box26277_10_gram8_run0 :=
  box26277_10_gram8_run0_eq

private def box26277_10_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram8_run0 0 0 0 11 (108846141775250) false).map Grid.toRows)
private def box26277_10_gram8_left : Option (Grid 12) := box26277_10_gram8_leftRows.map Grid.ofRows
private theorem box26277_10_gram8_left_eq : splitChild? row26277Orientation.signs box26277_10_gram8_run0 0 0 0 11 (108846141775250) false = box26277_10_gram8_left := by decide +kernel

private def box26277_10_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram8_run0 0 0 0 11 (108846141775250) true).map Grid.toRows)
private def box26277_10_gram8_right : Option (Grid 12) := box26277_10_gram8_rightRows.map Grid.ofRows
private theorem box26277_10_gram8_right_eq : splitChild? row26277Orientation.signs box26277_10_gram8_run0 0 0 0 11 (108846141775250) true = box26277_10_gram8_right := by decide +kernel

private def box26277_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram8_left.bind (run row26277Orientation.signs 15 0x804384b0804384b0804384b0804384b0804384b0b17580b3b541b340b140))).map Grid.toRows)
private def box26277_10_gram9_run0 : Option (Grid 12) := box26277_10_gram9_run0Rows.map Grid.ofRows
private theorem box26277_10_gram9_run0_eq : (box26277_10_gram8_left.bind (run row26277Orientation.signs 15 0x804384b0804384b0804384b0804384b0804384b0b17580b3b541b340b140)) = box26277_10_gram9_run0 := by decide +kernel

private theorem box26277_10_gram9_run : box26277_10_gram8_left.bind (run row26277Orientation.signs 15 0x804384b0804384b0804384b0804384b0804384b0b17580b3b541b340b140) = box26277_10_gram9_run0 :=
  box26277_10_gram9_run0_eq

private def box26277_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram9_run0 0 0 0 7 (52653058365846) false).map Grid.toRows)
private def box26277_10_gram9_left : Option (Grid 12) := box26277_10_gram9_leftRows.map Grid.ofRows
private theorem box26277_10_gram9_left_eq : splitChild? row26277Orientation.signs box26277_10_gram9_run0 0 0 0 7 (52653058365846) false = box26277_10_gram9_left := by decide +kernel

private def box26277_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram9_run0 0 0 0 7 (52653058365846) true).map Grid.toRows)
private def box26277_10_gram9_right : Option (Grid 12) := box26277_10_gram9_rightRows.map Grid.ofRows
private theorem box26277_10_gram9_right_eq : splitChild? row26277Orientation.signs box26277_10_gram9_run0 0 0 0 7 (52653058365846) true = box26277_10_gram9_right := by decide +kernel

private def box26277_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram9_left.bind (run row26277Orientation.signs 32 0x8751714085b970b898b79785718581758573814380435341b04187b084b09870b4708430541073b885b780b797b5b17590b4804394519051b541b341b041504187b084b05470b140541080b750b7b17591758043b571b54187b084b0b4707140))).map Grid.toRows)
private def box26277_10_gram10_run0 : Option (Grid 12) := box26277_10_gram10_run0Rows.map Grid.ofRows
private theorem box26277_10_gram10_run0_eq : (box26277_10_gram9_left.bind (run row26277Orientation.signs 32 0x8751714085b970b898b79785718581758573814380435341b04187b084b09870b4708430541073b885b780b797b5b17590b4804394519051b541b341b041504187b084b05470b140541080b750b7b17591758043b571b54187b084b0b4707140)) = box26277_10_gram10_run0 := by decide +kernel

private def box26277_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram10_run0.bind (run row26277Orientation.signs 16 0x8751714085b970b898b79785718581758573814380435341b04187b084b09870))).map Grid.toRows)
private def box26277_10_gram10_run32 : Option (Grid 12) := box26277_10_gram10_run32Rows.map Grid.ofRows
private theorem box26277_10_gram10_run32_eq : (box26277_10_gram10_run0.bind (run row26277Orientation.signs 16 0x8751714085b970b898b79785718581758573814380435341b04187b084b09870)) = box26277_10_gram10_run32 := by decide +kernel

private theorem box26277_10_gram10_run : box26277_10_gram9_left.bind (run row26277Orientation.signs 48 0x8751714085b970b898b79785718581758573814380435341b04187b084b09870b4708430541073b885b780b797b5b17590b4804394519051b541b341b041504187b084b05470b140541080b750b7b17591758043b571b54187b084b0b4707140) = box26277_10_gram10_run32 :=
  run_from_eq row26277Orientation.signs 32 16 0x8751714085b970b898b79785718581758573814380435341b04187b084b09870b4708430541073b885b780b797b5b17590b4804394519051b541b341b041504187b084b05470b140541080b750b7b17591758043b571b54187b084b0b4707140 box26277_10_gram10_run0_eq (box26277_10_gram10_run32_eq)

def box26277_10_gram10 : Tree 12 := .close 48 0x8751714085b970b898b79785718581758573814380435341b04187b084b09870b4708430541073b885b780b797b5b17590b4804394519051b541b341b041504187b084b05470b140541080b750b7b17591758043b571b54187b084b0b4707140
private theorem box26277_10_gram10_checked : box26277_10_gram10.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box26277_10_gram10_run (by decide +kernel)

private def box26277_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram9_right.bind (run row26277Orientation.signs 5 0x73b8b341b410b1757140))).map Grid.toRows)
private def box26277_10_gram11_run0 : Option (Grid 12) := box26277_10_gram11_run0Rows.map Grid.ofRows
private theorem box26277_10_gram11_run0_eq : (box26277_10_gram9_right.bind (run row26277Orientation.signs 5 0x73b8b341b410b1757140)) = box26277_10_gram11_run0 := by decide +kernel

private theorem box26277_10_gram11_run : box26277_10_gram9_right.bind (run row26277Orientation.signs 5 0x73b8b341b410b1757140) = box26277_10_gram11_run0 :=
  box26277_10_gram11_run0_eq

def box26277_10_gram11 : Tree 12 := .close 5 0x73b8b341b410b1757140
private theorem box26277_10_gram11_checked : box26277_10_gram11.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box26277_10_gram11_run (by decide +kernel)

def box26277_10_gram9 : Tree 12 := .split 15 0x804384b0804384b0804384b0804384b0804384b0b17580b3b541b340b140 0 7 (52653058365846) box26277_10_gram10 box26277_10_gram11
private theorem box26277_10_gram9_checked : box26277_10_gram9.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram8_left = true :=
  Tree.checkToFrom_split_eq box26277_10_gram9_run box26277_10_gram9_left_eq box26277_10_gram9_right_eq box26277_10_gram10_checked box26277_10_gram11_checked

private def box26277_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram8_right.bind (run row26277Orientation.signs 2 0x80b3b340))).map Grid.toRows)
private def box26277_10_gram12_run0 : Option (Grid 12) := box26277_10_gram12_run0Rows.map Grid.ofRows
private theorem box26277_10_gram12_run0_eq : (box26277_10_gram8_right.bind (run row26277Orientation.signs 2 0x80b3b340)) = box26277_10_gram12_run0 := by decide +kernel

private theorem box26277_10_gram12_run : box26277_10_gram8_right.bind (run row26277Orientation.signs 2 0x80b3b340) = box26277_10_gram12_run0 :=
  box26277_10_gram12_run0_eq

private def box26277_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram12_run0 0 0 0 7 (52653058365846) false).map Grid.toRows)
private def box26277_10_gram12_left : Option (Grid 12) := box26277_10_gram12_leftRows.map Grid.ofRows
private theorem box26277_10_gram12_left_eq : splitChild? row26277Orientation.signs box26277_10_gram12_run0 0 0 0 7 (52653058365846) false = box26277_10_gram12_left := by decide +kernel

private def box26277_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram12_run0 0 0 0 7 (52653058365846) true).map Grid.toRows)
private def box26277_10_gram12_right : Option (Grid 12) := box26277_10_gram12_rightRows.map Grid.ofRows
private theorem box26277_10_gram12_right_eq : splitChild? row26277Orientation.signs box26277_10_gram12_run0 0 0 0 7 (52653058365846) true = box26277_10_gram12_right := by decide +kernel

private def box26277_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram12_left.bind (run row26277Orientation.signs 15 0x80b7804387b084b08740843080b7804387b084b080b7804387b084b0b470))).map Grid.toRows)
private def box26277_10_gram13_run0 : Option (Grid 12) := box26277_10_gram13_run0Rows.map Grid.ofRows
private theorem box26277_10_gram13_run0_eq : (box26277_10_gram12_left.bind (run row26277Orientation.signs 15 0x80b7804387b084b08740843080b7804387b084b080b7804387b084b0b470)) = box26277_10_gram13_run0 := by decide +kernel

private theorem box26277_10_gram13_run : box26277_10_gram12_left.bind (run row26277Orientation.signs 15 0x80b7804387b084b08740843080b7804387b084b080b7804387b084b0b470) = box26277_10_gram13_run0 :=
  box26277_10_gram13_run0_eq

def box26277_10_gram13 : Tree 12 := .close 15 0x80b7804387b084b08740843080b7804387b084b080b7804387b084b0b470
private theorem box26277_10_gram13_checked : box26277_10_gram13.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box26277_10_gram13_run (by decide +kernel)

private def box26277_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram12_right.bind (run row26277Orientation.signs 32 0x80b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b0804384b080b7b175b541504187b0b1405471b47073407140))).map Grid.toRows)
private def box26277_10_gram14_run0 : Option (Grid 12) := box26277_10_gram14_run0Rows.map Grid.ofRows
private theorem box26277_10_gram14_run0_eq : (box26277_10_gram12_right.bind (run row26277Orientation.signs 32 0x80b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b0804384b080b7b175b541504187b0b1405471b47073407140)) = box26277_10_gram14_run0 := by decide +kernel

private theorem box26277_10_gram14_run : box26277_10_gram12_right.bind (run row26277Orientation.signs 32 0x80b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b0804384b080b7b175b541504187b0b1405471b47073407140) = box26277_10_gram14_run0 :=
  box26277_10_gram14_run0_eq

private def box26277_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram14_run0 0 0 0 11 (125347064498504) false).map Grid.toRows)
private def box26277_10_gram14_left : Option (Grid 12) := box26277_10_gram14_leftRows.map Grid.ofRows
private theorem box26277_10_gram14_left_eq : splitChild? row26277Orientation.signs box26277_10_gram14_run0 0 0 0 11 (125347064498504) false = box26277_10_gram14_left := by decide +kernel

private def box26277_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram14_run0 0 0 0 11 (125347064498504) true).map Grid.toRows)
private def box26277_10_gram14_right : Option (Grid 12) := box26277_10_gram14_rightRows.map Grid.ofRows
private theorem box26277_10_gram14_right_eq : splitChild? row26277Orientation.signs box26277_10_gram14_run0 0 0 0 11 (125347064498504) true = box26277_10_gram14_right := by decide +kernel

private def box26277_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram14_left.bind (run row26277Orientation.signs 32 0x937593b497b3b3415341b4315431b4705470b130541093b873b853b870b898b785b794b780b7b38797b5b175b57385738043b3415341504187b084b05470b130541073b880b750b7b3878043b34187b084b0b470b140b410))).map Grid.toRows)
private def box26277_10_gram15_run0 : Option (Grid 12) := box26277_10_gram15_run0Rows.map Grid.ofRows
private theorem box26277_10_gram15_run0_eq : (box26277_10_gram14_left.bind (run row26277Orientation.signs 32 0x937593b497b3b3415341b4315431b4705470b130541093b873b853b870b898b785b794b780b7b38797b5b175b57385738043b3415341504187b084b05470b130541073b880b750b7b3878043b34187b084b0b470b140b410)) = box26277_10_gram15_run0 := by decide +kernel

private def box26277_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram15_run0.bind (run row26277Orientation.signs 12 0x937593b497b3b3415341b4315431b4705470b130541093b8))).map Grid.toRows)
private def box26277_10_gram15_run32 : Option (Grid 12) := box26277_10_gram15_run32Rows.map Grid.ofRows
private theorem box26277_10_gram15_run32_eq : (box26277_10_gram15_run0.bind (run row26277Orientation.signs 12 0x937593b497b3b3415341b4315431b4705470b130541093b8)) = box26277_10_gram15_run32 := by decide +kernel

private theorem box26277_10_gram15_run : box26277_10_gram14_left.bind (run row26277Orientation.signs 44 0x937593b497b3b3415341b4315431b4705470b130541093b873b853b870b898b785b794b780b7b38797b5b175b57385738043b3415341504187b084b05470b130541073b880b750b7b3878043b34187b084b0b470b140b410) = box26277_10_gram15_run32 :=
  run_from_eq row26277Orientation.signs 32 12 0x937593b497b3b3415341b4315431b4705470b130541093b873b853b870b898b785b794b780b7b38797b5b175b57385738043b3415341504187b084b05470b130541073b880b750b7b3878043b34187b084b0b470b140b410 box26277_10_gram15_run0_eq (box26277_10_gram15_run32_eq)

def box26277_10_gram15 : Tree 12 := .close 44 0x937593b497b3b3415341b4315431b4705470b130541093b873b853b870b898b785b794b780b7b38797b5b175b57385738043b3415341504187b084b05470b130541073b880b750b7b3878043b34187b084b0b470b140b410
private theorem box26277_10_gram15_checked : box26277_10_gram15.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box26277_10_gram15_run (by decide +kernel)

private def box26277_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram14_right.bind (run row26277Orientation.signs 8 0x80b78740843080b7804387b084b0b470))).map Grid.toRows)
private def box26277_10_gram16_run0 : Option (Grid 12) := box26277_10_gram16_run0Rows.map Grid.ofRows
private theorem box26277_10_gram16_run0_eq : (box26277_10_gram14_right.bind (run row26277Orientation.signs 8 0x80b78740843080b7804387b084b0b470)) = box26277_10_gram16_run0 := by decide +kernel

private theorem box26277_10_gram16_run : box26277_10_gram14_right.bind (run row26277Orientation.signs 8 0x80b78740843080b7804387b084b0b470) = box26277_10_gram16_run0 :=
  box26277_10_gram16_run0_eq

def box26277_10_gram16 : Tree 12 := .close 8 0x80b78740843080b7804387b084b0b470
private theorem box26277_10_gram16_checked : box26277_10_gram16.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box26277_10_gram16_run (by decide +kernel)

def box26277_10_gram14 : Tree 12 := .split 32 0x80b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b0804384b080b7b175b541504187b0b1405471b47073407140 0 11 (125347064498504) box26277_10_gram15 box26277_10_gram16
private theorem box26277_10_gram14_checked : box26277_10_gram14.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box26277_10_gram14_run box26277_10_gram14_left_eq box26277_10_gram14_right_eq box26277_10_gram15_checked box26277_10_gram16_checked

def box26277_10_gram12 : Tree 12 := .split 2 0x80b3b340 0 7 (52653058365846) box26277_10_gram13 box26277_10_gram14
private theorem box26277_10_gram12_checked : box26277_10_gram12.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram8_right = true :=
  Tree.checkToFrom_split_eq box26277_10_gram12_run box26277_10_gram12_left_eq box26277_10_gram12_right_eq box26277_10_gram13_checked box26277_10_gram14_checked

def box26277_10_gram8 : Tree 12 := .split 3 0x807371407130 0 11 (108846141775250) box26277_10_gram9 box26277_10_gram12
private theorem box26277_10_gram8_checked : box26277_10_gram8.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram7_left = true :=
  Tree.checkToFrom_split_eq box26277_10_gram8_run box26277_10_gram8_left_eq box26277_10_gram8_right_eq box26277_10_gram9_checked box26277_10_gram12_checked

private def box26277_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram7_right.bind (run row26277Orientation.signs 8 0x70323250b67260725041547032707640))).map Grid.toRows)
private def box26277_10_gram17_run0 : Option (Grid 12) := box26277_10_gram17_run0Rows.map Grid.ofRows
private theorem box26277_10_gram17_run0_eq : (box26277_10_gram7_right.bind (run row26277Orientation.signs 8 0x70323250b67260725041547032707640)) = box26277_10_gram17_run0 := by decide +kernel

private theorem box26277_10_gram17_run : box26277_10_gram7_right.bind (run row26277Orientation.signs 8 0x70323250b67260725041547032707640) = box26277_10_gram17_run0 :=
  box26277_10_gram17_run0_eq

private def box26277_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram17_run0 0 0 0 11 (108846141775250) false).map Grid.toRows)
private def box26277_10_gram17_left : Option (Grid 12) := box26277_10_gram17_leftRows.map Grid.ofRows
private theorem box26277_10_gram17_left_eq : splitChild? row26277Orientation.signs box26277_10_gram17_run0 0 0 0 11 (108846141775250) false = box26277_10_gram17_left := by decide +kernel

private def box26277_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram17_run0 0 0 0 11 (108846141775250) true).map Grid.toRows)
private def box26277_10_gram17_right : Option (Grid 12) := box26277_10_gram17_rightRows.map Grid.ofRows
private theorem box26277_10_gram17_right_eq : splitChild? row26277Orientation.signs box26277_10_gram17_run0 0 0 0 11 (108846141775250) true = box26277_10_gram17_right := by decide +kernel

private def box26277_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram17_left.bind (run row26277Orientation.signs 1 0xb140))).map Grid.toRows)
private def box26277_10_gram18_run0 : Option (Grid 12) := box26277_10_gram18_run0Rows.map Grid.ofRows
private theorem box26277_10_gram18_run0_eq : (box26277_10_gram17_left.bind (run row26277Orientation.signs 1 0xb140)) = box26277_10_gram18_run0 := by decide +kernel

private theorem box26277_10_gram18_run : box26277_10_gram17_left.bind (run row26277Orientation.signs 1 0xb140) = box26277_10_gram18_run0 :=
  box26277_10_gram18_run0_eq

private def box26277_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram18_run0 0 0 0 7 (106986797959663) false).map Grid.toRows)
private def box26277_10_gram18_left : Option (Grid 12) := box26277_10_gram18_leftRows.map Grid.ofRows
private theorem box26277_10_gram18_left_eq : splitChild? row26277Orientation.signs box26277_10_gram18_run0 0 0 0 7 (106986797959663) false = box26277_10_gram18_left := by decide +kernel

private def box26277_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram18_run0 0 0 0 7 (106986797959663) true).map Grid.toRows)
private def box26277_10_gram18_right : Option (Grid 12) := box26277_10_gram18_rightRows.map Grid.ofRows
private theorem box26277_10_gram18_right_eq : splitChild? row26277Orientation.signs box26277_10_gram18_run0 0 0 0 7 (106986797959663) true = box26277_10_gram18_right := by decide +kernel

private def box26277_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram18_left.bind (run row26277Orientation.signs 9 0xb5415470b140b410541050b7b175b5417140))).map Grid.toRows)
private def box26277_10_gram19_run0 : Option (Grid 12) := box26277_10_gram19_run0Rows.map Grid.ofRows
private theorem box26277_10_gram19_run0_eq : (box26277_10_gram18_left.bind (run row26277Orientation.signs 9 0xb5415470b140b410541050b7b175b5417140)) = box26277_10_gram19_run0 := by decide +kernel

private theorem box26277_10_gram19_run : box26277_10_gram18_left.bind (run row26277Orientation.signs 9 0xb5415470b140b410541050b7b175b5417140) = box26277_10_gram19_run0 :=
  box26277_10_gram19_run0_eq

def box26277_10_gram19 : Tree 12 := .close 9 0xb5415470b140b410541050b7b175b5417140
private theorem box26277_10_gram19_checked : box26277_10_gram19.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box26277_10_gram19_run (by decide +kernel)

private def box26277_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram18_right.bind (run row26277Orientation.signs 8 0xb310b17571b4b074b541b470b3707140))).map Grid.toRows)
private def box26277_10_gram20_run0 : Option (Grid 12) := box26277_10_gram20_run0Rows.map Grid.ofRows
private theorem box26277_10_gram20_run0_eq : (box26277_10_gram18_right.bind (run row26277Orientation.signs 8 0xb310b17571b4b074b541b470b3707140)) = box26277_10_gram20_run0 := by decide +kernel

private theorem box26277_10_gram20_run : box26277_10_gram18_right.bind (run row26277Orientation.signs 8 0xb310b17571b4b074b541b470b3707140) = box26277_10_gram20_run0 :=
  box26277_10_gram20_run0_eq

def box26277_10_gram20 : Tree 12 := .close 8 0xb310b17571b4b074b541b470b3707140
private theorem box26277_10_gram20_checked : box26277_10_gram20.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box26277_10_gram20_run (by decide +kernel)

def box26277_10_gram18 : Tree 12 := .split 1 0xb140 0 7 (106986797959663) box26277_10_gram19 box26277_10_gram20
private theorem box26277_10_gram18_checked : box26277_10_gram18.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box26277_10_gram18_run box26277_10_gram18_left_eq box26277_10_gram18_right_eq box26277_10_gram19_checked box26277_10_gram20_checked

private def box26277_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram17_right.bind (run row26277Orientation.signs 15 0x804384b0804384b0804384b0804384b0804384b0807380b3b541b340b140))).map Grid.toRows)
private def box26277_10_gram21_run0 : Option (Grid 12) := box26277_10_gram21_run0Rows.map Grid.ofRows
private theorem box26277_10_gram21_run0_eq : (box26277_10_gram17_right.bind (run row26277Orientation.signs 15 0x804384b0804384b0804384b0804384b0804384b0807380b3b541b340b140)) = box26277_10_gram21_run0 := by decide +kernel

private theorem box26277_10_gram21_run : box26277_10_gram17_right.bind (run row26277Orientation.signs 15 0x804384b0804384b0804384b0804384b0804384b0807380b3b541b340b140) = box26277_10_gram21_run0 :=
  box26277_10_gram21_run0_eq

private def box26277_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram21_run0 0 0 0 7 (107069931814495) false).map Grid.toRows)
private def box26277_10_gram21_left : Option (Grid 12) := box26277_10_gram21_leftRows.map Grid.ofRows
private theorem box26277_10_gram21_left_eq : splitChild? row26277Orientation.signs box26277_10_gram21_run0 0 0 0 7 (107069931814495) false = box26277_10_gram21_left := by decide +kernel

private def box26277_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_10_gram21_run0 0 0 0 7 (107069931814495) true).map Grid.toRows)
private def box26277_10_gram21_right : Option (Grid 12) := box26277_10_gram21_rightRows.map Grid.ofRows
private theorem box26277_10_gram21_right_eq : splitChild? row26277Orientation.signs box26277_10_gram21_run0 0 0 0 7 (107069931814495) true = box26277_10_gram21_right := by decide +kernel

private def box26277_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram21_left.bind (run row26277Orientation.signs 32 0x918798a6718598759175967497b3857381739753875394b185b993b891b896a894b793b7b3879873975387b186b19371b341b13093b891b8b387978598738573817387b19371b341b13093b885b793b7b3879187978585738173975387b1b6819871b341b13093b885b793b7b38797b5b573817387b186b1b6819871b341b130b38797b5b573817387b1b387817387b186b1b341b130b387817387b1b130b38791656574817387b1b64076406140b1756072547187b0764073407140))).map Grid.toRows)
private def box26277_10_gram22_run0 : Option (Grid 12) := box26277_10_gram22_run0Rows.map Grid.ofRows
private theorem box26277_10_gram22_run0_eq : (box26277_10_gram21_left.bind (run row26277Orientation.signs 32 0x918798a6718598759175967497b3857381739753875394b185b993b891b896a894b793b7b3879873975387b186b19371b341b13093b891b8b387978598738573817387b19371b341b13093b885b793b7b3879187978585738173975387b1b6819871b341b13093b885b793b7b38797b5b573817387b186b1b6819871b341b130b38797b5b573817387b1b387817387b186b1b341b130b387817387b1b130b38791656574817387b1b64076406140b1756072547187b0764073407140)) = box26277_10_gram22_run0 := by decide +kernel

private def box26277_10_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram22_run0.bind (run row26277Orientation.signs 32 0x918798a6718598759175967497b3857381739753875394b185b993b891b896a894b793b7b3879873975387b186b19371b341b13093b891b8b387978598738573817387b19371b341b13093b885b793b7b3879187978585738173975387b1b6819871b341b13093b885b793b7b38797b5b573817387b186b1b6819871))).map Grid.toRows)
private def box26277_10_gram22_run32 : Option (Grid 12) := box26277_10_gram22_run32Rows.map Grid.ofRows
private theorem box26277_10_gram22_run32_eq : (box26277_10_gram22_run0.bind (run row26277Orientation.signs 32 0x918798a6718598759175967497b3857381739753875394b185b993b891b896a894b793b7b3879873975387b186b19371b341b13093b891b8b387978598738573817387b19371b341b13093b885b793b7b3879187978585738173975387b1b6819871b341b13093b885b793b7b38797b5b573817387b186b1b6819871)) = box26277_10_gram22_run32 := by decide +kernel

private def box26277_10_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram22_run32.bind (run row26277Orientation.signs 30 0x918798a6718598759175967497b3857381739753875394b185b993b891b896a894b793b7b3879873975387b186b19371b341b13093b891b8b3879785))).map Grid.toRows)
private def box26277_10_gram22_run64 : Option (Grid 12) := box26277_10_gram22_run64Rows.map Grid.ofRows
private theorem box26277_10_gram22_run64_eq : (box26277_10_gram22_run32.bind (run row26277Orientation.signs 30 0x918798a6718598759175967497b3857381739753875394b185b993b891b896a894b793b7b3879873975387b186b19371b341b13093b891b8b3879785)) = box26277_10_gram22_run64 := by decide +kernel

private theorem box26277_10_gram22_run : box26277_10_gram21_left.bind (run row26277Orientation.signs 94 0x918798a6718598759175967497b3857381739753875394b185b993b891b896a894b793b7b3879873975387b186b19371b341b13093b891b8b387978598738573817387b19371b341b13093b885b793b7b3879187978585738173975387b1b6819871b341b13093b885b793b7b38797b5b573817387b186b1b6819871b341b130b38797b5b573817387b1b387817387b186b1b341b130b387817387b1b130b38791656574817387b1b64076406140b1756072547187b0764073407140) = box26277_10_gram22_run64 :=
  run_from_eq row26277Orientation.signs 32 62 0x918798a6718598759175967497b3857381739753875394b185b993b891b896a894b793b7b3879873975387b186b19371b341b13093b891b8b387978598738573817387b19371b341b13093b885b793b7b3879187978585738173975387b1b6819871b341b13093b885b793b7b38797b5b573817387b186b1b6819871b341b130b38797b5b573817387b1b387817387b186b1b341b130b387817387b1b130b38791656574817387b1b64076406140b1756072547187b0764073407140 box26277_10_gram22_run0_eq (run_from_eq row26277Orientation.signs 32 30 0x918798a6718598759175967497b3857381739753875394b185b993b891b896a894b793b7b3879873975387b186b19371b341b13093b891b8b387978598738573817387b19371b341b13093b885b793b7b3879187978585738173975387b1b6819871b341b13093b885b793b7b38797b5b573817387b186b1b6819871 box26277_10_gram22_run32_eq (box26277_10_gram22_run64_eq))

def box26277_10_gram22 : Tree 12 := .close 94 0x918798a6718598759175967497b3857381739753875394b185b993b891b896a894b793b7b3879873975387b186b19371b341b13093b891b8b387978598738573817387b19371b341b13093b885b793b7b3879187978585738173975387b1b6819871b341b13093b885b793b7b38797b5b573817387b186b1b6819871b341b130b38797b5b573817387b1b387817387b186b1b341b130b387817387b1b130b38791656574817387b1b64076406140b1756072547187b0764073407140
private theorem box26277_10_gram22_checked : box26277_10_gram22.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram21_left = true :=
  Tree.checkToFrom_close_eq box26277_10_gram22_run (by decide +kernel)

private def box26277_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram21_right.bind (run row26277Orientation.signs 32 0x90a6a09590b49053607293719451b470a5609650764093b891b896a8b38790a690b4a084a08381438043a062703287b196b186b1b681987184b0b4703250b1407140843094b79187a486a38697b5b375b175a26591657364527381438043703287b186b1b681b54187b086b084b0b4703250b64065406340b1407140614084306310b17565745273807371538043607270325341504184b0b47054703270764071407320))).map Grid.toRows)
private def box26277_10_gram23_run0 : Option (Grid 12) := box26277_10_gram23_run0Rows.map Grid.ofRows
private theorem box26277_10_gram23_run0_eq : (box26277_10_gram21_right.bind (run row26277Orientation.signs 32 0x90a6a09590b49053607293719451b470a5609650764093b891b896a8b38790a690b4a084a08381438043a062703287b196b186b1b681987184b0b4703250b1407140843094b79187a486a38697b5b375b175a26591657364527381438043703287b186b1b681b54187b086b084b0b4703250b64065406340b1407140614084306310b17565745273807371538043607270325341504184b0b47054703270764071407320)) = box26277_10_gram23_run0 := by decide +kernel

private def box26277_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram23_run0.bind (run row26277Orientation.signs 32 0x90a6a09590b49053607293719451b470a5609650764093b891b896a8b38790a690b4a084a08381438043a062703287b196b186b1b681987184b0b4703250b1407140843094b79187a486a38697b5b375b175a26591657364527381438043703287b186b1))).map Grid.toRows)
private def box26277_10_gram23_run32 : Option (Grid 12) := box26277_10_gram23_run32Rows.map Grid.ofRows
private theorem box26277_10_gram23_run32_eq : (box26277_10_gram23_run0.bind (run row26277Orientation.signs 32 0x90a6a09590b49053607293719451b470a5609650764093b891b896a8b38790a690b4a084a08381438043a062703287b196b186b1b681987184b0b4703250b1407140843094b79187a486a38697b5b375b175a26591657364527381438043703287b186b1)) = box26277_10_gram23_run32 := by decide +kernel

private def box26277_10_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_10_gram23_run32.bind (run row26277Orientation.signs 18 0x90a6a09590b49053607293719451b470a5609650764093b891b896a8b38790a690b4a084))).map Grid.toRows)
private def box26277_10_gram23_run64 : Option (Grid 12) := box26277_10_gram23_run64Rows.map Grid.ofRows
private theorem box26277_10_gram23_run64_eq : (box26277_10_gram23_run32.bind (run row26277Orientation.signs 18 0x90a6a09590b49053607293719451b470a5609650764093b891b896a8b38790a690b4a084)) = box26277_10_gram23_run64 := by decide +kernel

private theorem box26277_10_gram23_run : box26277_10_gram21_right.bind (run row26277Orientation.signs 82 0x90a6a09590b49053607293719451b470a5609650764093b891b896a8b38790a690b4a084a08381438043a062703287b196b186b1b681987184b0b4703250b1407140843094b79187a486a38697b5b375b175a26591657364527381438043703287b186b1b681b54187b086b084b0b4703250b64065406340b1407140614084306310b17565745273807371538043607270325341504184b0b47054703270764071407320) = box26277_10_gram23_run64 :=
  run_from_eq row26277Orientation.signs 32 50 0x90a6a09590b49053607293719451b470a5609650764093b891b896a8b38790a690b4a084a08381438043a062703287b196b186b1b681987184b0b4703250b1407140843094b79187a486a38697b5b375b175a26591657364527381438043703287b186b1b681b54187b086b084b0b4703250b64065406340b1407140614084306310b17565745273807371538043607270325341504184b0b47054703270764071407320 box26277_10_gram23_run0_eq (run_from_eq row26277Orientation.signs 32 18 0x90a6a09590b49053607293719451b470a5609650764093b891b896a8b38790a690b4a084a08381438043a062703287b196b186b1b681987184b0b4703250b1407140843094b79187a486a38697b5b375b175a26591657364527381438043703287b186b1 box26277_10_gram23_run32_eq (box26277_10_gram23_run64_eq))

def box26277_10_gram23 : Tree 12 := .close 82 0x90a6a09590b49053607293719451b470a5609650764093b891b896a8b38790a690b4a084a08381438043a062703287b196b186b1b681987184b0b4703250b1407140843094b79187a486a38697b5b375b175a26591657364527381438043703287b186b1b681b54187b086b084b0b4703250b64065406340b1407140614084306310b17565745273807371538043607270325341504184b0b47054703270764071407320
private theorem box26277_10_gram23_checked : box26277_10_gram23.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram21_right = true :=
  Tree.checkToFrom_close_eq box26277_10_gram23_run (by decide +kernel)

def box26277_10_gram21 : Tree 12 := .split 15 0x804384b0804384b0804384b0804384b0804384b0807380b3b541b340b140 0 7 (107069931814495) box26277_10_gram22 box26277_10_gram23
private theorem box26277_10_gram21_checked : box26277_10_gram21.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box26277_10_gram21_run box26277_10_gram21_left_eq box26277_10_gram21_right_eq box26277_10_gram22_checked box26277_10_gram23_checked

def box26277_10_gram17 : Tree 12 := .split 8 0x70323250b67260725041547032707640 0 11 (108846141775250) box26277_10_gram18 box26277_10_gram21
private theorem box26277_10_gram17_checked : box26277_10_gram17.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box26277_10_gram17_run box26277_10_gram17_left_eq box26277_10_gram17_right_eq box26277_10_gram18_checked box26277_10_gram21_checked

def box26277_10_gram7 : Tree 12 := .split 3 0xb130b273b340 0 7 (80900397867442) box26277_10_gram8 box26277_10_gram17
theorem box26277_10_gram7_checked : box26277_10_gram7.checkToFrom row26277Orientation.signs (fun _ => false) box26277_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box26277_10_gram7_run box26277_10_gram7_left_eq box26277_10_gram7_right_eq box26277_10_gram8_checked box26277_10_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
