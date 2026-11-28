module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box08.Bounds

/-! # Gram checks for row 26277 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26277_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram6_left.bind (run row26277Orientation.signs 2 0xb130b340))).map Grid.toRows)
private def box26277_8_gram7_run0 : Option (Grid 12) := box26277_8_gram7_run0Rows.map Grid.ofRows
private theorem box26277_8_gram7_run0_eq : (box26277_8_gram6_left.bind (run row26277Orientation.signs 2 0xb130b340)) = box26277_8_gram7_run0 := by decide +kernel

private theorem box26277_8_gram7_run : box26277_8_gram6_left.bind (run row26277Orientation.signs 2 0xb130b340) = box26277_8_gram7_run0 :=
  box26277_8_gram7_run0_eq

private def box26277_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram7_run0 0 0 0 7 (80056553395009) false).map Grid.toRows)
private def box26277_8_gram7_left : Option (Grid 12) := box26277_8_gram7_leftRows.map Grid.ofRows
private theorem box26277_8_gram7_left_eq : splitChild? row26277Orientation.signs box26277_8_gram7_run0 0 0 0 7 (80056553395009) false = box26277_8_gram7_left := by decide +kernel

private def box26277_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram7_run0 0 0 0 7 (80056553395009) true).map Grid.toRows)
private def box26277_8_gram7_right : Option (Grid 12) := box26277_8_gram7_rightRows.map Grid.ofRows
private theorem box26277_8_gram7_right_eq : splitChild? row26277Orientation.signs box26277_8_gram7_run0 0 0 0 7 (80056553395009) true = box26277_8_gram7_right := by decide +kernel

private theorem box26277_8_gram8_run : box26277_8_gram7_left.bind (run row26277Orientation.signs 0 0x0) = box26277_8_gram7_left :=
  run_from_zero row26277Orientation.signs 0 box26277_8_gram7_left

private def box26277_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram7_left 0 0 0 11 (106179713194874) false).map Grid.toRows)
private def box26277_8_gram8_left : Option (Grid 12) := box26277_8_gram8_leftRows.map Grid.ofRows
private theorem box26277_8_gram8_left_eq : splitChild? row26277Orientation.signs box26277_8_gram7_left 0 0 0 11 (106179713194874) false = box26277_8_gram8_left := by decide +kernel

private def box26277_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram7_left 0 0 0 11 (106179713194874) true).map Grid.toRows)
private def box26277_8_gram8_right : Option (Grid 12) := box26277_8_gram8_rightRows.map Grid.ofRows
private theorem box26277_8_gram8_right_eq : splitChild? row26277Orientation.signs box26277_8_gram7_left 0 0 0 11 (106179713194874) true = box26277_8_gram8_right := by decide +kernel

private def box26277_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram8_left.bind (run row26277Orientation.signs 22 0x804384b0804384b0804384b0804384b0804384b0804384b050b78043b54184b0547050b780b3b541b340b140))).map Grid.toRows)
private def box26277_8_gram9_run0 : Option (Grid 12) := box26277_8_gram9_run0Rows.map Grid.ofRows
private theorem box26277_8_gram9_run0_eq : (box26277_8_gram8_left.bind (run row26277Orientation.signs 22 0x804384b0804384b0804384b0804384b0804384b0804384b050b78043b54184b0547050b780b3b541b340b140)) = box26277_8_gram9_run0 := by decide +kernel

private theorem box26277_8_gram9_run : box26277_8_gram8_left.bind (run row26277Orientation.signs 22 0x804384b0804384b0804384b0804384b0804384b0804384b050b78043b54184b0547050b780b3b541b340b140) = box26277_8_gram9_run0 :=
  box26277_8_gram9_run0_eq

private def box26277_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram9_run0 0 0 0 7 (51143793896550) false).map Grid.toRows)
private def box26277_8_gram9_left : Option (Grid 12) := box26277_8_gram9_leftRows.map Grid.ofRows
private theorem box26277_8_gram9_left_eq : splitChild? row26277Orientation.signs box26277_8_gram9_run0 0 0 0 7 (51143793896550) false = box26277_8_gram9_left := by decide +kernel

private def box26277_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram9_run0 0 0 0 7 (51143793896550) true).map Grid.toRows)
private def box26277_8_gram9_right : Option (Grid 12) := box26277_8_gram9_rightRows.map Grid.ofRows
private theorem box26277_8_gram9_right_eq : splitChild? row26277Orientation.signs box26277_8_gram9_run0 0 0 0 7 (51143793896550) true = box26277_8_gram9_right := by decide +kernel

private def box26277_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram9_left.bind (run row26277Orientation.signs 19 0x108380b781758573b04187b0b14085b780b7b17580438571b54187b084b0b470547071407130))).map Grid.toRows)
private def box26277_8_gram10_run0 : Option (Grid 12) := box26277_8_gram10_run0Rows.map Grid.ofRows
private theorem box26277_8_gram10_run0_eq : (box26277_8_gram9_left.bind (run row26277Orientation.signs 19 0x108380b781758573b04187b0b14085b780b7b17580438571b54187b084b0b470547071407130)) = box26277_8_gram10_run0 := by decide +kernel

private theorem box26277_8_gram10_run : box26277_8_gram9_left.bind (run row26277Orientation.signs 19 0x108380b781758573b04187b0b14085b780b7b17580438571b54187b084b0b470547071407130) = box26277_8_gram10_run0 :=
  box26277_8_gram10_run0_eq

def box26277_8_gram10 : Tree 12 := .close 19 0x108380b781758573b04187b0b14085b780b7b17580438571b54187b084b0b470547071407130
private theorem box26277_8_gram10_checked : box26277_8_gram10.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box26277_8_gram10_run (by decide +kernel)

private def box26277_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram9_right.bind (run row26277Orientation.signs 17 0x10b5b175507454b150b1b541b0415470b140b41050b7b1755471b541547071407130))).map Grid.toRows)
private def box26277_8_gram11_run0 : Option (Grid 12) := box26277_8_gram11_run0Rows.map Grid.ofRows
private theorem box26277_8_gram11_run0_eq : (box26277_8_gram9_right.bind (run row26277Orientation.signs 17 0x10b5b175507454b150b1b541b0415470b140b41050b7b1755471b541547071407130)) = box26277_8_gram11_run0 := by decide +kernel

private theorem box26277_8_gram11_run : box26277_8_gram9_right.bind (run row26277Orientation.signs 17 0x10b5b175507454b150b1b541b0415470b140b41050b7b1755471b541547071407130) = box26277_8_gram11_run0 :=
  box26277_8_gram11_run0_eq

def box26277_8_gram11 : Tree 12 := .close 17 0x10b5b175507454b150b1b541b0415470b140b41050b7b1755471b541547071407130
private theorem box26277_8_gram11_checked : box26277_8_gram11.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box26277_8_gram11_run (by decide +kernel)

def box26277_8_gram9 : Tree 12 := .split 22 0x804384b0804384b0804384b0804384b0804384b0804384b050b78043b54184b0547050b780b3b541b340b140 0 7 (51143793896550) box26277_8_gram10 box26277_8_gram11
private theorem box26277_8_gram9_checked : box26277_8_gram9.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box26277_8_gram9_run box26277_8_gram9_left_eq box26277_8_gram9_right_eq box26277_8_gram10_checked box26277_8_gram11_checked

private def box26277_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram8_right.bind (run row26277Orientation.signs 8 0x804384b0804384b080b787b080b3b340))).map Grid.toRows)
private def box26277_8_gram12_run0 : Option (Grid 12) := box26277_8_gram12_run0Rows.map Grid.ofRows
private theorem box26277_8_gram12_run0_eq : (box26277_8_gram8_right.bind (run row26277Orientation.signs 8 0x804384b0804384b080b787b080b3b340)) = box26277_8_gram12_run0 := by decide +kernel

private theorem box26277_8_gram12_run : box26277_8_gram8_right.bind (run row26277Orientation.signs 8 0x804384b0804384b080b787b080b3b340) = box26277_8_gram12_run0 :=
  box26277_8_gram12_run0_eq

private def box26277_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram12_run0 0 0 0 7 (51143793896550) false).map Grid.toRows)
private def box26277_8_gram12_left : Option (Grid 12) := box26277_8_gram12_leftRows.map Grid.ofRows
private theorem box26277_8_gram12_left_eq : splitChild? row26277Orientation.signs box26277_8_gram12_run0 0 0 0 7 (51143793896550) false = box26277_8_gram12_left := by decide +kernel

private def box26277_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram12_run0 0 0 0 7 (51143793896550) true).map Grid.toRows)
private def box26277_8_gram12_right : Option (Grid 12) := box26277_8_gram12_rightRows.map Grid.ofRows
private theorem box26277_8_gram12_right_eq : splitChild? row26277Orientation.signs box26277_8_gram12_run0 0 0 0 7 (51143793896550) true = box26277_8_gram12_right := by decide +kernel

private def box26277_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram12_left.bind (run row26277Orientation.signs 11 0x80b7804387b084b08740843080b7804387b084b0b470))).map Grid.toRows)
private def box26277_8_gram13_run0 : Option (Grid 12) := box26277_8_gram13_run0Rows.map Grid.ofRows
private theorem box26277_8_gram13_run0_eq : (box26277_8_gram12_left.bind (run row26277Orientation.signs 11 0x80b7804387b084b08740843080b7804387b084b0b470)) = box26277_8_gram13_run0 := by decide +kernel

private theorem box26277_8_gram13_run : box26277_8_gram12_left.bind (run row26277Orientation.signs 11 0x80b7804387b084b08740843080b7804387b084b0b470) = box26277_8_gram13_run0 :=
  box26277_8_gram13_run0_eq

def box26277_8_gram13 : Tree 12 := .close 11 0x80b7804387b084b08740843080b7804387b084b0b470
private theorem box26277_8_gram13_checked : box26277_8_gram13.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram12_left = true :=
  Tree.checkToFrom_close_eq box26277_8_gram13_run (by decide +kernel)

private def box26277_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram12_right.bind (run row26277Orientation.signs 27 0x80b7b387b1758043b57187b084b080b7b17587b080b780439051b541504187b084b0b14080b78043547187b084b0b470734071407130))).map Grid.toRows)
private def box26277_8_gram14_run0 : Option (Grid 12) := box26277_8_gram14_run0Rows.map Grid.ofRows
private theorem box26277_8_gram14_run0_eq : (box26277_8_gram12_right.bind (run row26277Orientation.signs 27 0x80b7b387b1758043b57187b084b080b7b17587b080b780439051b541504187b084b0b14080b78043547187b084b0b470734071407130)) = box26277_8_gram14_run0 := by decide +kernel

private theorem box26277_8_gram14_run : box26277_8_gram12_right.bind (run row26277Orientation.signs 27 0x80b7b387b1758043b57187b084b080b7b17587b080b780439051b541504187b084b0b14080b78043547187b084b0b470734071407130) = box26277_8_gram14_run0 :=
  box26277_8_gram14_run0_eq

private def box26277_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram14_run0 0 0 0 11 (123001895379213) false).map Grid.toRows)
private def box26277_8_gram14_left : Option (Grid 12) := box26277_8_gram14_leftRows.map Grid.ofRows
private theorem box26277_8_gram14_left_eq : splitChild? row26277Orientation.signs box26277_8_gram14_run0 0 0 0 11 (123001895379213) false = box26277_8_gram14_left := by decide +kernel

private def box26277_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram14_run0 0 0 0 11 (123001895379213) true).map Grid.toRows)
private def box26277_8_gram14_right : Option (Grid 12) := box26277_8_gram14_rightRows.map Grid.ofRows
private theorem box26277_8_gram14_right_eq : splitChild? row26277Orientation.signs box26277_8_gram14_run0 0 0 0 11 (123001895379213) true = box26277_8_gram14_right := by decide +kernel

private def box26277_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram14_left.bind (run row26277Orientation.signs 32 0x91b898b791b797857185b175817571b385738143b341534187b084b09870547071408430b130b410541073b870b885b790b780b750b7b38797b5b1758043b541b34187b084b0b130b410b310))).map Grid.toRows)
private def box26277_8_gram15_run0 : Option (Grid 12) := box26277_8_gram15_run0Rows.map Grid.ofRows
private theorem box26277_8_gram15_run0_eq : (box26277_8_gram14_left.bind (run row26277Orientation.signs 32 0x91b898b791b797857185b175817571b385738143b341534187b084b09870547071408430b130b410541073b870b885b790b780b750b7b38797b5b1758043b541b34187b084b0b130b410b310)) = box26277_8_gram15_run0 := by decide +kernel

private def box26277_8_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram15_run0.bind (run row26277Orientation.signs 6 0x91b898b791b797857185b175))).map Grid.toRows)
private def box26277_8_gram15_run32 : Option (Grid 12) := box26277_8_gram15_run32Rows.map Grid.ofRows
private theorem box26277_8_gram15_run32_eq : (box26277_8_gram15_run0.bind (run row26277Orientation.signs 6 0x91b898b791b797857185b175)) = box26277_8_gram15_run32 := by decide +kernel

private theorem box26277_8_gram15_run : box26277_8_gram14_left.bind (run row26277Orientation.signs 38 0x91b898b791b797857185b175817571b385738143b341534187b084b09870547071408430b130b410541073b870b885b790b780b750b7b38797b5b1758043b541b34187b084b0b130b410b310) = box26277_8_gram15_run32 :=
  run_from_eq row26277Orientation.signs 32 6 0x91b898b791b797857185b175817571b385738143b341534187b084b09870547071408430b130b410541073b870b885b790b780b750b7b38797b5b1758043b541b34187b084b0b130b410b310 box26277_8_gram15_run0_eq (box26277_8_gram15_run32_eq)

def box26277_8_gram15 : Tree 12 := .close 38 0x91b898b791b797857185b175817571b385738143b341534187b084b09870547071408430b130b410541073b870b885b790b780b750b7b38797b5b1758043b541b34187b084b0b130b410b310
private theorem box26277_8_gram15_checked : box26277_8_gram15.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box26277_8_gram15_run (by decide +kernel)

private def box26277_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram14_right.bind (run row26277Orientation.signs 8 0xb074b480843080b7804387b084b0b470))).map Grid.toRows)
private def box26277_8_gram16_run0 : Option (Grid 12) := box26277_8_gram16_run0Rows.map Grid.ofRows
private theorem box26277_8_gram16_run0_eq : (box26277_8_gram14_right.bind (run row26277Orientation.signs 8 0xb074b480843080b7804387b084b0b470)) = box26277_8_gram16_run0 := by decide +kernel

private theorem box26277_8_gram16_run : box26277_8_gram14_right.bind (run row26277Orientation.signs 8 0xb074b480843080b7804387b084b0b470) = box26277_8_gram16_run0 :=
  box26277_8_gram16_run0_eq

def box26277_8_gram16 : Tree 12 := .close 8 0xb074b480843080b7804387b084b0b470
private theorem box26277_8_gram16_checked : box26277_8_gram16.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box26277_8_gram16_run (by decide +kernel)

def box26277_8_gram14 : Tree 12 := .split 27 0x80b7b387b1758043b57187b084b080b7b17587b080b780439051b541504187b084b0b14080b78043547187b084b0b470734071407130 0 11 (123001895379213) box26277_8_gram15 box26277_8_gram16
private theorem box26277_8_gram14_checked : box26277_8_gram14.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box26277_8_gram14_run box26277_8_gram14_left_eq box26277_8_gram14_right_eq box26277_8_gram15_checked box26277_8_gram16_checked

def box26277_8_gram12 : Tree 12 := .split 8 0x804384b0804384b080b787b080b3b340 0 7 (51143793896550) box26277_8_gram13 box26277_8_gram14
private theorem box26277_8_gram12_checked : box26277_8_gram12.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box26277_8_gram12_run box26277_8_gram12_left_eq box26277_8_gram12_right_eq box26277_8_gram13_checked box26277_8_gram14_checked

def box26277_8_gram8 : Tree 12 := .split 0 0x0 0 11 (106179713194874) box26277_8_gram9 box26277_8_gram12
private theorem box26277_8_gram8_checked : box26277_8_gram8.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram7_left = true :=
  Tree.checkToFrom_split_eq box26277_8_gram8_run box26277_8_gram8_left_eq box26277_8_gram8_right_eq box26277_8_gram9_checked box26277_8_gram12_checked

private def box26277_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram7_right.bind (run row26277Orientation.signs 6 0x703232508073504154703270))).map Grid.toRows)
private def box26277_8_gram17_run0 : Option (Grid 12) := box26277_8_gram17_run0Rows.map Grid.ofRows
private theorem box26277_8_gram17_run0_eq : (box26277_8_gram7_right.bind (run row26277Orientation.signs 6 0x703232508073504154703270)) = box26277_8_gram17_run0 := by decide +kernel

private theorem box26277_8_gram17_run : box26277_8_gram7_right.bind (run row26277Orientation.signs 6 0x703232508073504154703270) = box26277_8_gram17_run0 :=
  box26277_8_gram17_run0_eq

private def box26277_8_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram17_run0 0 0 0 11 (106179713194874) false).map Grid.toRows)
private def box26277_8_gram17_left : Option (Grid 12) := box26277_8_gram17_leftRows.map Grid.ofRows
private theorem box26277_8_gram17_left_eq : splitChild? row26277Orientation.signs box26277_8_gram17_run0 0 0 0 11 (106179713194874) false = box26277_8_gram17_left := by decide +kernel

private def box26277_8_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram17_run0 0 0 0 11 (106179713194874) true).map Grid.toRows)
private def box26277_8_gram17_right : Option (Grid 12) := box26277_8_gram17_rightRows.map Grid.ofRows
private theorem box26277_8_gram17_right_eq : splitChild? row26277Orientation.signs box26277_8_gram17_run0 0 0 0 11 (106179713194874) true = box26277_8_gram17_right := by decide +kernel

private def box26277_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram17_left.bind (run row26277Orientation.signs 20 0x8143804384b08430804384b0804384b0804384b0b175b2738043b54184b0714071b480b3b340b140))).map Grid.toRows)
private def box26277_8_gram18_run0 : Option (Grid 12) := box26277_8_gram18_run0Rows.map Grid.ofRows
private theorem box26277_8_gram18_run0_eq : (box26277_8_gram17_left.bind (run row26277Orientation.signs 20 0x8143804384b08430804384b0804384b0804384b0b175b2738043b54184b0714071b480b3b340b140)) = box26277_8_gram18_run0 := by decide +kernel

private theorem box26277_8_gram18_run : box26277_8_gram17_left.bind (run row26277Orientation.signs 20 0x8143804384b08430804384b0804384b0804384b0b175b2738043b54184b0714071b480b3b340b140) = box26277_8_gram18_run0 :=
  box26277_8_gram18_run0_eq

private def box26277_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram18_run0 0 0 0 7 (106966775299151) false).map Grid.toRows)
private def box26277_8_gram18_left : Option (Grid 12) := box26277_8_gram18_leftRows.map Grid.ofRows
private theorem box26277_8_gram18_left_eq : splitChild? row26277Orientation.signs box26277_8_gram18_run0 0 0 0 7 (106966775299151) false = box26277_8_gram18_left := by decide +kernel

private def box26277_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram18_run0 0 0 0 7 (106966775299151) true).map Grid.toRows)
private def box26277_8_gram18_right : Option (Grid 12) := box26277_8_gram18_rightRows.map Grid.ofRows
private theorem box26277_8_gram18_right_eq : splitChild? row26277Orientation.signs box26277_8_gram18_run0 0 0 0 7 (106966775299151) true = box26277_8_gram18_right := by decide +kernel

private def box26277_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram18_left.bind (run row26277Orientation.signs 16 0xb83181b0b140b410b310b387b1758073804387b1b04187b084b0b47073407140))).map Grid.toRows)
private def box26277_8_gram19_run0 : Option (Grid 12) := box26277_8_gram19_run0Rows.map Grid.ofRows
private theorem box26277_8_gram19_run0_eq : (box26277_8_gram18_left.bind (run row26277Orientation.signs 16 0xb83181b0b140b410b310b387b1758073804387b1b04187b084b0b47073407140)) = box26277_8_gram19_run0 := by decide +kernel

private theorem box26277_8_gram19_run : box26277_8_gram18_left.bind (run row26277Orientation.signs 16 0xb83181b0b140b410b310b387b1758073804387b1b04187b084b0b47073407140) = box26277_8_gram19_run0 :=
  box26277_8_gram19_run0_eq

def box26277_8_gram19 : Tree 12 := .close 16 0xb83181b0b140b410b310b387b1758073804387b1b04187b084b0b47073407140
private theorem box26277_8_gram19_checked : box26277_8_gram19.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram18_left = true :=
  Tree.checkToFrom_close_eq box26277_8_gram19_run (by decide +kernel)

private def box26277_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram18_right.bind (run row26277Orientation.signs 16 0xb21021b771b5b17571b4b25353b2b541b341b4705470b370b270327071407320))).map Grid.toRows)
private def box26277_8_gram20_run0 : Option (Grid 12) := box26277_8_gram20_run0Rows.map Grid.ofRows
private theorem box26277_8_gram20_run0_eq : (box26277_8_gram18_right.bind (run row26277Orientation.signs 16 0xb21021b771b5b17571b4b25353b2b541b341b4705470b370b270327071407320)) = box26277_8_gram20_run0 := by decide +kernel

private theorem box26277_8_gram20_run : box26277_8_gram18_right.bind (run row26277Orientation.signs 16 0xb21021b771b5b17571b4b25353b2b541b341b4705470b370b270327071407320) = box26277_8_gram20_run0 :=
  box26277_8_gram20_run0_eq

def box26277_8_gram20 : Tree 12 := .close 16 0xb21021b771b5b17571b4b25353b2b541b341b4705470b370b270327071407320
private theorem box26277_8_gram20_checked : box26277_8_gram20.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram18_right = true :=
  Tree.checkToFrom_close_eq box26277_8_gram20_run (by decide +kernel)

def box26277_8_gram18 : Tree 12 := .split 20 0x8143804384b08430804384b0804384b0804384b0b175b2738043b54184b0714071b480b3b340b140 0 7 (106966775299151) box26277_8_gram19 box26277_8_gram20
private theorem box26277_8_gram18_checked : box26277_8_gram18.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram17_left = true :=
  Tree.checkToFrom_split_eq box26277_8_gram18_run box26277_8_gram18_left_eq box26277_8_gram18_right_eq box26277_8_gram19_checked box26277_8_gram20_checked

private def box26277_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram17_right.bind (run row26277Orientation.signs 9 0x804384b0804384b080b3b273b541b340b140))).map Grid.toRows)
private def box26277_8_gram21_run0 : Option (Grid 12) := box26277_8_gram21_run0Rows.map Grid.ofRows
private theorem box26277_8_gram21_run0_eq : (box26277_8_gram17_right.bind (run row26277Orientation.signs 9 0x804384b0804384b080b3b273b541b340b140)) = box26277_8_gram21_run0 := by decide +kernel

private theorem box26277_8_gram21_run : box26277_8_gram17_right.bind (run row26277Orientation.signs 9 0x804384b0804384b080b3b273b541b340b140) = box26277_8_gram21_run0 :=
  box26277_8_gram21_run0_eq

private def box26277_8_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram21_run0 0 0 0 7 (107059894795178) false).map Grid.toRows)
private def box26277_8_gram21_left : Option (Grid 12) := box26277_8_gram21_leftRows.map Grid.ofRows
private theorem box26277_8_gram21_left_eq : splitChild? row26277Orientation.signs box26277_8_gram21_run0 0 0 0 7 (107059894795178) false = box26277_8_gram21_left := by decide +kernel

private def box26277_8_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_8_gram21_run0 0 0 0 7 (107059894795178) true).map Grid.toRows)
private def box26277_8_gram21_right : Option (Grid 12) := box26277_8_gram21_rightRows.map Grid.ofRows
private theorem box26277_8_gram21_right_eq : splitChild? row26277Orientation.signs box26277_8_gram21_run0 0 0 0 7 (107059894795178) true = box26277_8_gram21_right := by decide +kernel

private def box26277_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram21_left.bind (run row26277Orientation.signs 32 0x937597b3b341b13093b8b3879873975387b1b341b13093b893b7b38797858573817387b19871b341b13085b7b387918797b5b573817387b1b130b38791656574817387b1b341534187b05470764050b7b17560725471764073407140))).map Grid.toRows)
private def box26277_8_gram22_run0 : Option (Grid 12) := box26277_8_gram22_run0Rows.map Grid.ofRows
private theorem box26277_8_gram22_run0_eq : (box26277_8_gram21_left.bind (run row26277Orientation.signs 32 0x937597b3b341b13093b8b3879873975387b1b341b13093b893b7b38797858573817387b19871b341b13085b7b387918797b5b573817387b1b130b38791656574817387b1b341534187b05470764050b7b17560725471764073407140)) = box26277_8_gram22_run0 := by decide +kernel

private def box26277_8_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram22_run0.bind (run row26277Orientation.signs 14 0x937597b3b341b13093b8b3879873975387b1b341b13093b893b7b387))).map Grid.toRows)
private def box26277_8_gram22_run32 : Option (Grid 12) := box26277_8_gram22_run32Rows.map Grid.ofRows
private theorem box26277_8_gram22_run32_eq : (box26277_8_gram22_run0.bind (run row26277Orientation.signs 14 0x937597b3b341b13093b8b3879873975387b1b341b13093b893b7b387)) = box26277_8_gram22_run32 := by decide +kernel

private theorem box26277_8_gram22_run : box26277_8_gram21_left.bind (run row26277Orientation.signs 46 0x937597b3b341b13093b8b3879873975387b1b341b13093b893b7b38797858573817387b19871b341b13085b7b387918797b5b573817387b1b130b38791656574817387b1b341534187b05470764050b7b17560725471764073407140) = box26277_8_gram22_run32 :=
  run_from_eq row26277Orientation.signs 32 14 0x937597b3b341b13093b8b3879873975387b1b341b13093b893b7b38797858573817387b19871b341b13085b7b387918797b5b573817387b1b130b38791656574817387b1b341534187b05470764050b7b17560725471764073407140 box26277_8_gram22_run0_eq (box26277_8_gram22_run32_eq)

def box26277_8_gram22 : Tree 12 := .close 46 0x937597b3b341b13093b8b3879873975387b1b341b13093b893b7b38797858573817387b19871b341b13085b7b387918797b5b573817387b1b130b38791656574817387b1b341534187b05470764050b7b17560725471764073407140
private theorem box26277_8_gram22_checked : box26277_8_gram22.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram21_left = true :=
  Tree.checkToFrom_close_eq box26277_8_gram22_run (by decide +kernel)

private def box26277_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram21_right.bind (run row26277Orientation.signs 32 0x604161a991b898a6a186b175a1659165a1438143607296b186b1b681987184b0b64076406540b1407140614084309187a486a38697b5b17591658643814380436072703287b1b681b54187b084b0b47032508640764065406340b1407140614084306310b1755273807371538043607270325341504184b032b0b4705470b370b270764071407320))).map Grid.toRows)
private def box26277_8_gram23_run0 : Option (Grid 12) := box26277_8_gram23_run0Rows.map Grid.ofRows
private theorem box26277_8_gram23_run0_eq : (box26277_8_gram21_right.bind (run row26277Orientation.signs 32 0x604161a991b898a6a186b175a1659165a1438143607296b186b1b681987184b0b64076406540b1407140614084309187a486a38697b5b17591658643814380436072703287b1b681b54187b084b0b47032508640764065406340b1407140614084306310b1755273807371538043607270325341504184b032b0b4705470b370b270764071407320)) = box26277_8_gram23_run0 := by decide +kernel

private def box26277_8_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram23_run0.bind (run row26277Orientation.signs 32 0x604161a991b898a6a186b175a1659165a1438143607296b186b1b681987184b0b64076406540b1407140614084309187a486a38697b5b17591658643814380436072703287b1b681))).map Grid.toRows)
private def box26277_8_gram23_run32 : Option (Grid 12) := box26277_8_gram23_run32Rows.map Grid.ofRows
private theorem box26277_8_gram23_run32_eq : (box26277_8_gram23_run0.bind (run row26277Orientation.signs 32 0x604161a991b898a6a186b175a1659165a1438143607296b186b1b681987184b0b64076406540b1407140614084309187a486a38697b5b17591658643814380436072703287b1b681)) = box26277_8_gram23_run32 := by decide +kernel

private def box26277_8_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_8_gram23_run32.bind (run row26277Orientation.signs 4 0x604161a991b898a6))).map Grid.toRows)
private def box26277_8_gram23_run64 : Option (Grid 12) := box26277_8_gram23_run64Rows.map Grid.ofRows
private theorem box26277_8_gram23_run64_eq : (box26277_8_gram23_run32.bind (run row26277Orientation.signs 4 0x604161a991b898a6)) = box26277_8_gram23_run64 := by decide +kernel

private theorem box26277_8_gram23_run : box26277_8_gram21_right.bind (run row26277Orientation.signs 68 0x604161a991b898a6a186b175a1659165a1438143607296b186b1b681987184b0b64076406540b1407140614084309187a486a38697b5b17591658643814380436072703287b1b681b54187b084b0b47032508640764065406340b1407140614084306310b1755273807371538043607270325341504184b032b0b4705470b370b270764071407320) = box26277_8_gram23_run64 :=
  run_from_eq row26277Orientation.signs 32 36 0x604161a991b898a6a186b175a1659165a1438143607296b186b1b681987184b0b64076406540b1407140614084309187a486a38697b5b17591658643814380436072703287b1b681b54187b084b0b47032508640764065406340b1407140614084306310b1755273807371538043607270325341504184b032b0b4705470b370b270764071407320 box26277_8_gram23_run0_eq (run_from_eq row26277Orientation.signs 32 4 0x604161a991b898a6a186b175a1659165a1438143607296b186b1b681987184b0b64076406540b1407140614084309187a486a38697b5b17591658643814380436072703287b1b681 box26277_8_gram23_run32_eq (box26277_8_gram23_run64_eq))

def box26277_8_gram23 : Tree 12 := .close 68 0x604161a991b898a6a186b175a1659165a1438143607296b186b1b681987184b0b64076406540b1407140614084309187a486a38697b5b17591658643814380436072703287b1b681b54187b084b0b47032508640764065406340b1407140614084306310b1755273807371538043607270325341504184b032b0b4705470b370b270764071407320
private theorem box26277_8_gram23_checked : box26277_8_gram23.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram21_right = true :=
  Tree.checkToFrom_close_eq box26277_8_gram23_run (by decide +kernel)

def box26277_8_gram21 : Tree 12 := .split 9 0x804384b0804384b080b3b273b541b340b140 0 7 (107059894795178) box26277_8_gram22 box26277_8_gram23
private theorem box26277_8_gram21_checked : box26277_8_gram21.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram17_right = true :=
  Tree.checkToFrom_split_eq box26277_8_gram21_run box26277_8_gram21_left_eq box26277_8_gram21_right_eq box26277_8_gram22_checked box26277_8_gram23_checked

def box26277_8_gram17 : Tree 12 := .split 6 0x703232508073504154703270 0 11 (106179713194874) box26277_8_gram18 box26277_8_gram21
private theorem box26277_8_gram17_checked : box26277_8_gram17.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box26277_8_gram17_run box26277_8_gram17_left_eq box26277_8_gram17_right_eq box26277_8_gram18_checked box26277_8_gram21_checked

def box26277_8_gram7 : Tree 12 := .split 2 0xb130b340 0 7 (80056553395009) box26277_8_gram8 box26277_8_gram17
theorem box26277_8_gram7_checked : box26277_8_gram7.checkToFrom row26277Orientation.signs (fun _ => false) box26277_8_gram6_left = true :=
  Tree.checkToFrom_split_eq box26277_8_gram7_run box26277_8_gram7_left_eq box26277_8_gram7_right_eq box26277_8_gram8_checked box26277_8_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
