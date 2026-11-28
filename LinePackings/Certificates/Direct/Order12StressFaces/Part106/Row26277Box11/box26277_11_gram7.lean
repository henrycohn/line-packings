module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box11.Bounds

/-! # Gram checks for row 26277 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26277_11_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram6_left.bind (run row26277Orientation.signs 2 0xb130b340))).map Grid.toRows)
private def box26277_11_gram7_run0 : Option (Grid 12) := box26277_11_gram7_run0Rows.map Grid.ofRows
private theorem box26277_11_gram7_run0_eq : (box26277_11_gram6_left.bind (run row26277Orientation.signs 2 0xb130b340)) = box26277_11_gram7_run0 := by decide +kernel

private theorem box26277_11_gram7_run : box26277_11_gram6_left.bind (run row26277Orientation.signs 2 0xb130b340) = box26277_11_gram7_run0 :=
  box26277_11_gram7_run0_eq

private def box26277_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram7_run0 0 0 0 7 (80795210297794) false).map Grid.toRows)
private def box26277_11_gram7_left : Option (Grid 12) := box26277_11_gram7_leftRows.map Grid.ofRows
private theorem box26277_11_gram7_left_eq : splitChild? row26277Orientation.signs box26277_11_gram7_run0 0 0 0 7 (80795210297794) false = box26277_11_gram7_left := by decide +kernel

private def box26277_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram7_run0 0 0 0 7 (80795210297794) true).map Grid.toRows)
private def box26277_11_gram7_right : Option (Grid 12) := box26277_11_gram7_rightRows.map Grid.ofRows
private theorem box26277_11_gram7_right_eq : splitChild? row26277Orientation.signs box26277_11_gram7_run0 0 0 0 7 (80795210297794) true = box26277_11_gram7_right := by decide +kernel

private def box26277_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram7_left.bind (run row26277Orientation.signs 1 0x8073))).map Grid.toRows)
private def box26277_11_gram8_run0 : Option (Grid 12) := box26277_11_gram8_run0Rows.map Grid.ofRows
private theorem box26277_11_gram8_run0_eq : (box26277_11_gram7_left.bind (run row26277Orientation.signs 1 0x8073)) = box26277_11_gram8_run0 := by decide +kernel

private theorem box26277_11_gram8_run : box26277_11_gram7_left.bind (run row26277Orientation.signs 1 0x8073) = box26277_11_gram8_run0 :=
  box26277_11_gram8_run0_eq

private def box26277_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram8_run0 0 0 0 11 (110200287576582) false).map Grid.toRows)
private def box26277_11_gram8_left : Option (Grid 12) := box26277_11_gram8_leftRows.map Grid.ofRows
private theorem box26277_11_gram8_left_eq : splitChild? row26277Orientation.signs box26277_11_gram8_run0 0 0 0 11 (110200287576582) false = box26277_11_gram8_left := by decide +kernel

private def box26277_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram8_run0 0 0 0 11 (110200287576582) true).map Grid.toRows)
private def box26277_11_gram8_right : Option (Grid 12) := box26277_11_gram8_rightRows.map Grid.ofRows
private theorem box26277_11_gram8_right_eq : splitChild? row26277Orientation.signs box26277_11_gram8_run0 0 0 0 11 (110200287576582) true = box26277_11_gram8_right := by decide +kernel

private def box26277_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram8_left.bind (run row26277Orientation.signs 9 0x804384b0804384b050b780b3b541b340b140))).map Grid.toRows)
private def box26277_11_gram9_run0 : Option (Grid 12) := box26277_11_gram9_run0Rows.map Grid.ofRows
private theorem box26277_11_gram9_run0_eq : (box26277_11_gram8_left.bind (run row26277Orientation.signs 9 0x804384b0804384b050b780b3b541b340b140)) = box26277_11_gram9_run0 := by decide +kernel

private theorem box26277_11_gram9_run : box26277_11_gram8_left.bind (run row26277Orientation.signs 9 0x804384b0804384b050b780b3b541b340b140) = box26277_11_gram9_run0 :=
  box26277_11_gram9_run0_eq

private def box26277_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram9_run0 0 0 0 7 (53145590351446) false).map Grid.toRows)
private def box26277_11_gram9_left : Option (Grid 12) := box26277_11_gram9_leftRows.map Grid.ofRows
private theorem box26277_11_gram9_left_eq : splitChild? row26277Orientation.signs box26277_11_gram9_run0 0 0 0 7 (53145590351446) false = box26277_11_gram9_left := by decide +kernel

private def box26277_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram9_run0 0 0 0 7 (53145590351446) true).map Grid.toRows)
private def box26277_11_gram9_right : Option (Grid 12) := box26277_11_gram9_rightRows.map Grid.ofRows
private theorem box26277_11_gram9_right_eq : splitChild? row26277Orientation.signs box26277_11_gram9_run0 0 0 0 7 (53145590351446) true = box26277_11_gram9_right := by decide +kernel

private def box26277_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram9_left.bind (run row26277Orientation.signs 32 0x817581438431843085b780b78175857381438043b04187b084b0b470843073b885b780b7b1758043b541b341b04187b084b05470b14080b750b7b1758043b571b54187b084b0b470547071407130))).map Grid.toRows)
private def box26277_11_gram10_run0 : Option (Grid 12) := box26277_11_gram10_run0Rows.map Grid.ofRows
private theorem box26277_11_gram10_run0_eq : (box26277_11_gram9_left.bind (run row26277Orientation.signs 32 0x817581438431843085b780b78175857381438043b04187b084b0b470843073b885b780b7b1758043b541b341b04187b084b05470b14080b750b7b1758043b571b54187b084b0b470547071407130)) = box26277_11_gram10_run0 := by decide +kernel

private def box26277_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram10_run0.bind (run row26277Orientation.signs 7 0x817581438431843085b780b78175))).map Grid.toRows)
private def box26277_11_gram10_run32 : Option (Grid 12) := box26277_11_gram10_run32Rows.map Grid.ofRows
private theorem box26277_11_gram10_run32_eq : (box26277_11_gram10_run0.bind (run row26277Orientation.signs 7 0x817581438431843085b780b78175)) = box26277_11_gram10_run32 := by decide +kernel

private theorem box26277_11_gram10_run : box26277_11_gram9_left.bind (run row26277Orientation.signs 39 0x817581438431843085b780b78175857381438043b04187b084b0b470843073b885b780b7b1758043b541b341b04187b084b05470b14080b750b7b1758043b571b54187b084b0b470547071407130) = box26277_11_gram10_run32 :=
  run_from_eq row26277Orientation.signs 32 7 0x817581438431843085b780b78175857381438043b04187b084b0b470843073b885b780b7b1758043b541b341b04187b084b05470b14080b750b7b1758043b571b54187b084b0b470547071407130 box26277_11_gram10_run0_eq (box26277_11_gram10_run32_eq)

def box26277_11_gram10 : Tree 12 := .close 39 0x817581438431843085b780b78175857381438043b04187b084b0b470843073b885b780b7b1758043b541b341b04187b084b05470b14080b750b7b1758043b571b54187b084b0b470547071407130
private theorem box26277_11_gram10_checked : box26277_11_gram10.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box26277_11_gram10_run (by decide +kernel)

private def box26277_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram9_right.bind (run row26277Orientation.signs 6 0x73b8b341b410b17571407130))).map Grid.toRows)
private def box26277_11_gram11_run0 : Option (Grid 12) := box26277_11_gram11_run0Rows.map Grid.ofRows
private theorem box26277_11_gram11_run0_eq : (box26277_11_gram9_right.bind (run row26277Orientation.signs 6 0x73b8b341b410b17571407130)) = box26277_11_gram11_run0 := by decide +kernel

private theorem box26277_11_gram11_run : box26277_11_gram9_right.bind (run row26277Orientation.signs 6 0x73b8b341b410b17571407130) = box26277_11_gram11_run0 :=
  box26277_11_gram11_run0_eq

def box26277_11_gram11 : Tree 12 := .close 6 0x73b8b341b410b17571407130
private theorem box26277_11_gram11_checked : box26277_11_gram11.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram9_right = true :=
  Tree.checkToFrom_close_eq box26277_11_gram11_run (by decide +kernel)

def box26277_11_gram9 : Tree 12 := .split 9 0x804384b0804384b050b780b3b541b340b140 0 7 (53145590351446) box26277_11_gram10 box26277_11_gram11
private theorem box26277_11_gram9_checked : box26277_11_gram9.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box26277_11_gram9_run box26277_11_gram9_left_eq box26277_11_gram9_right_eq box26277_11_gram10_checked box26277_11_gram11_checked

private def box26277_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram8_right.bind (run row26277Orientation.signs 9 0x80b787b080b787b080b787b080b3b340b140))).map Grid.toRows)
private def box26277_11_gram12_run0 : Option (Grid 12) := box26277_11_gram12_run0Rows.map Grid.ofRows
private theorem box26277_11_gram12_run0_eq : (box26277_11_gram8_right.bind (run row26277Orientation.signs 9 0x80b787b080b787b080b787b080b3b340b140)) = box26277_11_gram12_run0 := by decide +kernel

private theorem box26277_11_gram12_run : box26277_11_gram8_right.bind (run row26277Orientation.signs 9 0x80b787b080b787b080b787b080b3b340b140) = box26277_11_gram12_run0 :=
  box26277_11_gram12_run0_eq

private def box26277_11_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram12_run0 0 0 0 7 (53145590351446) false).map Grid.toRows)
private def box26277_11_gram12_left : Option (Grid 12) := box26277_11_gram12_leftRows.map Grid.ofRows
private theorem box26277_11_gram12_left_eq : splitChild? row26277Orientation.signs box26277_11_gram12_run0 0 0 0 7 (53145590351446) false = box26277_11_gram12_left := by decide +kernel

private def box26277_11_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram12_run0 0 0 0 7 (53145590351446) true).map Grid.toRows)
private def box26277_11_gram12_right : Option (Grid 12) := box26277_11_gram12_rightRows.map Grid.ofRows
private theorem box26277_11_gram12_right_eq : splitChild? row26277Orientation.signs box26277_11_gram12_run0 0 0 0 7 (53145590351446) true = box26277_11_gram12_right := by decide +kernel

private def box26277_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram12_left.bind (run row26277Orientation.signs 17 0x70b880b7804387b084b08740843070b880b7804387b084b080b7804387b084b0b470))).map Grid.toRows)
private def box26277_11_gram13_run0 : Option (Grid 12) := box26277_11_gram13_run0Rows.map Grid.ofRows
private theorem box26277_11_gram13_run0_eq : (box26277_11_gram12_left.bind (run row26277Orientation.signs 17 0x70b880b7804387b084b08740843070b880b7804387b084b080b7804387b084b0b470)) = box26277_11_gram13_run0 := by decide +kernel

private theorem box26277_11_gram13_run : box26277_11_gram12_left.bind (run row26277Orientation.signs 17 0x70b880b7804387b084b08740843070b880b7804387b084b080b7804387b084b0b470) = box26277_11_gram13_run0 :=
  box26277_11_gram13_run0_eq

def box26277_11_gram13 : Tree 12 := .close 17 0x70b880b7804387b084b08740843070b880b7804387b084b080b7804387b084b0b470
private theorem box26277_11_gram13_checked : box26277_11_gram13.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram12_left = true :=
  Tree.checkToFrom_close_eq box26277_11_gram13_run (by decide +kernel)

private def box26277_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram12_right.bind (run row26277Orientation.signs 17 0x804384b0804384b0804384b080b7807387b1b1755471b541b4705470734071407130))).map Grid.toRows)
private def box26277_11_gram14_run0 : Option (Grid 12) := box26277_11_gram14_run0Rows.map Grid.ofRows
private theorem box26277_11_gram14_run0_eq : (box26277_11_gram12_right.bind (run row26277Orientation.signs 17 0x804384b0804384b0804384b080b7807387b1b1755471b541b4705470734071407130)) = box26277_11_gram14_run0 := by decide +kernel

private theorem box26277_11_gram14_run : box26277_11_gram12_right.bind (run row26277Orientation.signs 17 0x804384b0804384b0804384b080b7807387b1b1755471b541b4705470734071407130) = box26277_11_gram14_run0 :=
  box26277_11_gram14_run0_eq

private def box26277_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram14_run0 0 0 0 11 (126537091984103) false).map Grid.toRows)
private def box26277_11_gram14_left : Option (Grid 12) := box26277_11_gram14_leftRows.map Grid.ofRows
private theorem box26277_11_gram14_left_eq : splitChild? row26277Orientation.signs box26277_11_gram14_run0 0 0 0 11 (126537091984103) false = box26277_11_gram14_left := by decide +kernel

private def box26277_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram14_run0 0 0 0 11 (126537091984103) true).map Grid.toRows)
private def box26277_11_gram14_right : Option (Grid 12) := box26277_11_gram14_rightRows.map Grid.ofRows
private theorem box26277_11_gram14_right_eq : splitChild? row26277Orientation.signs box26277_11_gram14_run0 0 0 0 11 (126537091984103) true = box26277_11_gram14_right := by decide +kernel

private def box26277_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram14_left.bind (run row26277Orientation.signs 32 0xb198918798b571859175817597b39873b573857397538143b341534187b084b08430b130541093b873b898b785b793b780b7b38797b5b5738043b3415341504187b084b05470b13073b880b750b7b3878043b541b34187b084b0b470b140))).map Grid.toRows)
private def box26277_11_gram15_run0 : Option (Grid 12) := box26277_11_gram15_run0Rows.map Grid.ofRows
private theorem box26277_11_gram15_run0_eq : (box26277_11_gram14_left.bind (run row26277Orientation.signs 32 0xb198918798b571859175817597b39873b573857397538143b341534187b084b08430b130541093b873b898b785b793b780b7b38797b5b5738043b3415341504187b084b05470b13073b880b750b7b3878043b541b34187b084b0b470b140)) = box26277_11_gram15_run0 := by decide +kernel

private def box26277_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram15_run0.bind (run row26277Orientation.signs 15 0xb198918798b571859175817597b39873b573857397538143b341534187b0))).map Grid.toRows)
private def box26277_11_gram15_run32 : Option (Grid 12) := box26277_11_gram15_run32Rows.map Grid.ofRows
private theorem box26277_11_gram15_run32_eq : (box26277_11_gram15_run0.bind (run row26277Orientation.signs 15 0xb198918798b571859175817597b39873b573857397538143b341534187b0)) = box26277_11_gram15_run32 := by decide +kernel

private theorem box26277_11_gram15_run : box26277_11_gram14_left.bind (run row26277Orientation.signs 47 0xb198918798b571859175817597b39873b573857397538143b341534187b084b08430b130541093b873b898b785b793b780b7b38797b5b5738043b3415341504187b084b05470b13073b880b750b7b3878043b541b34187b084b0b470b140) = box26277_11_gram15_run32 :=
  run_from_eq row26277Orientation.signs 32 15 0xb198918798b571859175817597b39873b573857397538143b341534187b084b08430b130541093b873b898b785b793b780b7b38797b5b5738043b3415341504187b084b05470b13073b880b750b7b3878043b541b34187b084b0b470b140 box26277_11_gram15_run0_eq (box26277_11_gram15_run32_eq)

def box26277_11_gram15 : Tree 12 := .close 47 0xb198918798b571859175817597b39873b573857397538143b341534187b084b08430b130541093b873b898b785b793b780b7b38797b5b5738043b3415341504187b084b05470b13073b880b750b7b3878043b541b34187b084b0b470b140
private theorem box26277_11_gram15_checked : box26277_11_gram15.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box26277_11_gram15_run (by decide +kernel)

private def box26277_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram14_right.bind (run row26277Orientation.signs 15 0xb480b470843070b880b7804387b084b0b47070b880b7804387b084b0b470))).map Grid.toRows)
private def box26277_11_gram16_run0 : Option (Grid 12) := box26277_11_gram16_run0Rows.map Grid.ofRows
private theorem box26277_11_gram16_run0_eq : (box26277_11_gram14_right.bind (run row26277Orientation.signs 15 0xb480b470843070b880b7804387b084b0b47070b880b7804387b084b0b470)) = box26277_11_gram16_run0 := by decide +kernel

private theorem box26277_11_gram16_run : box26277_11_gram14_right.bind (run row26277Orientation.signs 15 0xb480b470843070b880b7804387b084b0b47070b880b7804387b084b0b470) = box26277_11_gram16_run0 :=
  box26277_11_gram16_run0_eq

def box26277_11_gram16 : Tree 12 := .close 15 0xb480b470843070b880b7804387b084b0b47070b880b7804387b084b0b470
private theorem box26277_11_gram16_checked : box26277_11_gram16.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram14_right = true :=
  Tree.checkToFrom_close_eq box26277_11_gram16_run (by decide +kernel)

def box26277_11_gram14 : Tree 12 := .split 17 0x804384b0804384b0804384b080b7807387b1b1755471b541b4705470734071407130 0 11 (126537091984103) box26277_11_gram15 box26277_11_gram16
private theorem box26277_11_gram14_checked : box26277_11_gram14.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram12_right = true :=
  Tree.checkToFrom_split_eq box26277_11_gram14_run box26277_11_gram14_left_eq box26277_11_gram14_right_eq box26277_11_gram15_checked box26277_11_gram16_checked

def box26277_11_gram12 : Tree 12 := .split 9 0x80b787b080b787b080b787b080b3b340b140 0 7 (53145590351446) box26277_11_gram13 box26277_11_gram14
private theorem box26277_11_gram12_checked : box26277_11_gram12.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box26277_11_gram12_run box26277_11_gram12_left_eq box26277_11_gram12_right_eq box26277_11_gram13_checked box26277_11_gram14_checked

def box26277_11_gram8 : Tree 12 := .split 1 0x8073 0 11 (110200287576582) box26277_11_gram9 box26277_11_gram12
private theorem box26277_11_gram8_checked : box26277_11_gram8.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box26277_11_gram8_run box26277_11_gram8_left_eq box26277_11_gram8_right_eq box26277_11_gram9_checked box26277_11_gram12_checked

private def box26277_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram7_right.bind (run row26277Orientation.signs 5 0x70323250504154703270))).map Grid.toRows)
private def box26277_11_gram17_run0 : Option (Grid 12) := box26277_11_gram17_run0Rows.map Grid.ofRows
private theorem box26277_11_gram17_run0_eq : (box26277_11_gram7_right.bind (run row26277Orientation.signs 5 0x70323250504154703270)) = box26277_11_gram17_run0 := by decide +kernel

private theorem box26277_11_gram17_run : box26277_11_gram7_right.bind (run row26277Orientation.signs 5 0x70323250504154703270) = box26277_11_gram17_run0 :=
  box26277_11_gram17_run0_eq

private def box26277_11_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram17_run0 0 0 0 11 (110200287576582) false).map Grid.toRows)
private def box26277_11_gram17_left : Option (Grid 12) := box26277_11_gram17_leftRows.map Grid.ofRows
private theorem box26277_11_gram17_left_eq : splitChild? row26277Orientation.signs box26277_11_gram17_run0 0 0 0 11 (110200287576582) false = box26277_11_gram17_left := by decide +kernel

private def box26277_11_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram17_run0 0 0 0 11 (110200287576582) true).map Grid.toRows)
private def box26277_11_gram17_right : Option (Grid 12) := box26277_11_gram17_rightRows.map Grid.ofRows
private theorem box26277_11_gram17_right_eq : splitChild? row26277Orientation.signs box26277_11_gram17_run0 0 0 0 11 (110200287576582) true = box26277_11_gram17_right := by decide +kernel

private def box26277_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram17_left.bind (run row26277Orientation.signs 1 0xb140))).map Grid.toRows)
private def box26277_11_gram18_run0 : Option (Grid 12) := box26277_11_gram18_run0Rows.map Grid.ofRows
private theorem box26277_11_gram18_run0_eq : (box26277_11_gram17_left.bind (run row26277Orientation.signs 1 0xb140)) = box26277_11_gram18_run0 := by decide +kernel

private theorem box26277_11_gram18_run : box26277_11_gram17_left.bind (run row26277Orientation.signs 1 0xb140) = box26277_11_gram18_run0 :=
  box26277_11_gram18_run0_eq

private def box26277_11_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram18_run0 0 0 0 7 (106779168353506) false).map Grid.toRows)
private def box26277_11_gram18_left : Option (Grid 12) := box26277_11_gram18_leftRows.map Grid.ofRows
private theorem box26277_11_gram18_left_eq : splitChild? row26277Orientation.signs box26277_11_gram18_run0 0 0 0 7 (106779168353506) false = box26277_11_gram18_left := by decide +kernel

private def box26277_11_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram18_run0 0 0 0 7 (106779168353506) true).map Grid.toRows)
private def box26277_11_gram18_right : Option (Grid 12) := box26277_11_gram18_rightRows.map Grid.ofRows
private theorem box26277_11_gram18_right_eq : splitChild? row26277Orientation.signs box26277_11_gram18_run0 0 0 0 7 (106779168353506) true = box26277_11_gram18_right := by decide +kernel

private def box26277_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram18_left.bind (run row26277Orientation.signs 10 0xb4515470b140b410541050b7b175b541b4707140))).map Grid.toRows)
private def box26277_11_gram19_run0 : Option (Grid 12) := box26277_11_gram19_run0Rows.map Grid.ofRows
private theorem box26277_11_gram19_run0_eq : (box26277_11_gram18_left.bind (run row26277Orientation.signs 10 0xb4515470b140b410541050b7b175b541b4707140)) = box26277_11_gram19_run0 := by decide +kernel

private theorem box26277_11_gram19_run : box26277_11_gram18_left.bind (run row26277Orientation.signs 10 0xb4515470b140b410541050b7b175b541b4707140) = box26277_11_gram19_run0 :=
  box26277_11_gram19_run0_eq

def box26277_11_gram19 : Tree 12 := .close 10 0xb4515470b140b410541050b7b175b541b4707140
private theorem box26277_11_gram19_checked : box26277_11_gram19.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram18_left = true :=
  Tree.checkToFrom_close_eq box26277_11_gram19_run (by decide +kernel)

private def box26277_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram18_right.bind (run row26277Orientation.signs 8 0xb310b17571b4b074b541b470b3707140))).map Grid.toRows)
private def box26277_11_gram20_run0 : Option (Grid 12) := box26277_11_gram20_run0Rows.map Grid.ofRows
private theorem box26277_11_gram20_run0_eq : (box26277_11_gram18_right.bind (run row26277Orientation.signs 8 0xb310b17571b4b074b541b470b3707140)) = box26277_11_gram20_run0 := by decide +kernel

private theorem box26277_11_gram20_run : box26277_11_gram18_right.bind (run row26277Orientation.signs 8 0xb310b17571b4b074b541b470b3707140) = box26277_11_gram20_run0 :=
  box26277_11_gram20_run0_eq

def box26277_11_gram20 : Tree 12 := .close 8 0xb310b17571b4b074b541b470b3707140
private theorem box26277_11_gram20_checked : box26277_11_gram20.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram18_right = true :=
  Tree.checkToFrom_close_eq box26277_11_gram20_run (by decide +kernel)

def box26277_11_gram18 : Tree 12 := .split 1 0xb140 0 7 (106779168353506) box26277_11_gram19 box26277_11_gram20
private theorem box26277_11_gram18_checked : box26277_11_gram18.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram17_left = true :=
  Tree.checkToFrom_split_eq box26277_11_gram18_run box26277_11_gram18_left_eq box26277_11_gram18_right_eq box26277_11_gram19_checked box26277_11_gram20_checked

private def box26277_11_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram17_right.bind (run row26277Orientation.signs 3 0xb541b340b140))).map Grid.toRows)
private def box26277_11_gram21_run0 : Option (Grid 12) := box26277_11_gram21_run0Rows.map Grid.ofRows
private theorem box26277_11_gram21_run0_eq : (box26277_11_gram17_right.bind (run row26277Orientation.signs 3 0xb541b340b140)) = box26277_11_gram21_run0 := by decide +kernel

private theorem box26277_11_gram21_run : box26277_11_gram17_right.bind (run row26277Orientation.signs 3 0xb541b340b140) = box26277_11_gram21_run0 :=
  box26277_11_gram21_run0_eq

private def box26277_11_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram21_run0 0 0 0 7 (106843632215275) false).map Grid.toRows)
private def box26277_11_gram21_left : Option (Grid 12) := box26277_11_gram21_leftRows.map Grid.ofRows
private theorem box26277_11_gram21_left_eq : splitChild? row26277Orientation.signs box26277_11_gram21_run0 0 0 0 7 (106843632215275) false = box26277_11_gram21_left := by decide +kernel

private def box26277_11_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram21_run0 0 0 0 7 (106843632215275) true).map Grid.toRows)
private def box26277_11_gram21_right : Option (Grid 12) := box26277_11_gram21_rightRows.map Grid.ofRows
private theorem box26277_11_gram21_right_eq : splitChild? row26277Orientation.signs box26277_11_gram21_run0 0 0 0 7 (106843632215275) true = box26277_11_gram21_right := by decide +kernel

private def box26277_11_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram21_left.bind (run row26277Orientation.signs 19 0x91656574b387817387b17640b130b3878173607287b17640b1756072547187b0764073407140))).map Grid.toRows)
private def box26277_11_gram22_run0 : Option (Grid 12) := box26277_11_gram22_run0Rows.map Grid.ofRows
private theorem box26277_11_gram22_run0_eq : (box26277_11_gram21_left.bind (run row26277Orientation.signs 19 0x91656574b387817387b17640b130b3878173607287b17640b1756072547187b0764073407140)) = box26277_11_gram22_run0 := by decide +kernel

private theorem box26277_11_gram22_run : box26277_11_gram21_left.bind (run row26277Orientation.signs 19 0x91656574b387817387b17640b130b3878173607287b17640b1756072547187b0764073407140) = box26277_11_gram22_run0 :=
  box26277_11_gram22_run0_eq

private def box26277_11_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram22_run0 0 0 0 11 (126537091984103) false).map Grid.toRows)
private def box26277_11_gram22_left : Option (Grid 12) := box26277_11_gram22_leftRows.map Grid.ofRows
private theorem box26277_11_gram22_left_eq : splitChild? row26277Orientation.signs box26277_11_gram22_run0 0 0 0 11 (126537091984103) false = box26277_11_gram22_left := by decide +kernel

private def box26277_11_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_11_gram22_run0 0 0 0 11 (126537091984103) true).map Grid.toRows)
private def box26277_11_gram22_right : Option (Grid 12) := box26277_11_gram22_rightRows.map Grid.ofRows
private theorem box26277_11_gram22_right_eq : splitChild? row26277Orientation.signs box26277_11_gram22_run0 0 0 0 11 (126537091984103) true = box26277_11_gram22_right := by decide +kernel

private def box26277_11_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram22_left.bind (run row26277Orientation.signs 32 0x97b39753b34153419350541093b898b790b7b387908797b5978580b398738573975387b19051b54153415041b130541093b898b785b793b750b7b387918797b587b1b541b130b410b310))).map Grid.toRows)
private def box26277_11_gram23_run0 : Option (Grid 12) := box26277_11_gram23_run0Rows.map Grid.ofRows
private theorem box26277_11_gram23_run0_eq : (box26277_11_gram22_left.bind (run row26277Orientation.signs 32 0x97b39753b34153419350541093b898b790b7b387908797b5978580b398738573975387b19051b54153415041b130541093b898b785b793b750b7b387918797b587b1b541b130b410b310)) = box26277_11_gram23_run0 := by decide +kernel

private def box26277_11_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram23_run0.bind (run row26277Orientation.signs 5 0x97b39753b34153419350))).map Grid.toRows)
private def box26277_11_gram23_run32 : Option (Grid 12) := box26277_11_gram23_run32Rows.map Grid.ofRows
private theorem box26277_11_gram23_run32_eq : (box26277_11_gram23_run0.bind (run row26277Orientation.signs 5 0x97b39753b34153419350)) = box26277_11_gram23_run32 := by decide +kernel

private theorem box26277_11_gram23_run : box26277_11_gram22_left.bind (run row26277Orientation.signs 37 0x97b39753b34153419350541093b898b790b7b387908797b5978580b398738573975387b19051b54153415041b130541093b898b785b793b750b7b387918797b587b1b541b130b410b310) = box26277_11_gram23_run32 :=
  run_from_eq row26277Orientation.signs 32 5 0x97b39753b34153419350541093b898b790b7b387908797b5978580b398738573975387b19051b54153415041b130541093b898b785b793b750b7b387918797b587b1b541b130b410b310 box26277_11_gram23_run0_eq (box26277_11_gram23_run32_eq)

def box26277_11_gram23 : Tree 12 := .close 37 0x97b39753b34153419350541093b898b790b7b387908797b5978580b398738573975387b19051b54153415041b130541093b898b785b793b750b7b387918797b587b1b541b130b410b310
private theorem box26277_11_gram23_checked : box26277_11_gram23.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram22_left = true :=
  Tree.checkToFrom_close_eq box26277_11_gram23_run (by decide +kernel)

private def box26277_11_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram22_right.bind (run row26277Orientation.signs 31 0x937597b393b8987393b893b7978598739753987193b885b793b7b38797b5b573857387b19871b130b38797b5b573817387b1b130b387817387b1b340b130))).map Grid.toRows)
private def box26277_11_gram24_run0 : Option (Grid 12) := box26277_11_gram24_run0Rows.map Grid.ofRows
private theorem box26277_11_gram24_run0_eq : (box26277_11_gram22_right.bind (run row26277Orientation.signs 31 0x937597b393b8987393b893b7978598739753987193b885b793b7b38797b5b573857387b19871b130b38797b5b573817387b1b130b387817387b1b340b130)) = box26277_11_gram24_run0 := by decide +kernel

private theorem box26277_11_gram24_run : box26277_11_gram22_right.bind (run row26277Orientation.signs 31 0x937597b393b8987393b893b7978598739753987193b885b793b7b38797b5b573857387b19871b130b38797b5b573817387b1b130b387817387b1b340b130) = box26277_11_gram24_run0 :=
  box26277_11_gram24_run0_eq

def box26277_11_gram24 : Tree 12 := .close 31 0x937597b393b8987393b893b7978598739753987193b885b793b7b38797b5b573857387b19871b130b38797b5b573817387b1b130b387817387b1b340b130
private theorem box26277_11_gram24_checked : box26277_11_gram24.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram22_right = true :=
  Tree.checkToFrom_close_eq box26277_11_gram24_run (by decide +kernel)

def box26277_11_gram22 : Tree 12 := .split 19 0x91656574b387817387b17640b130b3878173607287b17640b1756072547187b0764073407140 0 11 (126537091984103) box26277_11_gram23 box26277_11_gram24
private theorem box26277_11_gram22_checked : box26277_11_gram22.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram21_left = true :=
  Tree.checkToFrom_split_eq box26277_11_gram22_run box26277_11_gram22_left_eq box26277_11_gram22_right_eq box26277_11_gram23_checked box26277_11_gram24_checked

private def box26277_11_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram21_right.bind (run row26277Orientation.signs 32 0x80538043538282618460865082503250213085b986a996a898a69873527321739753804387b186b1b6819371965184b093b891b896a893b7b38797b5817380737153804387b186b1b6819871b54184b0b140714097b5b375b1759165736481738043703287b186b1b54184b0b4703250b64065406340b140714061406310b175657480b380737153b672607270325341504187b0b4705470b370b2703270764071407320))).map Grid.toRows)
private def box26277_11_gram25_run0 : Option (Grid 12) := box26277_11_gram25_run0Rows.map Grid.ofRows
private theorem box26277_11_gram25_run0_eq : (box26277_11_gram21_right.bind (run row26277Orientation.signs 32 0x80538043538282618460865082503250213085b986a996a898a69873527321739753804387b186b1b6819371965184b093b891b896a893b7b38797b5817380737153804387b186b1b6819871b54184b0b140714097b5b375b1759165736481738043703287b186b1b54184b0b4703250b64065406340b140714061406310b175657480b380737153b672607270325341504187b0b4705470b370b2703270764071407320)) = box26277_11_gram25_run0 := by decide +kernel

private def box26277_11_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram25_run0.bind (run row26277Orientation.signs 32 0x80538043538282618460865082503250213085b986a996a898a69873527321739753804387b186b1b6819371965184b093b891b896a893b7b38797b5817380737153804387b186b1b6819871b54184b0b140714097b5b375b17591657364817380437032))).map Grid.toRows)
private def box26277_11_gram25_run32 : Option (Grid 12) := box26277_11_gram25_run32Rows.map Grid.ofRows
private theorem box26277_11_gram25_run32_eq : (box26277_11_gram25_run0.bind (run row26277Orientation.signs 32 0x80538043538282618460865082503250213085b986a996a898a69873527321739753804387b186b1b6819371965184b093b891b896a893b7b38797b5817380737153804387b186b1b6819871b54184b0b140714097b5b375b17591657364817380437032)) = box26277_11_gram25_run32 := by decide +kernel

private def box26277_11_gram25_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_11_gram25_run32.bind (run row26277Orientation.signs 18 0x80538043538282618460865082503250213085b986a996a898a698735273217397538043))).map Grid.toRows)
private def box26277_11_gram25_run64 : Option (Grid 12) := box26277_11_gram25_run64Rows.map Grid.ofRows
private theorem box26277_11_gram25_run64_eq : (box26277_11_gram25_run32.bind (run row26277Orientation.signs 18 0x80538043538282618460865082503250213085b986a996a898a698735273217397538043)) = box26277_11_gram25_run64 := by decide +kernel

private theorem box26277_11_gram25_run : box26277_11_gram21_right.bind (run row26277Orientation.signs 82 0x80538043538282618460865082503250213085b986a996a898a69873527321739753804387b186b1b6819371965184b093b891b896a893b7b38797b5817380737153804387b186b1b6819871b54184b0b140714097b5b375b1759165736481738043703287b186b1b54184b0b4703250b64065406340b140714061406310b175657480b380737153b672607270325341504187b0b4705470b370b2703270764071407320) = box26277_11_gram25_run64 :=
  run_from_eq row26277Orientation.signs 32 50 0x80538043538282618460865082503250213085b986a996a898a69873527321739753804387b186b1b6819371965184b093b891b896a893b7b38797b5817380737153804387b186b1b6819871b54184b0b140714097b5b375b1759165736481738043703287b186b1b54184b0b4703250b64065406340b140714061406310b175657480b380737153b672607270325341504187b0b4705470b370b2703270764071407320 box26277_11_gram25_run0_eq (run_from_eq row26277Orientation.signs 32 18 0x80538043538282618460865082503250213085b986a996a898a69873527321739753804387b186b1b6819371965184b093b891b896a893b7b38797b5817380737153804387b186b1b6819871b54184b0b140714097b5b375b17591657364817380437032 box26277_11_gram25_run32_eq (box26277_11_gram25_run64_eq))

def box26277_11_gram25 : Tree 12 := .close 82 0x80538043538282618460865082503250213085b986a996a898a69873527321739753804387b186b1b6819371965184b093b891b896a893b7b38797b5817380737153804387b186b1b6819871b54184b0b140714097b5b375b1759165736481738043703287b186b1b54184b0b4703250b64065406340b140714061406310b175657480b380737153b672607270325341504187b0b4705470b370b2703270764071407320
private theorem box26277_11_gram25_checked : box26277_11_gram25.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram21_right = true :=
  Tree.checkToFrom_close_eq box26277_11_gram25_run (by decide +kernel)

def box26277_11_gram21 : Tree 12 := .split 3 0xb541b340b140 0 7 (106843632215275) box26277_11_gram22 box26277_11_gram25
private theorem box26277_11_gram21_checked : box26277_11_gram21.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram17_right = true :=
  Tree.checkToFrom_split_eq box26277_11_gram21_run box26277_11_gram21_left_eq box26277_11_gram21_right_eq box26277_11_gram22_checked box26277_11_gram25_checked

def box26277_11_gram17 : Tree 12 := .split 5 0x70323250504154703270 0 11 (110200287576582) box26277_11_gram18 box26277_11_gram21
private theorem box26277_11_gram17_checked : box26277_11_gram17.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram7_right = true :=
  Tree.checkToFrom_split_eq box26277_11_gram17_run box26277_11_gram17_left_eq box26277_11_gram17_right_eq box26277_11_gram18_checked box26277_11_gram21_checked

def box26277_11_gram7 : Tree 12 := .split 2 0xb130b340 0 7 (80795210297794) box26277_11_gram8 box26277_11_gram17
theorem box26277_11_gram7_checked : box26277_11_gram7.checkToFrom row26277Orientation.signs (fun _ => false) box26277_11_gram6_left = true :=
  Tree.checkToFrom_split_eq box26277_11_gram7_run box26277_11_gram7_left_eq box26277_11_gram7_right_eq box26277_11_gram8_checked box26277_11_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
