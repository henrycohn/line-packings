module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box12.Bounds

/-! # Gram checks for row 26277 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26277_12_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram6_left.bind (run row26277Orientation.signs 4 0xb140b130b273b340))).map Grid.toRows)
private def box26277_12_gram7_run0 : Option (Grid 12) := box26277_12_gram7_run0Rows.map Grid.ofRows
private theorem box26277_12_gram7_run0_eq : (box26277_12_gram6_left.bind (run row26277Orientation.signs 4 0xb140b130b273b340)) = box26277_12_gram7_run0 := by decide +kernel

private theorem box26277_12_gram7_run : box26277_12_gram6_left.bind (run row26277Orientation.signs 4 0xb140b130b273b340) = box26277_12_gram7_run0 :=
  box26277_12_gram7_run0_eq

private def box26277_12_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram7_run0 0 0 0 7 (80662067664412) false).map Grid.toRows)
private def box26277_12_gram7_left : Option (Grid 12) := box26277_12_gram7_leftRows.map Grid.ofRows
private theorem box26277_12_gram7_left_eq : splitChild? row26277Orientation.signs box26277_12_gram7_run0 0 0 0 7 (80662067664412) false = box26277_12_gram7_left := by decide +kernel

private def box26277_12_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram7_run0 0 0 0 7 (80662067664412) true).map Grid.toRows)
private def box26277_12_gram7_right : Option (Grid 12) := box26277_12_gram7_rightRows.map Grid.ofRows
private theorem box26277_12_gram7_right_eq : splitChild? row26277Orientation.signs box26277_12_gram7_run0 0 0 0 7 (80662067664412) true = box26277_12_gram7_right := by decide +kernel

private def box26277_12_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram7_left.bind (run row26277Orientation.signs 2 0x71407130))).map Grid.toRows)
private def box26277_12_gram8_run0 : Option (Grid 12) := box26277_12_gram8_run0Rows.map Grid.ofRows
private theorem box26277_12_gram8_run0_eq : (box26277_12_gram7_left.bind (run row26277Orientation.signs 2 0x71407130)) = box26277_12_gram8_run0 := by decide +kernel

private theorem box26277_12_gram8_run : box26277_12_gram7_left.bind (run row26277Orientation.signs 2 0x71407130) = box26277_12_gram8_run0 :=
  box26277_12_gram8_run0_eq

private def box26277_12_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram8_run0 0 0 0 11 (111568895724614) false).map Grid.toRows)
private def box26277_12_gram8_left : Option (Grid 12) := box26277_12_gram8_leftRows.map Grid.ofRows
private theorem box26277_12_gram8_left_eq : splitChild? row26277Orientation.signs box26277_12_gram8_run0 0 0 0 11 (111568895724614) false = box26277_12_gram8_left := by decide +kernel

private def box26277_12_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram8_run0 0 0 0 11 (111568895724614) true).map Grid.toRows)
private def box26277_12_gram8_right : Option (Grid 12) := box26277_12_gram8_rightRows.map Grid.ofRows
private theorem box26277_12_gram8_right_eq : splitChild? row26277Orientation.signs box26277_12_gram8_run0 0 0 0 11 (111568895724614) true = box26277_12_gram8_right := by decide +kernel

private def box26277_12_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram8_left.bind (run row26277Orientation.signs 8 0x80b3b175b541547050b7b541b340b140))).map Grid.toRows)
private def box26277_12_gram9_run0 : Option (Grid 12) := box26277_12_gram9_run0Rows.map Grid.ofRows
private theorem box26277_12_gram9_run0_eq : (box26277_12_gram8_left.bind (run row26277Orientation.signs 8 0x80b3b175b541547050b7b541b340b140)) = box26277_12_gram9_run0 := by decide +kernel

private theorem box26277_12_gram9_run : box26277_12_gram8_left.bind (run row26277Orientation.signs 8 0x80b3b175b541547050b7b541b340b140) = box26277_12_gram9_run0 :=
  box26277_12_gram9_run0_eq

private def box26277_12_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram9_run0 0 0 0 7 (53625114574435) false).map Grid.toRows)
private def box26277_12_gram9_left : Option (Grid 12) := box26277_12_gram9_leftRows.map Grid.ofRows
private theorem box26277_12_gram9_left_eq : splitChild? row26277Orientation.signs box26277_12_gram9_run0 0 0 0 7 (53625114574435) false = box26277_12_gram9_left := by decide +kernel

private def box26277_12_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram9_run0 0 0 0 7 (53625114574435) true).map Grid.toRows)
private def box26277_12_gram9_right : Option (Grid 12) := box26277_12_gram9_rightRows.map Grid.ofRows
private theorem box26277_12_gram9_right_eq : splitChild? row26277Orientation.signs box26277_12_gram9_run0 0 0 0 7 (53625114574435) true = box26277_12_gram9_right := by decide +kernel

private def box26277_12_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram9_left.bind (run row26277Orientation.signs 32 0x91b898b7b1759175817597b3b573857397538143b34187b084b0b470b140843093b873b885b793b780b7b38797b58043b541b3415341b04187b084b09870b470b140541073b890b780b797b5b17580439051b541b341b041504187b084b05470b14080b750b7b1758043b571b54187b084b0b4707140))).map Grid.toRows)
private def box26277_12_gram10_run0 : Option (Grid 12) := box26277_12_gram10_run0Rows.map Grid.ofRows
private theorem box26277_12_gram10_run0_eq : (box26277_12_gram9_left.bind (run row26277Orientation.signs 32 0x91b898b7b1759175817597b3b573857397538143b34187b084b0b470b140843093b873b885b793b780b7b38797b58043b541b3415341b04187b084b09870b470b140541073b890b780b797b5b17580439051b541b341b041504187b084b05470b14080b750b7b1758043b571b54187b084b0b4707140)) = box26277_12_gram10_run0 := by decide +kernel

private def box26277_12_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram10_run0.bind (run row26277Orientation.signs 27 0x91b898b7b1759175817597b3b573857397538143b34187b084b0b470b140843093b873b885b793b780b7b38797b58043b541b3415341))).map Grid.toRows)
private def box26277_12_gram10_run32 : Option (Grid 12) := box26277_12_gram10_run32Rows.map Grid.ofRows
private theorem box26277_12_gram10_run32_eq : (box26277_12_gram10_run0.bind (run row26277Orientation.signs 27 0x91b898b7b1759175817597b3b573857397538143b34187b084b0b470b140843093b873b885b793b780b7b38797b58043b541b3415341)) = box26277_12_gram10_run32 := by decide +kernel

private theorem box26277_12_gram10_run : box26277_12_gram9_left.bind (run row26277Orientation.signs 59 0x91b898b7b1759175817597b3b573857397538143b34187b084b0b470b140843093b873b885b793b780b7b38797b58043b541b3415341b04187b084b09870b470b140541073b890b780b797b5b17580439051b541b341b041504187b084b05470b14080b750b7b1758043b571b54187b084b0b4707140) = box26277_12_gram10_run32 :=
  run_from_eq row26277Orientation.signs 32 27 0x91b898b7b1759175817597b3b573857397538143b34187b084b0b470b140843093b873b885b793b780b7b38797b58043b541b3415341b04187b084b09870b470b140541073b890b780b797b5b17580439051b541b341b041504187b084b05470b14080b750b7b1758043b571b54187b084b0b4707140 box26277_12_gram10_run0_eq (box26277_12_gram10_run32_eq)

def box26277_12_gram10 : Tree 12 := .close 59 0x91b898b7b1759175817597b3b573857397538143b34187b084b0b470b140843093b873b885b793b780b7b38797b58043b541b3415341b04187b084b09870b470b140541073b890b780b797b5b17580439051b541b341b041504187b084b05470b14080b750b7b1758043b571b54187b084b0b4707140
private theorem box26277_12_gram10_checked : box26277_12_gram10.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram9_left = true :=
  Tree.checkToFrom_close_eq box26277_12_gram10_run (by decide +kernel)

private def box26277_12_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram9_right.bind (run row26277Orientation.signs 7 0x704373b8b341b140b410b1757140))).map Grid.toRows)
private def box26277_12_gram11_run0 : Option (Grid 12) := box26277_12_gram11_run0Rows.map Grid.ofRows
private theorem box26277_12_gram11_run0_eq : (box26277_12_gram9_right.bind (run row26277Orientation.signs 7 0x704373b8b341b140b410b1757140)) = box26277_12_gram11_run0 := by decide +kernel

private theorem box26277_12_gram11_run : box26277_12_gram9_right.bind (run row26277Orientation.signs 7 0x704373b8b341b140b410b1757140) = box26277_12_gram11_run0 :=
  box26277_12_gram11_run0_eq

def box26277_12_gram11 : Tree 12 := .close 7 0x704373b8b341b140b410b1757140
private theorem box26277_12_gram11_checked : box26277_12_gram11.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram9_right = true :=
  Tree.checkToFrom_close_eq box26277_12_gram11_run (by decide +kernel)

def box26277_12_gram9 : Tree 12 := .split 8 0x80b3b175b541547050b7b541b340b140 0 7 (53625114574435) box26277_12_gram10 box26277_12_gram11
private theorem box26277_12_gram9_checked : box26277_12_gram9.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram8_left = true :=
  Tree.checkToFrom_split_eq box26277_12_gram9_run box26277_12_gram9_left_eq box26277_12_gram9_right_eq box26277_12_gram10_checked box26277_12_gram11_checked

private def box26277_12_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram8_right.bind (run row26277Orientation.signs 2 0x80b3b340))).map Grid.toRows)
private def box26277_12_gram12_run0 : Option (Grid 12) := box26277_12_gram12_run0Rows.map Grid.ofRows
private theorem box26277_12_gram12_run0_eq : (box26277_12_gram8_right.bind (run row26277Orientation.signs 2 0x80b3b340)) = box26277_12_gram12_run0 := by decide +kernel

private theorem box26277_12_gram12_run : box26277_12_gram8_right.bind (run row26277Orientation.signs 2 0x80b3b340) = box26277_12_gram12_run0 :=
  box26277_12_gram12_run0_eq

private def box26277_12_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram12_run0 0 0 0 7 (53625114574435) false).map Grid.toRows)
private def box26277_12_gram12_left : Option (Grid 12) := box26277_12_gram12_leftRows.map Grid.ofRows
private theorem box26277_12_gram12_left_eq : splitChild? row26277Orientation.signs box26277_12_gram12_run0 0 0 0 7 (53625114574435) false = box26277_12_gram12_left := by decide +kernel

private def box26277_12_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram12_run0 0 0 0 7 (53625114574435) true).map Grid.toRows)
private def box26277_12_gram12_right : Option (Grid 12) := box26277_12_gram12_rightRows.map Grid.ofRows
private theorem box26277_12_gram12_right_eq : splitChild? row26277Orientation.signs box26277_12_gram12_run0 0 0 0 7 (53625114574435) true = box26277_12_gram12_right := by decide +kernel

private def box26277_12_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram12_left.bind (run row26277Orientation.signs 19 0x80b7804387b084b0b4708740843070b880b7804387b084b080b7804387b084b080b787b0b470))).map Grid.toRows)
private def box26277_12_gram13_run0 : Option (Grid 12) := box26277_12_gram13_run0Rows.map Grid.ofRows
private theorem box26277_12_gram13_run0_eq : (box26277_12_gram12_left.bind (run row26277Orientation.signs 19 0x80b7804387b084b0b4708740843070b880b7804387b084b080b7804387b084b080b787b0b470)) = box26277_12_gram13_run0 := by decide +kernel

private theorem box26277_12_gram13_run : box26277_12_gram12_left.bind (run row26277Orientation.signs 19 0x80b7804387b084b0b4708740843070b880b7804387b084b080b7804387b084b080b787b0b470) = box26277_12_gram13_run0 :=
  box26277_12_gram13_run0_eq

def box26277_12_gram13 : Tree 12 := .close 19 0x80b7804387b084b0b4708740843070b880b7804387b084b080b7804387b084b080b787b0b470
private theorem box26277_12_gram13_checked : box26277_12_gram13.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram12_left = true :=
  Tree.checkToFrom_close_eq box26277_12_gram13_run (by decide +kernel)

private def box26277_12_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram12_right.bind (run row26277Orientation.signs 13 0x804384b080b7807387b1b1755471b54187b0b470547073407140))).map Grid.toRows)
private def box26277_12_gram14_run0 : Option (Grid 12) := box26277_12_gram14_run0Rows.map Grid.ofRows
private theorem box26277_12_gram14_run0_eq : (box26277_12_gram12_right.bind (run row26277Orientation.signs 13 0x804384b080b7807387b1b1755471b54187b0b470547073407140)) = box26277_12_gram14_run0 := by decide +kernel

private theorem box26277_12_gram14_run : box26277_12_gram12_right.bind (run row26277Orientation.signs 13 0x804384b080b7807387b1b1755471b54187b0b470547073407140) = box26277_12_gram14_run0 :=
  box26277_12_gram14_run0_eq

private def box26277_12_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram14_run0 0 0 0 11 (127739171425285) false).map Grid.toRows)
private def box26277_12_gram14_left : Option (Grid 12) := box26277_12_gram14_leftRows.map Grid.ofRows
private theorem box26277_12_gram14_left_eq : splitChild? row26277Orientation.signs box26277_12_gram14_run0 0 0 0 11 (127739171425285) false = box26277_12_gram14_left := by decide +kernel

private def box26277_12_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram14_run0 0 0 0 11 (127739171425285) true).map Grid.toRows)
private def box26277_12_gram14_right : Option (Grid 12) := box26277_12_gram14_rightRows.map Grid.ofRows
private theorem box26277_12_gram14_right_eq : splitChild? row26277Orientation.signs box26277_12_gram14_run0 0 0 0 11 (127739171425285) true = box26277_12_gram14_right := by decide +kernel

private def box26277_12_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram14_left.bind (run row26277Orientation.signs 32 0x975397b1935093b873b891b898b793b791b790b7b3879087978585735081b34187b09870b13085b790b780b7b38797b58573814380439051b541534187b084b054708430b13080b750b7b387804387b084b0b470))).map Grid.toRows)
private def box26277_12_gram15_run0 : Option (Grid 12) := box26277_12_gram15_run0Rows.map Grid.ofRows
private theorem box26277_12_gram15_run0_eq : (box26277_12_gram14_left.bind (run row26277Orientation.signs 32 0x975397b1935093b873b891b898b793b791b790b7b3879087978585735081b34187b09870b13085b790b780b7b38797b58573814380439051b541534187b084b054708430b13080b750b7b387804387b084b0b470)) = box26277_12_gram15_run0 := by decide +kernel

private def box26277_12_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram15_run0.bind (run row26277Orientation.signs 10 0x975397b1935093b873b891b898b793b791b790b7))).map Grid.toRows)
private def box26277_12_gram15_run32 : Option (Grid 12) := box26277_12_gram15_run32Rows.map Grid.ofRows
private theorem box26277_12_gram15_run32_eq : (box26277_12_gram15_run0.bind (run row26277Orientation.signs 10 0x975397b1935093b873b891b898b793b791b790b7)) = box26277_12_gram15_run32 := by decide +kernel

private theorem box26277_12_gram15_run : box26277_12_gram14_left.bind (run row26277Orientation.signs 42 0x975397b1935093b873b891b898b793b791b790b7b3879087978585735081b34187b09870b13085b790b780b7b38797b58573814380439051b541534187b084b054708430b13080b750b7b387804387b084b0b470) = box26277_12_gram15_run32 :=
  run_from_eq row26277Orientation.signs 32 10 0x975397b1935093b873b891b898b793b791b790b7b3879087978585735081b34187b09870b13085b790b780b7b38797b58573814380439051b541534187b084b054708430b13080b750b7b387804387b084b0b470 box26277_12_gram15_run0_eq (box26277_12_gram15_run32_eq)

def box26277_12_gram15 : Tree 12 := .close 42 0x975397b1935093b873b891b898b793b791b790b7b3879087978585735081b34187b09870b13085b790b780b7b38797b58573814380439051b541534187b084b054708430b13080b750b7b387804387b084b0b470
private theorem box26277_12_gram15_checked : box26277_12_gram15.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram14_left = true :=
  Tree.checkToFrom_close_eq box26277_12_gram15_run (by decide +kernel)

private def box26277_12_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram14_right.bind (run row26277Orientation.signs 13 0x807487b0843070b880b7804387b084b080b7804387b084b0b470))).map Grid.toRows)
private def box26277_12_gram16_run0 : Option (Grid 12) := box26277_12_gram16_run0Rows.map Grid.ofRows
private theorem box26277_12_gram16_run0_eq : (box26277_12_gram14_right.bind (run row26277Orientation.signs 13 0x807487b0843070b880b7804387b084b080b7804387b084b0b470)) = box26277_12_gram16_run0 := by decide +kernel

private theorem box26277_12_gram16_run : box26277_12_gram14_right.bind (run row26277Orientation.signs 13 0x807487b0843070b880b7804387b084b080b7804387b084b0b470) = box26277_12_gram16_run0 :=
  box26277_12_gram16_run0_eq

def box26277_12_gram16 : Tree 12 := .close 13 0x807487b0843070b880b7804387b084b080b7804387b084b0b470
private theorem box26277_12_gram16_checked : box26277_12_gram16.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram14_right = true :=
  Tree.checkToFrom_close_eq box26277_12_gram16_run (by decide +kernel)

def box26277_12_gram14 : Tree 12 := .split 13 0x804384b080b7807387b1b1755471b54187b0b470547073407140 0 11 (127739171425285) box26277_12_gram15 box26277_12_gram16
private theorem box26277_12_gram14_checked : box26277_12_gram14.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram12_right = true :=
  Tree.checkToFrom_split_eq box26277_12_gram14_run box26277_12_gram14_left_eq box26277_12_gram14_right_eq box26277_12_gram15_checked box26277_12_gram16_checked

def box26277_12_gram12 : Tree 12 := .split 2 0x80b3b340 0 7 (53625114574435) box26277_12_gram13 box26277_12_gram14
private theorem box26277_12_gram12_checked : box26277_12_gram12.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram8_right = true :=
  Tree.checkToFrom_split_eq box26277_12_gram12_run box26277_12_gram12_left_eq box26277_12_gram12_right_eq box26277_12_gram13_checked box26277_12_gram14_checked

def box26277_12_gram8 : Tree 12 := .split 2 0x71407130 0 11 (111568895724614) box26277_12_gram9 box26277_12_gram12
private theorem box26277_12_gram8_checked : box26277_12_gram8.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram7_left = true :=
  Tree.checkToFrom_split_eq box26277_12_gram8_run box26277_12_gram8_left_eq box26277_12_gram8_right_eq box26277_12_gram9_checked box26277_12_gram12_checked

private def box26277_12_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram7_right.bind (run row26277Orientation.signs 11 0xa5b97032b541b175b672b54150415470327076407140))).map Grid.toRows)
private def box26277_12_gram17_run0 : Option (Grid 12) := box26277_12_gram17_run0Rows.map Grid.ofRows
private theorem box26277_12_gram17_run0_eq : (box26277_12_gram7_right.bind (run row26277Orientation.signs 11 0xa5b97032b541b175b672b54150415470327076407140)) = box26277_12_gram17_run0 := by decide +kernel

private theorem box26277_12_gram17_run : box26277_12_gram7_right.bind (run row26277Orientation.signs 11 0xa5b97032b541b175b672b54150415470327076407140) = box26277_12_gram17_run0 :=
  box26277_12_gram17_run0_eq

private def box26277_12_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram17_run0 0 0 0 11 (111568895724614) false).map Grid.toRows)
private def box26277_12_gram17_left : Option (Grid 12) := box26277_12_gram17_leftRows.map Grid.ofRows
private theorem box26277_12_gram17_left_eq : splitChild? row26277Orientation.signs box26277_12_gram17_run0 0 0 0 11 (111568895724614) false = box26277_12_gram17_left := by decide +kernel

private def box26277_12_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram17_run0 0 0 0 11 (111568895724614) true).map Grid.toRows)
private def box26277_12_gram17_right : Option (Grid 12) := box26277_12_gram17_rightRows.map Grid.ofRows
private theorem box26277_12_gram17_right_eq : splitChild? row26277Orientation.signs box26277_12_gram17_run0 0 0 0 11 (111568895724614) true = box26277_12_gram17_right := by decide +kernel

private def box26277_12_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram17_left.bind (run row26277Orientation.signs 3 0x70323250b140))).map Grid.toRows)
private def box26277_12_gram18_run0 : Option (Grid 12) := box26277_12_gram18_run0Rows.map Grid.ofRows
private theorem box26277_12_gram18_run0_eq : (box26277_12_gram17_left.bind (run row26277Orientation.signs 3 0x70323250b140)) = box26277_12_gram18_run0 := by decide +kernel

private theorem box26277_12_gram18_run : box26277_12_gram17_left.bind (run row26277Orientation.signs 3 0x70323250b140) = box26277_12_gram18_run0 :=
  box26277_12_gram18_run0_eq

private def box26277_12_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram18_run0 0 0 0 7 (106557198156234) false).map Grid.toRows)
private def box26277_12_gram18_left : Option (Grid 12) := box26277_12_gram18_leftRows.map Grid.ofRows
private theorem box26277_12_gram18_left_eq : splitChild? row26277Orientation.signs box26277_12_gram18_run0 0 0 0 7 (106557198156234) false = box26277_12_gram18_left := by decide +kernel

private def box26277_12_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram18_run0 0 0 0 7 (106557198156234) true).map Grid.toRows)
private def box26277_12_gram18_right : Option (Grid 12) := box26277_12_gram18_rightRows.map Grid.ofRows
private theorem box26277_12_gram18_right_eq : splitChild? row26277Orientation.signs box26277_12_gram18_run0 0 0 0 7 (106557198156234) true = box26277_12_gram18_right := by decide +kernel

private def box26277_12_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram18_left.bind (run row26277Orientation.signs 9 0x71b5b541b140b410541050b7b175b4707140))).map Grid.toRows)
private def box26277_12_gram19_run0 : Option (Grid 12) := box26277_12_gram19_run0Rows.map Grid.ofRows
private theorem box26277_12_gram19_run0_eq : (box26277_12_gram18_left.bind (run row26277Orientation.signs 9 0x71b5b541b140b410541050b7b175b4707140)) = box26277_12_gram19_run0 := by decide +kernel

private theorem box26277_12_gram19_run : box26277_12_gram18_left.bind (run row26277Orientation.signs 9 0x71b5b541b140b410541050b7b175b4707140) = box26277_12_gram19_run0 :=
  box26277_12_gram19_run0_eq

def box26277_12_gram19 : Tree 12 := .close 9 0x71b5b541b140b410541050b7b175b4707140
private theorem box26277_12_gram19_checked : box26277_12_gram19.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram18_left = true :=
  Tree.checkToFrom_close_eq box26277_12_gram19_run (by decide +kernel)

private def box26277_12_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram18_right.bind (run row26277Orientation.signs 7 0xb310b17571b4b074b470b3707140))).map Grid.toRows)
private def box26277_12_gram20_run0 : Option (Grid 12) := box26277_12_gram20_run0Rows.map Grid.ofRows
private theorem box26277_12_gram20_run0_eq : (box26277_12_gram18_right.bind (run row26277Orientation.signs 7 0xb310b17571b4b074b470b3707140)) = box26277_12_gram20_run0 := by decide +kernel

private theorem box26277_12_gram20_run : box26277_12_gram18_right.bind (run row26277Orientation.signs 7 0xb310b17571b4b074b470b3707140) = box26277_12_gram20_run0 :=
  box26277_12_gram20_run0_eq

def box26277_12_gram20 : Tree 12 := .close 7 0xb310b17571b4b074b470b3707140
private theorem box26277_12_gram20_checked : box26277_12_gram20.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram18_right = true :=
  Tree.checkToFrom_close_eq box26277_12_gram20_run (by decide +kernel)

def box26277_12_gram18 : Tree 12 := .split 3 0x70323250b140 0 7 (106557198156234) box26277_12_gram19 box26277_12_gram20
private theorem box26277_12_gram18_checked : box26277_12_gram18.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram17_left = true :=
  Tree.checkToFrom_split_eq box26277_12_gram18_run box26277_12_gram18_left_eq box26277_12_gram18_right_eq box26277_12_gram19_checked box26277_12_gram20_checked

private def box26277_12_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram17_right.bind (run row26277Orientation.signs 2 0x87b3b340))).map Grid.toRows)
private def box26277_12_gram21_run0 : Option (Grid 12) := box26277_12_gram21_run0Rows.map Grid.ofRows
private theorem box26277_12_gram21_run0_eq : (box26277_12_gram17_right.bind (run row26277Orientation.signs 2 0x87b3b340)) = box26277_12_gram21_run0 := by decide +kernel

private theorem box26277_12_gram21_run : box26277_12_gram17_right.bind (run row26277Orientation.signs 2 0x87b3b340) = box26277_12_gram21_run0 :=
  box26277_12_gram21_run0_eq

private def box26277_12_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram21_run0 0 0 0 7 (106604928303729) false).map Grid.toRows)
private def box26277_12_gram21_left : Option (Grid 12) := box26277_12_gram21_leftRows.map Grid.ofRows
private theorem box26277_12_gram21_left_eq : splitChild? row26277Orientation.signs box26277_12_gram21_run0 0 0 0 7 (106604928303729) false = box26277_12_gram21_left := by decide +kernel

private def box26277_12_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram21_run0 0 0 0 7 (106604928303729) true).map Grid.toRows)
private def box26277_12_gram21_right : Option (Grid 12) := box26277_12_gram21_rightRows.map Grid.ofRows
private theorem box26277_12_gram21_right_eq : splitChild? row26277Orientation.signs box26277_12_gram21_run0 0 0 0 7 (106604928303729) true = box26277_12_gram21_right := by decide +kernel

private def box26277_12_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram21_left.bind (run row26277Orientation.signs 16 0xb3878173607287b17640b130b3878173607287b17640b1758073607273407140))).map Grid.toRows)
private def box26277_12_gram22_run0 : Option (Grid 12) := box26277_12_gram22_run0Rows.map Grid.ofRows
private theorem box26277_12_gram22_run0_eq : (box26277_12_gram21_left.bind (run row26277Orientation.signs 16 0xb3878173607287b17640b130b3878173607287b17640b1758073607273407140)) = box26277_12_gram22_run0 := by decide +kernel

private theorem box26277_12_gram22_run : box26277_12_gram21_left.bind (run row26277Orientation.signs 16 0xb3878173607287b17640b130b3878173607287b17640b1758073607273407140) = box26277_12_gram22_run0 :=
  box26277_12_gram22_run0_eq

private def box26277_12_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram22_run0 0 0 0 11 (127739171425285) false).map Grid.toRows)
private def box26277_12_gram22_left : Option (Grid 12) := box26277_12_gram22_leftRows.map Grid.ofRows
private theorem box26277_12_gram22_left_eq : splitChild? row26277Orientation.signs box26277_12_gram22_run0 0 0 0 11 (127739171425285) false = box26277_12_gram22_left := by decide +kernel

private def box26277_12_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram22_run0 0 0 0 11 (127739171425285) true).map Grid.toRows)
private def box26277_12_gram22_right : Option (Grid 12) := box26277_12_gram22_rightRows.map Grid.ofRows
private theorem box26277_12_gram22_right_eq : splitChild? row26277Orientation.signs box26277_12_gram22_run0 0 0 0 11 (127739171425285) true = box26277_12_gram22_right := by decide +kernel

private def box26277_12_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram22_left.bind (run row26277Orientation.signs 32 0x86a996a898b586b1b681b541985096506540541098b785b790b7908797b59785907580b3857387b186b19871b5415341504187b05470b130541085b750b7b38797b59165657480b3817387b1b541b6407640b130b310))).map Grid.toRows)
private def box26277_12_gram23_run0 : Option (Grid 12) := box26277_12_gram23_run0Rows.map Grid.ofRows
private theorem box26277_12_gram23_run0_eq : (box26277_12_gram22_left.bind (run row26277Orientation.signs 32 0x86a996a898b586b1b681b541985096506540541098b785b790b7908797b59785907580b3857387b186b19871b5415341504187b05470b130541085b750b7b38797b59165657480b3817387b1b541b6407640b130b310)) = box26277_12_gram23_run0 := by decide +kernel

private def box26277_12_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram23_run0.bind (run row26277Orientation.signs 11 0x86a996a898b586b1b681b541985096506540541098b7))).map Grid.toRows)
private def box26277_12_gram23_run32 : Option (Grid 12) := box26277_12_gram23_run32Rows.map Grid.ofRows
private theorem box26277_12_gram23_run32_eq : (box26277_12_gram23_run0.bind (run row26277Orientation.signs 11 0x86a996a898b586b1b681b541985096506540541098b7)) = box26277_12_gram23_run32 := by decide +kernel

private theorem box26277_12_gram23_run : box26277_12_gram22_left.bind (run row26277Orientation.signs 43 0x86a996a898b586b1b681b541985096506540541098b785b790b7908797b59785907580b3857387b186b19871b5415341504187b05470b130541085b750b7b38797b59165657480b3817387b1b541b6407640b130b310) = box26277_12_gram23_run32 :=
  run_from_eq row26277Orientation.signs 32 11 0x86a996a898b586b1b681b541985096506540541098b785b790b7908797b59785907580b3857387b186b19871b5415341504187b05470b130541085b750b7b38797b59165657480b3817387b1b541b6407640b130b310 box26277_12_gram23_run0_eq (box26277_12_gram23_run32_eq)

def box26277_12_gram23 : Tree 12 := .close 43 0x86a996a898b586b1b681b541985096506540541098b785b790b7908797b59785907580b3857387b186b19871b5415341504187b05470b130541085b750b7b38797b59165657480b3817387b1b541b6407640b130b310
private theorem box26277_12_gram23_checked : box26277_12_gram23.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram22_left = true :=
  Tree.checkToFrom_close_eq box26277_12_gram23_run (by decide +kernel)

private def box26277_12_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram22_right.bind (run row26277Orientation.signs 18 0x85b7817387b1b130b38797b5b573817387b1b130b387817387b1b130b387817387b1b130))).map Grid.toRows)
private def box26277_12_gram24_run0 : Option (Grid 12) := box26277_12_gram24_run0Rows.map Grid.ofRows
private theorem box26277_12_gram24_run0_eq : (box26277_12_gram22_right.bind (run row26277Orientation.signs 18 0x85b7817387b1b130b38797b5b573817387b1b130b387817387b1b130b387817387b1b130)) = box26277_12_gram24_run0 := by decide +kernel

private theorem box26277_12_gram24_run : box26277_12_gram22_right.bind (run row26277Orientation.signs 18 0x85b7817387b1b130b38797b5b573817387b1b130b387817387b1b130b387817387b1b130) = box26277_12_gram24_run0 :=
  box26277_12_gram24_run0_eq

private def box26277_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram24_run0 0 0 0 7 (93633497984070) false).map Grid.toRows)
private def box26277_12_gram24_left : Option (Grid 12) := box26277_12_gram24_leftRows.map Grid.ofRows
private theorem box26277_12_gram24_left_eq : splitChild? row26277Orientation.signs box26277_12_gram24_run0 0 0 0 7 (93633497984070) false = box26277_12_gram24_left := by decide +kernel

private def box26277_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_12_gram24_run0 0 0 0 7 (93633497984070) true).map Grid.toRows)
private def box26277_12_gram24_right : Option (Grid 12) := box26277_12_gram24_rightRows.map Grid.ofRows
private theorem box26277_12_gram24_right_eq : splitChild? row26277Orientation.signs box26277_12_gram24_run0 0 0 0 7 (93633497984070) true = box26277_12_gram24_right := by decide +kernel

private def box26277_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram24_left.bind (run row26277Orientation.signs 19 0xb985b573857398b187b19871b3415341b387918797b5b17591656574b5738173547173407140))).map Grid.toRows)
private def box26277_12_gram25_run0 : Option (Grid 12) := box26277_12_gram25_run0Rows.map Grid.ofRows
private theorem box26277_12_gram25_run0_eq : (box26277_12_gram24_left.bind (run row26277Orientation.signs 19 0xb985b573857398b187b19871b3415341b387918797b5b17591656574b5738173547173407140)) = box26277_12_gram25_run0 := by decide +kernel

private theorem box26277_12_gram25_run : box26277_12_gram24_left.bind (run row26277Orientation.signs 19 0xb985b573857398b187b19871b3415341b387918797b5b17591656574b5738173547173407140) = box26277_12_gram25_run0 :=
  box26277_12_gram25_run0_eq

def box26277_12_gram25 : Tree 12 := .close 19 0xb985b573857398b187b19871b3415341b387918797b5b17591656574b5738173547173407140
private theorem box26277_12_gram25_checked : box26277_12_gram25.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram24_left = true :=
  Tree.checkToFrom_close_eq box26277_12_gram25_run (by decide +kernel)

private def box26277_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram24_right.bind (run row26277Orientation.signs 32 0x52a9a2859285a265657492b38573927382735273a56298b187b198719371b341534132b076406540b13093b891b898b785b793b750b7b38797b5a2859275b175a26591656574b5738573827352738173607287b15471534150415470b2703270764073407140))).map Grid.toRows)
private def box26277_12_gram26_run0 : Option (Grid 12) := box26277_12_gram26_run0Rows.map Grid.ofRows
private theorem box26277_12_gram26_run0_eq : (box26277_12_gram24_right.bind (run row26277Orientation.signs 32 0x52a9a2859285a265657492b38573927382735273a56298b187b198719371b341534132b076406540b13093b891b898b785b793b750b7b38797b5a2859275b175a26591656574b5738573827352738173607287b15471534150415470b2703270764073407140)) = box26277_12_gram26_run0 := by decide +kernel

private def box26277_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram26_run0.bind (run row26277Orientation.signs 19 0x52a9a2859285a265657492b38573927382735273a56298b187b198719371b341534132b07640))).map Grid.toRows)
private def box26277_12_gram26_run32 : Option (Grid 12) := box26277_12_gram26_run32Rows.map Grid.ofRows
private theorem box26277_12_gram26_run32_eq : (box26277_12_gram26_run0.bind (run row26277Orientation.signs 19 0x52a9a2859285a265657492b38573927382735273a56298b187b198719371b341534132b07640)) = box26277_12_gram26_run32 := by decide +kernel

private theorem box26277_12_gram26_run : box26277_12_gram24_right.bind (run row26277Orientation.signs 51 0x52a9a2859285a265657492b38573927382735273a56298b187b198719371b341534132b076406540b13093b891b898b785b793b750b7b38797b5a2859275b175a26591656574b5738573827352738173607287b15471534150415470b2703270764073407140) = box26277_12_gram26_run32 :=
  run_from_eq row26277Orientation.signs 32 19 0x52a9a2859285a265657492b38573927382735273a56298b187b198719371b341534132b076406540b13093b891b898b785b793b750b7b38797b5a2859275b175a26591656574b5738573827352738173607287b15471534150415470b2703270764073407140 box26277_12_gram26_run0_eq (box26277_12_gram26_run32_eq)

def box26277_12_gram26 : Tree 12 := .close 51 0x52a9a2859285a265657492b38573927382735273a56298b187b198719371b341534132b076406540b13093b891b898b785b793b750b7b38797b5a2859275b175a26591656574b5738573827352738173607287b15471534150415470b2703270764073407140
private theorem box26277_12_gram26_checked : box26277_12_gram26.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram24_right = true :=
  Tree.checkToFrom_close_eq box26277_12_gram26_run (by decide +kernel)

def box26277_12_gram24 : Tree 12 := .split 18 0x85b7817387b1b130b38797b5b573817387b1b130b387817387b1b130b387817387b1b130 0 7 (93633497984070) box26277_12_gram25 box26277_12_gram26
private theorem box26277_12_gram24_checked : box26277_12_gram24.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram22_right = true :=
  Tree.checkToFrom_split_eq box26277_12_gram24_run box26277_12_gram24_left_eq box26277_12_gram24_right_eq box26277_12_gram25_checked box26277_12_gram26_checked

def box26277_12_gram22 : Tree 12 := .split 16 0xb3878173607287b17640b130b3878173607287b17640b1758073607273407140 0 11 (127739171425285) box26277_12_gram23 box26277_12_gram24
private theorem box26277_12_gram22_checked : box26277_12_gram22.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram21_left = true :=
  Tree.checkToFrom_split_eq box26277_12_gram22_run box26277_12_gram22_left_eq box26277_12_gram22_right_eq box26277_12_gram23_checked box26277_12_gram24_checked

private def box26277_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram21_right.bind (run row26277Orientation.signs 32 0x98a6987597b38573975387538653965085b993b896a8b387907590b49873975387b186b1b6819371945193b891b8987193b7b38797b5b375b175916573648573817387b1b541b470b64065406340b140714061406310b1757153607270325341504132b0b4705470b370b270764071407320))).map Grid.toRows)
private def box26277_12_gram27_run0 : Option (Grid 12) := box26277_12_gram27_run0Rows.map Grid.ofRows
private theorem box26277_12_gram27_run0_eq : (box26277_12_gram21_right.bind (run row26277Orientation.signs 32 0x98a6987597b38573975387538653965085b993b896a8b387907590b49873975387b186b1b6819371945193b891b8987193b7b38797b5b375b175916573648573817387b1b541b470b64065406340b140714061406310b1757153607270325341504132b0b4705470b370b270764071407320)) = box26277_12_gram27_run0 := by decide +kernel

private def box26277_12_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_12_gram27_run0.bind (run row26277Orientation.signs 25 0x98a6987597b38573975387538653965085b993b896a8b387907590b49873975387b186b1b6819371945193b891b8987193b7))).map Grid.toRows)
private def box26277_12_gram27_run32 : Option (Grid 12) := box26277_12_gram27_run32Rows.map Grid.ofRows
private theorem box26277_12_gram27_run32_eq : (box26277_12_gram27_run0.bind (run row26277Orientation.signs 25 0x98a6987597b38573975387538653965085b993b896a8b387907590b49873975387b186b1b6819371945193b891b8987193b7)) = box26277_12_gram27_run32 := by decide +kernel

private theorem box26277_12_gram27_run : box26277_12_gram21_right.bind (run row26277Orientation.signs 57 0x98a6987597b38573975387538653965085b993b896a8b387907590b49873975387b186b1b6819371945193b891b8987193b7b38797b5b375b175916573648573817387b1b541b470b64065406340b140714061406310b1757153607270325341504132b0b4705470b370b270764071407320) = box26277_12_gram27_run32 :=
  run_from_eq row26277Orientation.signs 32 25 0x98a6987597b38573975387538653965085b993b896a8b387907590b49873975387b186b1b6819371945193b891b8987193b7b38797b5b375b175916573648573817387b1b541b470b64065406340b140714061406310b1757153607270325341504132b0b4705470b370b270764071407320 box26277_12_gram27_run0_eq (box26277_12_gram27_run32_eq)

def box26277_12_gram27 : Tree 12 := .close 57 0x98a6987597b38573975387538653965085b993b896a8b387907590b49873975387b186b1b6819371945193b891b8987193b7b38797b5b375b175916573648573817387b1b541b470b64065406340b140714061406310b1757153607270325341504132b0b4705470b370b270764071407320
private theorem box26277_12_gram27_checked : box26277_12_gram27.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram21_right = true :=
  Tree.checkToFrom_close_eq box26277_12_gram27_run (by decide +kernel)

def box26277_12_gram21 : Tree 12 := .split 2 0x87b3b340 0 7 (106604928303729) box26277_12_gram22 box26277_12_gram27
private theorem box26277_12_gram21_checked : box26277_12_gram21.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram17_right = true :=
  Tree.checkToFrom_split_eq box26277_12_gram21_run box26277_12_gram21_left_eq box26277_12_gram21_right_eq box26277_12_gram22_checked box26277_12_gram27_checked

def box26277_12_gram17 : Tree 12 := .split 11 0xa5b97032b541b175b672b54150415470327076407140 0 11 (111568895724614) box26277_12_gram18 box26277_12_gram21
private theorem box26277_12_gram17_checked : box26277_12_gram17.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram7_right = true :=
  Tree.checkToFrom_split_eq box26277_12_gram17_run box26277_12_gram17_left_eq box26277_12_gram17_right_eq box26277_12_gram18_checked box26277_12_gram21_checked

def box26277_12_gram7 : Tree 12 := .split 4 0xb140b130b273b340 0 7 (80662067664412) box26277_12_gram8 box26277_12_gram17
theorem box26277_12_gram7_checked : box26277_12_gram7.checkToFrom row26277Orientation.signs (fun _ => false) box26277_12_gram6_left = true :=
  Tree.checkToFrom_split_eq box26277_12_gram7_run box26277_12_gram7_left_eq box26277_12_gram7_right_eq box26277_12_gram8_checked box26277_12_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
