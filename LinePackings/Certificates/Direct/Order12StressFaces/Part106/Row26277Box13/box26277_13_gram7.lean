module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box13.Bounds

/-! # Gram checks for row 26277 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26277_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram6_left.bind (run row26277Orientation.signs 2 0xb130b340))).map Grid.toRows)
private def box26277_13_gram7_run0 : Option (Grid 12) := box26277_13_gram7_run0Rows.map Grid.ofRows
private theorem box26277_13_gram7_run0_eq : (box26277_13_gram6_left.bind (run row26277Orientation.signs 2 0xb130b340)) = box26277_13_gram7_run0 := by decide +kernel

private theorem box26277_13_gram7_run : box26277_13_gram6_left.bind (run row26277Orientation.signs 2 0xb130b340) = box26277_13_gram7_run0 :=
  box26277_13_gram7_run0_eq

private def box26277_13_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram7_run0 0 0 0 7 (80526323947531) false).map Grid.toRows)
private def box26277_13_gram7_left : Option (Grid 12) := box26277_13_gram7_leftRows.map Grid.ofRows
private theorem box26277_13_gram7_left_eq : splitChild? row26277Orientation.signs box26277_13_gram7_run0 0 0 0 7 (80526323947531) false = box26277_13_gram7_left := by decide +kernel

private def box26277_13_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram7_run0 0 0 0 7 (80526323947531) true).map Grid.toRows)
private def box26277_13_gram7_right : Option (Grid 12) := box26277_13_gram7_rightRows.map Grid.ofRows
private theorem box26277_13_gram7_right_eq : splitChild? row26277Orientation.signs box26277_13_gram7_run0 0 0 0 7 (80526323947531) true = box26277_13_gram7_right := by decide +kernel

private def box26277_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram7_left.bind (run row26277Orientation.signs 3 0x714071307340))).map Grid.toRows)
private def box26277_13_gram8_run0 : Option (Grid 12) := box26277_13_gram8_run0Rows.map Grid.ofRows
private theorem box26277_13_gram8_run0_eq : (box26277_13_gram7_left.bind (run row26277Orientation.signs 3 0x714071307340)) = box26277_13_gram8_run0 := by decide +kernel

private theorem box26277_13_gram8_run : box26277_13_gram7_left.bind (run row26277Orientation.signs 3 0x714071307340) = box26277_13_gram8_run0 :=
  box26277_13_gram8_run0_eq

private def box26277_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram8_run0 0 0 0 11 (112952376294227) false).map Grid.toRows)
private def box26277_13_gram8_left : Option (Grid 12) := box26277_13_gram8_leftRows.map Grid.ofRows
private theorem box26277_13_gram8_left_eq : splitChild? row26277Orientation.signs box26277_13_gram8_run0 0 0 0 11 (112952376294227) false = box26277_13_gram8_left := by decide +kernel

private def box26277_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram8_run0 0 0 0 11 (112952376294227) true).map Grid.toRows)
private def box26277_13_gram8_right : Option (Grid 12) := box26277_13_gram8_rightRows.map Grid.ofRows
private theorem box26277_13_gram8_right_eq : splitChild? row26277Orientation.signs box26277_13_gram8_run0 0 0 0 11 (112952376294227) true = box26277_13_gram8_right := by decide +kernel

private def box26277_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram8_left.bind (run row26277Orientation.signs 8 0xb175b541547050b780b3b541b340b140))).map Grid.toRows)
private def box26277_13_gram9_run0 : Option (Grid 12) := box26277_13_gram9_run0Rows.map Grid.ofRows
private theorem box26277_13_gram9_run0_eq : (box26277_13_gram8_left.bind (run row26277Orientation.signs 8 0xb175b541547050b780b3b541b340b140)) = box26277_13_gram9_run0 := by decide +kernel

private theorem box26277_13_gram9_run : box26277_13_gram8_left.bind (run row26277Orientation.signs 8 0xb175b541547050b780b3b541b340b140) = box26277_13_gram9_run0 :=
  box26277_13_gram9_run0_eq

private def box26277_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram9_run0 0 0 0 7 (54104308024929) false).map Grid.toRows)
private def box26277_13_gram9_left : Option (Grid 12) := box26277_13_gram9_leftRows.map Grid.ofRows
private theorem box26277_13_gram9_left_eq : splitChild? row26277Orientation.signs box26277_13_gram9_run0 0 0 0 7 (54104308024929) false = box26277_13_gram9_left := by decide +kernel

private def box26277_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram9_run0 0 0 0 7 (54104308024929) true).map Grid.toRows)
private def box26277_13_gram9_right : Option (Grid 12) := box26277_13_gram9_rightRows.map Grid.ofRows
private theorem box26277_13_gram9_right_eq : splitChild? row26277Orientation.signs box26277_13_gram9_run0 0 0 0 7 (54104308024929) true = box26277_13_gram9_right := by decide +kernel

private def box26277_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram9_left.bind (run row26277Orientation.signs 32 0x917597b191b898b7b175817585739753814387b084b0b470b140843093b873b885b793b780b7b38797b58043b541b341b04187b084b09870b470b14090b780b797b5b17580b39051b541b3415341b04187b05470b14080b750b7b1759175804384b1b571547187b0b47073407140))).map Grid.toRows)
private def box26277_13_gram10_run0 : Option (Grid 12) := box26277_13_gram10_run0Rows.map Grid.ofRows
private theorem box26277_13_gram10_run0_eq : (box26277_13_gram9_left.bind (run row26277Orientation.signs 32 0x917597b191b898b7b175817585739753814387b084b0b470b140843093b873b885b793b780b7b38797b58043b541b341b04187b084b09870b470b14090b780b797b5b17580b39051b541b3415341b04187b05470b14080b750b7b1759175804384b1b571547187b0b47073407140)) = box26277_13_gram10_run0 := by decide +kernel

private def box26277_13_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram10_run0.bind (run row26277Orientation.signs 23 0x917597b191b898b7b175817585739753814387b084b0b470b140843093b873b885b793b780b7b38797b58043b541))).map Grid.toRows)
private def box26277_13_gram10_run32 : Option (Grid 12) := box26277_13_gram10_run32Rows.map Grid.ofRows
private theorem box26277_13_gram10_run32_eq : (box26277_13_gram10_run0.bind (run row26277Orientation.signs 23 0x917597b191b898b7b175817585739753814387b084b0b470b140843093b873b885b793b780b7b38797b58043b541)) = box26277_13_gram10_run32 := by decide +kernel

private theorem box26277_13_gram10_run : box26277_13_gram9_left.bind (run row26277Orientation.signs 55 0x917597b191b898b7b175817585739753814387b084b0b470b140843093b873b885b793b780b7b38797b58043b541b341b04187b084b09870b470b14090b780b797b5b17580b39051b541b3415341b04187b05470b14080b750b7b1759175804384b1b571547187b0b47073407140) = box26277_13_gram10_run32 :=
  run_from_eq row26277Orientation.signs 32 23 0x917597b191b898b7b175817585739753814387b084b0b470b140843093b873b885b793b780b7b38797b58043b541b341b04187b084b09870b470b14090b780b797b5b17580b39051b541b3415341b04187b05470b14080b750b7b1759175804384b1b571547187b0b47073407140 box26277_13_gram10_run0_eq (box26277_13_gram10_run32_eq)

def box26277_13_gram10 : Tree 12 := .close 55 0x917597b191b898b7b175817585739753814387b084b0b470b140843093b873b885b793b780b7b38797b58043b541b341b04187b084b09870b470b14090b780b797b5b17580b39051b541b3415341b04187b05470b14080b750b7b1759175804384b1b571547187b0b47073407140
private theorem box26277_13_gram10_checked : box26277_13_gram10.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box26277_13_gram10_run (by decide +kernel)

private def box26277_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram9_right.bind (run row26277Orientation.signs 26 0x97b39753b3415341b130b410541093b873b898b793b7b38797b587b1b541b341b041504187b05470b140b410541050b7b1757140))).map Grid.toRows)
private def box26277_13_gram11_run0 : Option (Grid 12) := box26277_13_gram11_run0Rows.map Grid.ofRows
private theorem box26277_13_gram11_run0_eq : (box26277_13_gram9_right.bind (run row26277Orientation.signs 26 0x97b39753b3415341b130b410541093b873b898b793b7b38797b587b1b541b341b041504187b05470b140b410541050b7b1757140)) = box26277_13_gram11_run0 := by decide +kernel

private theorem box26277_13_gram11_run : box26277_13_gram9_right.bind (run row26277Orientation.signs 26 0x97b39753b3415341b130b410541093b873b898b793b7b38797b587b1b541b341b041504187b05470b140b410541050b7b1757140) = box26277_13_gram11_run0 :=
  box26277_13_gram11_run0_eq

def box26277_13_gram11 : Tree 12 := .close 26 0x97b39753b3415341b130b410541093b873b898b793b7b38797b587b1b541b341b041504187b05470b140b410541050b7b1757140
private theorem box26277_13_gram11_checked : box26277_13_gram11.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram9_right = true :=
  Tree.checkToFrom_close_eq box26277_13_gram11_run (by decide +kernel)

def box26277_13_gram9 : Tree 12 := .split 8 0xb175b541547050b780b3b541b340b140 0 7 (54104308024929) box26277_13_gram10 box26277_13_gram11
private theorem box26277_13_gram9_checked : box26277_13_gram9.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box26277_13_gram9_run box26277_13_gram9_left_eq box26277_13_gram9_right_eq box26277_13_gram10_checked box26277_13_gram11_checked

private def box26277_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram8_right.bind (run row26277Orientation.signs 9 0x80b787b080b787b080b787b080b3b340b140))).map Grid.toRows)
private def box26277_13_gram12_run0 : Option (Grid 12) := box26277_13_gram12_run0Rows.map Grid.ofRows
private theorem box26277_13_gram12_run0_eq : (box26277_13_gram8_right.bind (run row26277Orientation.signs 9 0x80b787b080b787b080b787b080b3b340b140)) = box26277_13_gram12_run0 := by decide +kernel

private theorem box26277_13_gram12_run : box26277_13_gram8_right.bind (run row26277Orientation.signs 9 0x80b787b080b787b080b787b080b3b340b140) = box26277_13_gram12_run0 :=
  box26277_13_gram12_run0_eq

private def box26277_13_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram12_run0 0 0 0 7 (54104308024929) false).map Grid.toRows)
private def box26277_13_gram12_left : Option (Grid 12) := box26277_13_gram12_leftRows.map Grid.ofRows
private theorem box26277_13_gram12_left_eq : splitChild? row26277Orientation.signs box26277_13_gram12_run0 0 0 0 7 (54104308024929) false = box26277_13_gram12_left := by decide +kernel

private def box26277_13_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram12_run0 0 0 0 7 (54104308024929) true).map Grid.toRows)
private def box26277_13_gram12_right : Option (Grid 12) := box26277_13_gram12_rightRows.map Grid.ofRows
private theorem box26277_13_gram12_right_eq : splitChild? row26277Orientation.signs box26277_13_gram12_run0 0 0 0 7 (54104308024929) true = box26277_13_gram12_right := by decide +kernel

private def box26277_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram12_left.bind (run row26277Orientation.signs 24 0xb480b470843070b880b7804387b084b08740843070b880b7804387b084b080b7804387b084b080b7804387b084b0b470))).map Grid.toRows)
private def box26277_13_gram13_run0 : Option (Grid 12) := box26277_13_gram13_run0Rows.map Grid.ofRows
private theorem box26277_13_gram13_run0_eq : (box26277_13_gram12_left.bind (run row26277Orientation.signs 24 0xb480b470843070b880b7804387b084b08740843070b880b7804387b084b080b7804387b084b080b7804387b084b0b470)) = box26277_13_gram13_run0 := by decide +kernel

private theorem box26277_13_gram13_run : box26277_13_gram12_left.bind (run row26277Orientation.signs 24 0xb480b470843070b880b7804387b084b08740843070b880b7804387b084b080b7804387b084b080b7804387b084b0b470) = box26277_13_gram13_run0 :=
  box26277_13_gram13_run0_eq

def box26277_13_gram13 : Tree 12 := .close 24 0xb480b470843070b880b7804387b084b08740843070b880b7804387b084b080b7804387b084b080b7804387b084b0b470
private theorem box26277_13_gram13_checked : box26277_13_gram13.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram12_left = true :=
  Tree.checkToFrom_close_eq box26277_13_gram13_run (by decide +kernel)

private def box26277_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram12_right.bind (run row26277Orientation.signs 9 0x80b7807387b1b1755471b541547073407140))).map Grid.toRows)
private def box26277_13_gram14_run0 : Option (Grid 12) := box26277_13_gram14_run0Rows.map Grid.ofRows
private theorem box26277_13_gram14_run0_eq : (box26277_13_gram12_right.bind (run row26277Orientation.signs 9 0x80b7807387b1b1755471b541547073407140)) = box26277_13_gram14_run0 := by decide +kernel

private theorem box26277_13_gram14_run : box26277_13_gram12_right.bind (run row26277Orientation.signs 9 0x80b7807387b1b1755471b541547073407140) = box26277_13_gram14_run0 :=
  box26277_13_gram14_run0_eq

private def box26277_13_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram14_run0 0 0 0 11 (128953644551118) false).map Grid.toRows)
private def box26277_13_gram14_left : Option (Grid 12) := box26277_13_gram14_leftRows.map Grid.ofRows
private theorem box26277_13_gram14_left_eq : splitChild? row26277Orientation.signs box26277_13_gram14_run0 0 0 0 11 (128953644551118) false = box26277_13_gram14_left := by decide +kernel

private def box26277_13_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram14_run0 0 0 0 11 (128953644551118) true).map Grid.toRows)
private def box26277_13_gram14_right : Option (Grid 12) := box26277_13_gram14_rightRows.map Grid.ofRows
private theorem box26277_13_gram14_right_eq : splitChild? row26277Orientation.signs box26277_13_gram14_run0 0 0 0 11 (128953644551118) true = box26277_13_gram14_right := by decide +kernel

private def box26277_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram14_left.bind (run row26277Orientation.signs 32 0x917597b393b891b898b7978585738143b34187b084b098708430b13085b790b780b7b38797b58043b541534187b084b05470b13080b750b7b387804387b084b0b470))).map Grid.toRows)
private def box26277_13_gram15_run0 : Option (Grid 12) := box26277_13_gram15_run0Rows.map Grid.ofRows
private theorem box26277_13_gram15_run0_eq : (box26277_13_gram14_left.bind (run row26277Orientation.signs 32 0x917597b393b891b898b7978585738143b34187b084b098708430b13085b790b780b7b38797b58043b541534187b084b05470b13080b750b7b387804387b084b0b470)) = box26277_13_gram15_run0 := by decide +kernel

private def box26277_13_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram15_run0.bind (run row26277Orientation.signs 1 0x9175))).map Grid.toRows)
private def box26277_13_gram15_run32 : Option (Grid 12) := box26277_13_gram15_run32Rows.map Grid.ofRows
private theorem box26277_13_gram15_run32_eq : (box26277_13_gram15_run0.bind (run row26277Orientation.signs 1 0x9175)) = box26277_13_gram15_run32 := by decide +kernel

private theorem box26277_13_gram15_run : box26277_13_gram14_left.bind (run row26277Orientation.signs 33 0x917597b393b891b898b7978585738143b34187b084b098708430b13085b790b780b7b38797b58043b541534187b084b05470b13080b750b7b387804387b084b0b470) = box26277_13_gram15_run32 :=
  run_from_eq row26277Orientation.signs 32 1 0x917597b393b891b898b7978585738143b34187b084b098708430b13085b790b780b7b38797b58043b541534187b084b05470b13080b750b7b387804387b084b0b470 box26277_13_gram15_run0_eq (box26277_13_gram15_run32_eq)

def box26277_13_gram15 : Tree 12 := .close 33 0x917597b393b891b898b7978585738143b34187b084b098708430b13085b790b780b7b38797b58043b541534187b084b05470b13080b750b7b387804387b084b0b470
private theorem box26277_13_gram15_checked : box26277_13_gram15.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram14_left = true :=
  Tree.checkToFrom_close_eq box26277_13_gram15_run (by decide +kernel)

private def box26277_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram14_right.bind (run row26277Orientation.signs 15 0x80b4b074b480b470843070b880b7804387b084b080b7804387b084b0b470))).map Grid.toRows)
private def box26277_13_gram16_run0 : Option (Grid 12) := box26277_13_gram16_run0Rows.map Grid.ofRows
private theorem box26277_13_gram16_run0_eq : (box26277_13_gram14_right.bind (run row26277Orientation.signs 15 0x80b4b074b480b470843070b880b7804387b084b080b7804387b084b0b470)) = box26277_13_gram16_run0 := by decide +kernel

private theorem box26277_13_gram16_run : box26277_13_gram14_right.bind (run row26277Orientation.signs 15 0x80b4b074b480b470843070b880b7804387b084b080b7804387b084b0b470) = box26277_13_gram16_run0 :=
  box26277_13_gram16_run0_eq

def box26277_13_gram16 : Tree 12 := .close 15 0x80b4b074b480b470843070b880b7804387b084b080b7804387b084b0b470
private theorem box26277_13_gram16_checked : box26277_13_gram16.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram14_right = true :=
  Tree.checkToFrom_close_eq box26277_13_gram16_run (by decide +kernel)

def box26277_13_gram14 : Tree 12 := .split 9 0x80b7807387b1b1755471b541547073407140 0 11 (128953644551118) box26277_13_gram15 box26277_13_gram16
private theorem box26277_13_gram14_checked : box26277_13_gram14.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram12_right = true :=
  Tree.checkToFrom_split_eq box26277_13_gram14_run box26277_13_gram14_left_eq box26277_13_gram14_right_eq box26277_13_gram15_checked box26277_13_gram16_checked

def box26277_13_gram12 : Tree 12 := .split 9 0x80b787b080b787b080b787b080b3b340b140 0 7 (54104308024929) box26277_13_gram13 box26277_13_gram14
private theorem box26277_13_gram12_checked : box26277_13_gram12.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box26277_13_gram12_run box26277_13_gram12_left_eq box26277_13_gram12_right_eq box26277_13_gram13_checked box26277_13_gram14_checked

def box26277_13_gram8 : Tree 12 := .split 3 0x714071307340 0 11 (112952376294227) box26277_13_gram9 box26277_13_gram12
private theorem box26277_13_gram8_checked : box26277_13_gram8.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram7_left = true :=
  Tree.checkToFrom_split_eq box26277_13_gram8_run box26277_13_gram8_left_eq box26277_13_gram8_right_eq box26277_13_gram9_checked box26277_13_gram12_checked

private def box26277_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram7_right.bind (run row26277Orientation.signs 6 0x703232508073504154703270))).map Grid.toRows)
private def box26277_13_gram17_run0 : Option (Grid 12) := box26277_13_gram17_run0Rows.map Grid.ofRows
private theorem box26277_13_gram17_run0_eq : (box26277_13_gram7_right.bind (run row26277Orientation.signs 6 0x703232508073504154703270)) = box26277_13_gram17_run0 := by decide +kernel

private theorem box26277_13_gram17_run : box26277_13_gram7_right.bind (run row26277Orientation.signs 6 0x703232508073504154703270) = box26277_13_gram17_run0 :=
  box26277_13_gram17_run0_eq

private def box26277_13_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram17_run0 0 0 0 11 (112952376294227) false).map Grid.toRows)
private def box26277_13_gram17_left : Option (Grid 12) := box26277_13_gram17_leftRows.map Grid.ofRows
private theorem box26277_13_gram17_left_eq : splitChild? row26277Orientation.signs box26277_13_gram17_run0 0 0 0 11 (112952376294227) false = box26277_13_gram17_left := by decide +kernel

private def box26277_13_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram17_run0 0 0 0 11 (112952376294227) true).map Grid.toRows)
private def box26277_13_gram17_right : Option (Grid 12) := box26277_13_gram17_rightRows.map Grid.ofRows
private theorem box26277_13_gram17_right_eq : splitChild? row26277Orientation.signs box26277_13_gram17_run0 0 0 0 11 (112952376294227) true = box26277_13_gram17_right := by decide +kernel

private def box26277_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram17_left.bind (run row26277Orientation.signs 23 0x804384b0804384b0804384b0804384b0804384b0804384b0804384b0804384b0804384b0804384b080b3b340b140))).map Grid.toRows)
private def box26277_13_gram18_run0 : Option (Grid 12) := box26277_13_gram18_run0Rows.map Grid.ofRows
private theorem box26277_13_gram18_run0_eq : (box26277_13_gram17_left.bind (run row26277Orientation.signs 23 0x804384b0804384b0804384b0804384b0804384b0804384b0804384b0804384b0804384b0804384b080b3b340b140)) = box26277_13_gram18_run0 := by decide +kernel

private theorem box26277_13_gram18_run : box26277_13_gram17_left.bind (run row26277Orientation.signs 23 0x804384b0804384b0804384b0804384b0804384b0804384b0804384b0804384b0804384b0804384b080b3b340b140) = box26277_13_gram18_run0 :=
  box26277_13_gram18_run0_eq

private def box26277_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram18_run0 0 0 0 7 (106284897629677) false).map Grid.toRows)
private def box26277_13_gram18_left : Option (Grid 12) := box26277_13_gram18_leftRows.map Grid.ofRows
private theorem box26277_13_gram18_left_eq : splitChild? row26277Orientation.signs box26277_13_gram18_run0 0 0 0 7 (106284897629677) false = box26277_13_gram18_left := by decide +kernel

private def box26277_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram18_run0 0 0 0 7 (106284897629677) true).map Grid.toRows)
private def box26277_13_gram18_right : Option (Grid 12) := box26277_13_gram18_rightRows.map Grid.ofRows
private theorem box26277_13_gram18_right_eq : splitChild? row26277Orientation.signs box26277_13_gram18_run0 0 0 0 7 (106284897629677) true = box26277_13_gram18_right := by decide +kernel

private def box26277_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram18_left.bind (run row26277Orientation.signs 32 0xb5415431b140b410541053b993b898b793b750b7b38797b5b17571b4705387b1b541b3415341b041504187b05470b140b410541050b7b1758143b541b470734071408430))).map Grid.toRows)
private def box26277_13_gram19_run0 : Option (Grid 12) := box26277_13_gram19_run0Rows.map Grid.ofRows
private theorem box26277_13_gram19_run0_eq : (box26277_13_gram18_left.bind (run row26277Orientation.signs 32 0xb5415431b140b410541053b993b898b793b750b7b38797b5b17571b4705387b1b541b3415341b041504187b05470b140b410541050b7b1758143b541b470734071408430)) = box26277_13_gram19_run0 := by decide +kernel

private def box26277_13_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram19_run0.bind (run row26277Orientation.signs 2 0xb5415431))).map Grid.toRows)
private def box26277_13_gram19_run32 : Option (Grid 12) := box26277_13_gram19_run32Rows.map Grid.ofRows
private theorem box26277_13_gram19_run32_eq : (box26277_13_gram19_run0.bind (run row26277Orientation.signs 2 0xb5415431)) = box26277_13_gram19_run32 := by decide +kernel

private theorem box26277_13_gram19_run : box26277_13_gram18_left.bind (run row26277Orientation.signs 34 0xb5415431b140b410541053b993b898b793b750b7b38797b5b17571b4705387b1b541b3415341b041504187b05470b140b410541050b7b1758143b541b470734071408430) = box26277_13_gram19_run32 :=
  run_from_eq row26277Orientation.signs 32 2 0xb5415431b140b410541053b993b898b793b750b7b38797b5b17571b4705387b1b541b3415341b041504187b05470b140b410541050b7b1758143b541b470734071408430 box26277_13_gram19_run0_eq (box26277_13_gram19_run32_eq)

def box26277_13_gram19 : Tree 12 := .close 34 0xb5415431b140b410541053b993b898b793b750b7b38797b5b17571b4705387b1b541b3415341b041504187b05470b140b410541050b7b1758143b541b470734071408430
private theorem box26277_13_gram19_checked : box26277_13_gram19.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram18_left = true :=
  Tree.checkToFrom_close_eq box26277_13_gram19_run (by decide +kernel)

private def box26277_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram18_right.bind (run row26277Orientation.signs 7 0x541054b750b770b4b074b541b470))).map Grid.toRows)
private def box26277_13_gram20_run0 : Option (Grid 12) := box26277_13_gram20_run0Rows.map Grid.ofRows
private theorem box26277_13_gram20_run0_eq : (box26277_13_gram18_right.bind (run row26277Orientation.signs 7 0x541054b750b770b4b074b541b470)) = box26277_13_gram20_run0 := by decide +kernel

private theorem box26277_13_gram20_run : box26277_13_gram18_right.bind (run row26277Orientation.signs 7 0x541054b750b770b4b074b541b470) = box26277_13_gram20_run0 :=
  box26277_13_gram20_run0_eq

def box26277_13_gram20 : Tree 12 := .close 7 0x541054b750b770b4b074b541b470
private theorem box26277_13_gram20_checked : box26277_13_gram20.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box26277_13_gram20_run (by decide +kernel)

def box26277_13_gram18 : Tree 12 := .split 23 0x804384b0804384b0804384b0804384b0804384b0804384b0804384b0804384b0804384b0804384b080b3b340b140 0 7 (106284897629677) box26277_13_gram19 box26277_13_gram20
private theorem box26277_13_gram18_checked : box26277_13_gram18.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box26277_13_gram18_run box26277_13_gram18_left_eq box26277_13_gram18_right_eq box26277_13_gram19_checked box26277_13_gram20_checked

private def box26277_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram17_right.bind (run row26277Orientation.signs 4 0x87b3b541b340b140))).map Grid.toRows)
private def box26277_13_gram21_run0 : Option (Grid 12) := box26277_13_gram21_run0Rows.map Grid.ofRows
private theorem box26277_13_gram21_run0_eq : (box26277_13_gram17_right.bind (run row26277Orientation.signs 4 0x87b3b541b340b140)) = box26277_13_gram21_run0 := by decide +kernel

private theorem box26277_13_gram21_run : box26277_13_gram17_right.bind (run row26277Orientation.signs 4 0x87b3b541b340b140) = box26277_13_gram21_run0 :=
  box26277_13_gram21_run0_eq

private def box26277_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram21_run0 0 0 0 7 (106364620958415) false).map Grid.toRows)
private def box26277_13_gram21_left : Option (Grid 12) := box26277_13_gram21_leftRows.map Grid.ofRows
private theorem box26277_13_gram21_left_eq : splitChild? row26277Orientation.signs box26277_13_gram21_run0 0 0 0 7 (106364620958415) false = box26277_13_gram21_left := by decide +kernel

private def box26277_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram21_run0 0 0 0 7 (106364620958415) true).map Grid.toRows)
private def box26277_13_gram21_right : Option (Grid 12) := box26277_13_gram21_rightRows.map Grid.ofRows
private theorem box26277_13_gram21_right_eq : splitChild? row26277Orientation.signs box26277_13_gram21_run0 0 0 0 7 (106364620958415) true = box26277_13_gram21_right := by decide +kernel

private def box26277_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram21_left.bind (run row26277Orientation.signs 7 0xb387607287b1b175764073407140))).map Grid.toRows)
private def box26277_13_gram22_run0 : Option (Grid 12) := box26277_13_gram22_run0Rows.map Grid.ofRows
private theorem box26277_13_gram22_run0_eq : (box26277_13_gram21_left.bind (run row26277Orientation.signs 7 0xb387607287b1b175764073407140)) = box26277_13_gram22_run0 := by decide +kernel

private theorem box26277_13_gram22_run : box26277_13_gram21_left.bind (run row26277Orientation.signs 7 0xb387607287b1b175764073407140) = box26277_13_gram22_run0 :=
  box26277_13_gram22_run0_eq

private def box26277_13_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram22_run0 0 0 0 11 (128953644551118) false).map Grid.toRows)
private def box26277_13_gram22_left : Option (Grid 12) := box26277_13_gram22_leftRows.map Grid.ofRows
private theorem box26277_13_gram22_left_eq : splitChild? row26277Orientation.signs box26277_13_gram22_run0 0 0 0 11 (128953644551118) false = box26277_13_gram22_left := by decide +kernel

private def box26277_13_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram22_run0 0 0 0 11 (128953644551118) true).map Grid.toRows)
private def box26277_13_gram22_right : Option (Grid 12) := box26277_13_gram22_rightRows.map Grid.ofRows
private theorem box26277_13_gram22_right_eq : splitChild? row26277Orientation.signs box26277_13_gram22_run0 0 0 0 11 (128953644551118) true = box26277_13_gram22_right := by decide +kernel

private def box26277_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram22_left.bind (run row26277Orientation.signs 32 0x875385b998b59873975387b1b5419350b130541093b893b790b7b38790879785907580b39873857393b898b785b793b797b5817387b1b541b341534150415470b130541050b7b387817387b1b130))).map Grid.toRows)
private def box26277_13_gram23_run0 : Option (Grid 12) := box26277_13_gram23_run0Rows.map Grid.ofRows
private theorem box26277_13_gram23_run0_eq : (box26277_13_gram22_left.bind (run row26277Orientation.signs 32 0x875385b998b59873975387b1b5419350b130541093b893b790b7b38790879785907580b39873857393b898b785b793b797b5817387b1b541b341534150415470b130541050b7b387817387b1b130)) = box26277_13_gram23_run0 := by decide +kernel

private def box26277_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram23_run0.bind (run row26277Orientation.signs 7 0x875385b998b59873975387b1b541))).map Grid.toRows)
private def box26277_13_gram23_run32 : Option (Grid 12) := box26277_13_gram23_run32Rows.map Grid.ofRows
private theorem box26277_13_gram23_run32_eq : (box26277_13_gram23_run0.bind (run row26277Orientation.signs 7 0x875385b998b59873975387b1b541)) = box26277_13_gram23_run32 := by decide +kernel

private theorem box26277_13_gram23_run : box26277_13_gram22_left.bind (run row26277Orientation.signs 39 0x875385b998b59873975387b1b5419350b130541093b893b790b7b38790879785907580b39873857393b898b785b793b797b5817387b1b541b341534150415470b130541050b7b387817387b1b130) = box26277_13_gram23_run32 :=
  run_from_eq row26277Orientation.signs 32 7 0x875385b998b59873975387b1b5419350b130541093b893b790b7b38790879785907580b39873857393b898b785b793b797b5817387b1b541b341534150415470b130541050b7b387817387b1b130 box26277_13_gram23_run0_eq (box26277_13_gram23_run32_eq)

def box26277_13_gram23 : Tree 12 := .close 39 0x875385b998b59873975387b1b5419350b130541093b893b790b7b38790879785907580b39873857393b898b785b793b797b5817387b1b541b341534150415470b130541050b7b387817387b1b130
private theorem box26277_13_gram23_checked : box26277_13_gram23.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram22_left = true :=
  Tree.checkToFrom_close_eq box26277_13_gram23_run (by decide +kernel)

private def box26277_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram22_right.bind (run row26277Orientation.signs 21 0x80b780b387b1b130b387817387b1b130b387817387b1b130b387817387b1b130b387817387b1b340b130))).map Grid.toRows)
private def box26277_13_gram24_run0 : Option (Grid 12) := box26277_13_gram24_run0Rows.map Grid.ofRows
private theorem box26277_13_gram24_run0_eq : (box26277_13_gram22_right.bind (run row26277Orientation.signs 21 0x80b780b387b1b130b387817387b1b130b387817387b1b130b387817387b1b130b387817387b1b340b130)) = box26277_13_gram24_run0 := by decide +kernel

private theorem box26277_13_gram24_run : box26277_13_gram22_right.bind (run row26277Orientation.signs 21 0x80b780b387b1b130b387817387b1b130b387817387b1b130b387817387b1b130b387817387b1b340b130) = box26277_13_gram24_run0 :=
  box26277_13_gram24_run0_eq

private def box26277_13_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram24_run0 0 0 0 7 (93445472452973) false).map Grid.toRows)
private def box26277_13_gram24_left : Option (Grid 12) := box26277_13_gram24_leftRows.map Grid.ofRows
private theorem box26277_13_gram24_left_eq : splitChild? row26277Orientation.signs box26277_13_gram24_run0 0 0 0 7 (93445472452973) false = box26277_13_gram24_left := by decide +kernel

private def box26277_13_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_13_gram24_run0 0 0 0 7 (93445472452973) true).map Grid.toRows)
private def box26277_13_gram24_right : Option (Grid 12) := box26277_13_gram24_rightRows.map Grid.ofRows
private theorem box26277_13_gram24_right_eq : splitChild? row26277Orientation.signs box26277_13_gram24_run0 0 0 0 7 (93445472452973) true = box26277_13_gram24_right := by decide +kernel

private def box26277_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram24_left.bind (run row26277Orientation.signs 23 0xb985b573857398b187b198715341b340b13085b7b38797b5b17591656574b5738173547187b0b470764073407140))).map Grid.toRows)
private def box26277_13_gram25_run0 : Option (Grid 12) := box26277_13_gram25_run0Rows.map Grid.ofRows
private theorem box26277_13_gram25_run0_eq : (box26277_13_gram24_left.bind (run row26277Orientation.signs 23 0xb985b573857398b187b198715341b340b13085b7b38797b5b17591656574b5738173547187b0b470764073407140)) = box26277_13_gram25_run0 := by decide +kernel

private theorem box26277_13_gram25_run : box26277_13_gram24_left.bind (run row26277Orientation.signs 23 0xb985b573857398b187b198715341b340b13085b7b38797b5b17591656574b5738173547187b0b470764073407140) = box26277_13_gram25_run0 :=
  box26277_13_gram25_run0_eq

def box26277_13_gram25 : Tree 12 := .close 23 0xb985b573857398b187b198715341b340b13085b7b38797b5b17591656574b5738173547187b0b470764073407140
private theorem box26277_13_gram25_checked : box26277_13_gram25.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram24_left = true :=
  Tree.checkToFrom_close_eq box26277_13_gram25_run (by decide +kernel)

private def box26277_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram24_right.bind (run row26277Orientation.signs 32 0x975397b19350b13093b891b898b790b7b387908797b59785916565749873b57385738173975387b193719051534150417640b13093b898b785b793b750b7b387918797b5b17591656574b5738173607287b15471764073407140))).map Grid.toRows)
private def box26277_13_gram26_run0 : Option (Grid 12) := box26277_13_gram26_run0Rows.map Grid.ofRows
private theorem box26277_13_gram26_run0_eq : (box26277_13_gram24_right.bind (run row26277Orientation.signs 32 0x975397b19350b13093b891b898b790b7b387908797b59785916565749873b57385738173975387b193719051534150417640b13093b898b785b793b750b7b387918797b5b17591656574b5738173607287b15471764073407140)) = box26277_13_gram26_run0 := by decide +kernel

private def box26277_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram26_run0.bind (run row26277Orientation.signs 13 0x975397b19350b13093b891b898b790b7b387908797b597859165))).map Grid.toRows)
private def box26277_13_gram26_run32 : Option (Grid 12) := box26277_13_gram26_run32Rows.map Grid.ofRows
private theorem box26277_13_gram26_run32_eq : (box26277_13_gram26_run0.bind (run row26277Orientation.signs 13 0x975397b19350b13093b891b898b790b7b387908797b597859165)) = box26277_13_gram26_run32 := by decide +kernel

private theorem box26277_13_gram26_run : box26277_13_gram24_right.bind (run row26277Orientation.signs 45 0x975397b19350b13093b891b898b790b7b387908797b59785916565749873b57385738173975387b193719051534150417640b13093b898b785b793b750b7b387918797b5b17591656574b5738173607287b15471764073407140) = box26277_13_gram26_run32 :=
  run_from_eq row26277Orientation.signs 32 13 0x975397b19350b13093b891b898b790b7b387908797b59785916565749873b57385738173975387b193719051534150417640b13093b898b785b793b750b7b387918797b5b17591656574b5738173607287b15471764073407140 box26277_13_gram26_run0_eq (box26277_13_gram26_run32_eq)

def box26277_13_gram26 : Tree 12 := .close 45 0x975397b19350b13093b891b898b790b7b387908797b59785916565749873b57385738173975387b193719051534150417640b13093b898b785b793b750b7b387918797b5b17591656574b5738173607287b15471764073407140
private theorem box26277_13_gram26_checked : box26277_13_gram26.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram24_right = true :=
  Tree.checkToFrom_close_eq box26277_13_gram26_run (by decide +kernel)

def box26277_13_gram24 : Tree 12 := .split 21 0x80b780b387b1b130b387817387b1b130b387817387b1b130b387817387b1b130b387817387b1b340b130 0 7 (93445472452973) box26277_13_gram25 box26277_13_gram26
private theorem box26277_13_gram24_checked : box26277_13_gram24.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram22_right = true :=
  Tree.checkToFrom_split_eq box26277_13_gram24_run box26277_13_gram24_left_eq box26277_13_gram24_right_eq box26277_13_gram25_checked box26277_13_gram26_checked

def box26277_13_gram22 : Tree 12 := .split 7 0xb387607287b1b175764073407140 0 11 (128953644551118) box26277_13_gram23 box26277_13_gram24
private theorem box26277_13_gram22_checked : box26277_13_gram22.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram21_left = true :=
  Tree.checkToFrom_split_eq box26277_13_gram22_run box26277_13_gram22_left_eq box26277_13_gram22_right_eq box26277_13_gram23_checked box26277_13_gram24_checked

private def box26277_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram21_right.bind (run row26277Orientation.signs 32 0x98a6987597b38573975387538653965085b993b896a893b7b3879087b375907590b497b3987397538043703287b186b1b6819371945184b0b4703250b1407140b53093b891b893b7b38797b5b375b175857352738173807371538043703287b186b19871b671b54184b0b4703250b140714097b5b17591657364527381738043703287b1b54184b0b4703250b64065406340b14071406140b175657480b3527380737153b6726072703263715341504132b0b4705470b370b270764071407320))).map Grid.toRows)
private def box26277_13_gram27_run0 : Option (Grid 12) := box26277_13_gram27_run0Rows.map Grid.ofRows
private theorem box26277_13_gram27_run0_eq : (box26277_13_gram21_right.bind (run row26277Orientation.signs 32 0x98a6987597b38573975387538653965085b993b896a893b7b3879087b375907590b497b3987397538043703287b186b1b6819371945184b0b4703250b1407140b53093b891b893b7b38797b5b375b175857352738173807371538043703287b186b19871b671b54184b0b4703250b140714097b5b17591657364527381738043703287b1b54184b0b4703250b64065406340b14071406140b175657480b3527380737153b6726072703263715341504132b0b4705470b370b270764071407320)) = box26277_13_gram27_run0 := by decide +kernel

private def box26277_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram27_run0.bind (run row26277Orientation.signs 32 0x98a6987597b38573975387538653965085b993b896a893b7b3879087b375907590b497b3987397538043703287b186b1b6819371945184b0b4703250b1407140b53093b891b893b7b38797b5b375b175857352738173807371538043703287b186b19871b671b54184b0b4703250b140714097b5b17591657364527381738043))).map Grid.toRows)
private def box26277_13_gram27_run32 : Option (Grid 12) := box26277_13_gram27_run32Rows.map Grid.ofRows
private theorem box26277_13_gram27_run32_eq : (box26277_13_gram27_run0.bind (run row26277Orientation.signs 32 0x98a6987597b38573975387538653965085b993b896a893b7b3879087b375907590b497b3987397538043703287b186b1b6819371945184b0b4703250b1407140b53093b891b893b7b38797b5b375b175857352738173807371538043703287b186b19871b671b54184b0b4703250b140714097b5b17591657364527381738043)) = box26277_13_gram27_run32 := by decide +kernel

private def box26277_13_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_13_gram27_run32.bind (run row26277Orientation.signs 32 0x98a6987597b38573975387538653965085b993b896a893b7b3879087b375907590b497b3987397538043703287b186b1b6819371945184b0b4703250b1407140))).map Grid.toRows)
private def box26277_13_gram27_run64 : Option (Grid 12) := box26277_13_gram27_run64Rows.map Grid.ofRows
private theorem box26277_13_gram27_run64_eq : (box26277_13_gram27_run32.bind (run row26277Orientation.signs 32 0x98a6987597b38573975387538653965085b993b896a893b7b3879087b375907590b497b3987397538043703287b186b1b6819371945184b0b4703250b1407140)) = box26277_13_gram27_run64 := by decide +kernel

private theorem box26277_13_gram27_run : box26277_13_gram21_right.bind (run row26277Orientation.signs 96 0x98a6987597b38573975387538653965085b993b896a893b7b3879087b375907590b497b3987397538043703287b186b1b6819371945184b0b4703250b1407140b53093b891b893b7b38797b5b375b175857352738173807371538043703287b186b19871b671b54184b0b4703250b140714097b5b17591657364527381738043703287b1b54184b0b4703250b64065406340b14071406140b175657480b3527380737153b6726072703263715341504132b0b4705470b370b270764071407320) = box26277_13_gram27_run64 :=
  run_from_eq row26277Orientation.signs 32 64 0x98a6987597b38573975387538653965085b993b896a893b7b3879087b375907590b497b3987397538043703287b186b1b6819371945184b0b4703250b1407140b53093b891b893b7b38797b5b375b175857352738173807371538043703287b186b19871b671b54184b0b4703250b140714097b5b17591657364527381738043703287b1b54184b0b4703250b64065406340b14071406140b175657480b3527380737153b6726072703263715341504132b0b4705470b370b270764071407320 box26277_13_gram27_run0_eq (run_from_eq row26277Orientation.signs 32 32 0x98a6987597b38573975387538653965085b993b896a893b7b3879087b375907590b497b3987397538043703287b186b1b6819371945184b0b4703250b1407140b53093b891b893b7b38797b5b375b175857352738173807371538043703287b186b19871b671b54184b0b4703250b140714097b5b17591657364527381738043 box26277_13_gram27_run32_eq (box26277_13_gram27_run64_eq))

def box26277_13_gram27 : Tree 12 := .close 96 0x98a6987597b38573975387538653965085b993b896a893b7b3879087b375907590b497b3987397538043703287b186b1b6819371945184b0b4703250b1407140b53093b891b893b7b38797b5b375b175857352738173807371538043703287b186b19871b671b54184b0b4703250b140714097b5b17591657364527381738043703287b1b54184b0b4703250b64065406340b14071406140b175657480b3527380737153b6726072703263715341504132b0b4705470b370b270764071407320
private theorem box26277_13_gram27_checked : box26277_13_gram27.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box26277_13_gram27_run (by decide +kernel)

def box26277_13_gram21 : Tree 12 := .split 4 0x87b3b541b340b140 0 7 (106364620958415) box26277_13_gram22 box26277_13_gram27
private theorem box26277_13_gram21_checked : box26277_13_gram21.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram17_right = true :=
  Tree.checkToFrom_split_eq box26277_13_gram21_run box26277_13_gram21_left_eq box26277_13_gram21_right_eq box26277_13_gram22_checked box26277_13_gram27_checked

def box26277_13_gram17 : Tree 12 := .split 6 0x703232508073504154703270 0 11 (112952376294227) box26277_13_gram18 box26277_13_gram21
private theorem box26277_13_gram17_checked : box26277_13_gram17.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram7_right = true :=
  Tree.checkToFrom_split_eq box26277_13_gram17_run box26277_13_gram17_left_eq box26277_13_gram17_right_eq box26277_13_gram18_checked box26277_13_gram21_checked

def box26277_13_gram7 : Tree 12 := .split 2 0xb130b340 0 7 (80526323947531) box26277_13_gram8 box26277_13_gram17
theorem box26277_13_gram7_checked : box26277_13_gram7.checkToFrom row26277Orientation.signs (fun _ => false) box26277_13_gram6_left = true :=
  Tree.checkToFrom_split_eq box26277_13_gram7_run box26277_13_gram7_left_eq box26277_13_gram7_right_eq box26277_13_gram8_checked box26277_13_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
