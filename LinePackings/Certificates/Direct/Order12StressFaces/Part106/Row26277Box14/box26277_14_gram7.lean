module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box14.Bounds

/-! # Gram checks for row 26277 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26277_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram6_left.bind (run row26277Orientation.signs 3 0xb140b130b340))).map Grid.toRows)
private def box26277_14_gram7_run0 : Option (Grid 12) := box26277_14_gram7_run0Rows.map Grid.ofRows
private theorem box26277_14_gram7_run0_eq : (box26277_14_gram6_left.bind (run row26277Orientation.signs 3 0xb140b130b340)) = box26277_14_gram7_run0 := by decide +kernel

private theorem box26277_14_gram7_run : box26277_14_gram6_left.bind (run row26277Orientation.signs 3 0xb140b130b340) = box26277_14_gram7_run0 :=
  box26277_14_gram7_run0_eq

private def box26277_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram7_run0 0 0 0 7 (80387978032311) false).map Grid.toRows)
private def box26277_14_gram7_left : Option (Grid 12) := box26277_14_gram7_leftRows.map Grid.ofRows
private theorem box26277_14_gram7_left_eq : splitChild? row26277Orientation.signs box26277_14_gram7_run0 0 0 0 7 (80387978032311) false = box26277_14_gram7_left := by decide +kernel

private def box26277_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram7_run0 0 0 0 7 (80387978032311) true).map Grid.toRows)
private def box26277_14_gram7_right : Option (Grid 12) := box26277_14_gram7_rightRows.map Grid.ofRows
private theorem box26277_14_gram7_right_eq : splitChild? row26277Orientation.signs box26277_14_gram7_run0 0 0 0 7 (80387978032311) true = box26277_14_gram7_right := by decide +kernel

private def box26277_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram7_left.bind (run row26277Orientation.signs 3 0x714071307340))).map Grid.toRows)
private def box26277_14_gram8_run0 : Option (Grid 12) := box26277_14_gram8_run0Rows.map Grid.ofRows
private theorem box26277_14_gram8_run0_eq : (box26277_14_gram7_left.bind (run row26277Orientation.signs 3 0x714071307340)) = box26277_14_gram8_run0 := by decide +kernel

private theorem box26277_14_gram8_run : box26277_14_gram7_left.bind (run row26277Orientation.signs 3 0x714071307340) = box26277_14_gram8_run0 :=
  box26277_14_gram8_run0_eq

private def box26277_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram8_run0 0 0 0 11 (114351165158992) false).map Grid.toRows)
private def box26277_14_gram8_left : Option (Grid 12) := box26277_14_gram8_leftRows.map Grid.ofRows
private theorem box26277_14_gram8_left_eq : splitChild? row26277Orientation.signs box26277_14_gram8_run0 0 0 0 11 (114351165158992) false = box26277_14_gram8_left := by decide +kernel

private def box26277_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram8_run0 0 0 0 11 (114351165158992) true).map Grid.toRows)
private def box26277_14_gram8_right : Option (Grid 12) := box26277_14_gram8_rightRows.map Grid.ofRows
private theorem box26277_14_gram8_right_eq : splitChild? row26277Orientation.signs box26277_14_gram8_run0 0 0 0 11 (114351165158992) true = box26277_14_gram8_right := by decide +kernel

private def box26277_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram8_left.bind (run row26277Orientation.signs 12 0xb17580b3b541b341b175b541547050b7b175b541b340b140))).map Grid.toRows)
private def box26277_14_gram9_run0 : Option (Grid 12) := box26277_14_gram9_run0Rows.map Grid.ofRows
private theorem box26277_14_gram9_run0_eq : (box26277_14_gram8_left.bind (run row26277Orientation.signs 12 0xb17580b3b541b341b175b541547050b7b175b541b340b140)) = box26277_14_gram9_run0 := by decide +kernel

private theorem box26277_14_gram9_run : box26277_14_gram8_left.bind (run row26277Orientation.signs 12 0xb17580b3b541b341b175b541547050b7b175b541b340b140) = box26277_14_gram9_run0 :=
  box26277_14_gram9_run0_eq

private def box26277_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram9_run0 0 0 0 7 (54583170145510) false).map Grid.toRows)
private def box26277_14_gram9_left : Option (Grid 12) := box26277_14_gram9_leftRows.map Grid.ofRows
private theorem box26277_14_gram9_left_eq : splitChild? row26277Orientation.signs box26277_14_gram9_run0 0 0 0 7 (54583170145510) false = box26277_14_gram9_left := by decide +kernel

private def box26277_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram9_run0 0 0 0 7 (54583170145510) true).map Grid.toRows)
private def box26277_14_gram9_right : Option (Grid 12) := box26277_14_gram9_rightRows.map Grid.ofRows
private theorem box26277_14_gram9_right_eq : splitChild? row26277Orientation.signs box26277_14_gram9_run0 0 0 0 7 (54583170145510) true = box26277_14_gram9_right := by decide +kernel

private def box26277_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram9_left.bind (run row26277Orientation.signs 32 0x975397b1b140931093b873b891b898b790b7b38790877185b1759175817597b3b5738573975381438043b341b04187b084b09870b470b140843093b873b890b885b793b790b780b7b38797b5b1758043b541b341b04187b084b09870b470b14073b890b780b797b5b1758043b541b341b04187b084b0b470b14080b7b17580b39051b541b3415341b04187b05470b14080b750b7b175804384b1b571547187b0b4707140))).map Grid.toRows)
private def box26277_14_gram10_run0 : Option (Grid 12) := box26277_14_gram10_run0Rows.map Grid.ofRows
private theorem box26277_14_gram10_run0_eq : (box26277_14_gram9_left.bind (run row26277Orientation.signs 32 0x975397b1b140931093b873b891b898b790b7b38790877185b1759175817597b3b5738573975381438043b341b04187b084b09870b470b140843093b873b890b885b793b790b780b7b38797b5b1758043b541b341b04187b084b09870b470b14073b890b780b797b5b1758043b541b341b04187b084b0b470b14080b7b17580b39051b541b3415341b04187b05470b14080b750b7b175804384b1b571547187b0b4707140)) = box26277_14_gram10_run0 := by decide +kernel

private def box26277_14_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram10_run0.bind (run row26277Orientation.signs 32 0x975397b1b140931093b873b891b898b790b7b38790877185b1759175817597b3b5738573975381438043b341b04187b084b09870b470b140843093b873b890b885b793b790b780b7b38797b5b1758043b541b341b04187b084b09870b470b14073b890b7))).map Grid.toRows)
private def box26277_14_gram10_run32 : Option (Grid 12) := box26277_14_gram10_run32Rows.map Grid.ofRows
private theorem box26277_14_gram10_run32_eq : (box26277_14_gram10_run0.bind (run row26277Orientation.signs 32 0x975397b1b140931093b873b891b898b790b7b38790877185b1759175817597b3b5738573975381438043b341b04187b084b09870b470b140843093b873b890b885b793b790b780b7b38797b5b1758043b541b341b04187b084b09870b470b14073b890b7)) = box26277_14_gram10_run32 := by decide +kernel

private def box26277_14_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram10_run32.bind (run row26277Orientation.signs 18 0x975397b1b140931093b873b891b898b790b7b38790877185b1759175817597b3b5738573))).map Grid.toRows)
private def box26277_14_gram10_run64 : Option (Grid 12) := box26277_14_gram10_run64Rows.map Grid.ofRows
private theorem box26277_14_gram10_run64_eq : (box26277_14_gram10_run32.bind (run row26277Orientation.signs 18 0x975397b1b140931093b873b891b898b790b7b38790877185b1759175817597b3b5738573)) = box26277_14_gram10_run64 := by decide +kernel

private theorem box26277_14_gram10_run : box26277_14_gram9_left.bind (run row26277Orientation.signs 82 0x975397b1b140931093b873b891b898b790b7b38790877185b1759175817597b3b5738573975381438043b341b04187b084b09870b470b140843093b873b890b885b793b790b780b7b38797b5b1758043b541b341b04187b084b09870b470b14073b890b780b797b5b1758043b541b341b04187b084b0b470b14080b7b17580b39051b541b3415341b04187b05470b14080b750b7b175804384b1b571547187b0b4707140) = box26277_14_gram10_run64 :=
  run_from_eq row26277Orientation.signs 32 50 0x975397b1b140931093b873b891b898b790b7b38790877185b1759175817597b3b5738573975381438043b341b04187b084b09870b470b140843093b873b890b885b793b790b780b7b38797b5b1758043b541b341b04187b084b09870b470b14073b890b780b797b5b1758043b541b341b04187b084b0b470b14080b7b17580b39051b541b3415341b04187b05470b14080b750b7b175804384b1b571547187b0b4707140 box26277_14_gram10_run0_eq (run_from_eq row26277Orientation.signs 32 18 0x975397b1b140931093b873b891b898b790b7b38790877185b1759175817597b3b5738573975381438043b341b04187b084b09870b470b140843093b873b890b885b793b790b780b7b38797b5b1758043b541b341b04187b084b09870b470b14073b890b7 box26277_14_gram10_run32_eq (box26277_14_gram10_run64_eq))

def box26277_14_gram10 : Tree 12 := .close 82 0x975397b1b140931093b873b891b898b790b7b38790877185b1759175817597b3b5738573975381438043b341b04187b084b09870b470b140843093b873b890b885b793b790b780b7b38797b5b1758043b541b341b04187b084b09870b470b14073b890b780b797b5b1758043b541b341b04187b084b0b470b14080b7b17580b39051b541b3415341b04187b05470b14080b750b7b175804384b1b571547187b0b4707140
private theorem box26277_14_gram10_checked : box26277_14_gram10.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box26277_14_gram10_run (by decide +kernel)

private def box26277_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram9_right.bind (run row26277Orientation.signs 32 0xb985987597b3987385739753b541b341534187b0b130b410541093b873b898b785b793b7b38797b5804387b184b1b541b341b041504187b05470b140b41050b7b1758073547173407140))).map Grid.toRows)
private def box26277_14_gram11_run0 : Option (Grid 12) := box26277_14_gram11_run0Rows.map Grid.ofRows
private theorem box26277_14_gram11_run0_eq : (box26277_14_gram9_right.bind (run row26277Orientation.signs 32 0xb985987597b3987385739753b541b341534187b0b130b410541093b873b898b785b793b7b38797b5804387b184b1b541b341b041504187b05470b140b41050b7b1758073547173407140)) = box26277_14_gram11_run0 := by decide +kernel

private def box26277_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram11_run0.bind (run row26277Orientation.signs 5 0xb985987597b398738573))).map Grid.toRows)
private def box26277_14_gram11_run32 : Option (Grid 12) := box26277_14_gram11_run32Rows.map Grid.ofRows
private theorem box26277_14_gram11_run32_eq : (box26277_14_gram11_run0.bind (run row26277Orientation.signs 5 0xb985987597b398738573)) = box26277_14_gram11_run32 := by decide +kernel

private theorem box26277_14_gram11_run : box26277_14_gram9_right.bind (run row26277Orientation.signs 37 0xb985987597b3987385739753b541b341534187b0b130b410541093b873b898b785b793b7b38797b5804387b184b1b541b341b041504187b05470b140b41050b7b1758073547173407140) = box26277_14_gram11_run32 :=
  run_from_eq row26277Orientation.signs 32 5 0xb985987597b3987385739753b541b341534187b0b130b410541093b873b898b785b793b7b38797b5804387b184b1b541b341b041504187b05470b140b41050b7b1758073547173407140 box26277_14_gram11_run0_eq (box26277_14_gram11_run32_eq)

def box26277_14_gram11 : Tree 12 := .close 37 0xb985987597b3987385739753b541b341534187b0b130b410541093b873b898b785b793b7b38797b5804387b184b1b541b341b041504187b05470b140b41050b7b1758073547173407140
private theorem box26277_14_gram11_checked : box26277_14_gram11.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box26277_14_gram11_run (by decide +kernel)

def box26277_14_gram9 : Tree 12 := .split 12 0xb17580b3b541b341b175b541547050b7b175b541b340b140 0 7 (54583170145510) box26277_14_gram10 box26277_14_gram11
private theorem box26277_14_gram9_checked : box26277_14_gram9.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box26277_14_gram9_run box26277_14_gram9_left_eq box26277_14_gram9_right_eq box26277_14_gram10_checked box26277_14_gram11_checked

private def box26277_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram8_right.bind (run row26277Orientation.signs 2 0x80b3b340))).map Grid.toRows)
private def box26277_14_gram12_run0 : Option (Grid 12) := box26277_14_gram12_run0Rows.map Grid.ofRows
private theorem box26277_14_gram12_run0_eq : (box26277_14_gram8_right.bind (run row26277Orientation.signs 2 0x80b3b340)) = box26277_14_gram12_run0 := by decide +kernel

private theorem box26277_14_gram12_run : box26277_14_gram8_right.bind (run row26277Orientation.signs 2 0x80b3b340) = box26277_14_gram12_run0 :=
  box26277_14_gram12_run0_eq

private def box26277_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram12_run0 0 0 0 7 (54583170145510) false).map Grid.toRows)
private def box26277_14_gram12_left : Option (Grid 12) := box26277_14_gram12_leftRows.map Grid.ofRows
private theorem box26277_14_gram12_left_eq : splitChild? row26277Orientation.signs box26277_14_gram12_run0 0 0 0 7 (54583170145510) false = box26277_14_gram12_left := by decide +kernel

private def box26277_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram12_run0 0 0 0 7 (54583170145510) true).map Grid.toRows)
private def box26277_14_gram12_right : Option (Grid 12) := box26277_14_gram12_rightRows.map Grid.ofRows
private theorem box26277_14_gram12_right_eq : splitChild? row26277Orientation.signs box26277_14_gram12_run0 0 0 0 7 (54583170145510) true = box26277_14_gram12_right := by decide +kernel

private def box26277_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram12_left.bind (run row26277Orientation.signs 19 0x70b880b78740843080b7804387b084b080b7804387b084b080b780b387b0b34080b787b0b470))).map Grid.toRows)
private def box26277_14_gram13_run0 : Option (Grid 12) := box26277_14_gram13_run0Rows.map Grid.ofRows
private theorem box26277_14_gram13_run0_eq : (box26277_14_gram12_left.bind (run row26277Orientation.signs 19 0x70b880b78740843080b7804387b084b080b7804387b084b080b780b387b0b34080b787b0b470)) = box26277_14_gram13_run0 := by decide +kernel

private theorem box26277_14_gram13_run : box26277_14_gram12_left.bind (run row26277Orientation.signs 19 0x70b880b78740843080b7804387b084b080b7804387b084b080b780b387b0b34080b787b0b470) = box26277_14_gram13_run0 :=
  box26277_14_gram13_run0_eq

def box26277_14_gram13 : Tree 12 := .close 19 0x70b880b78740843080b7804387b084b080b7804387b084b080b780b387b0b34080b787b0b470
private theorem box26277_14_gram13_checked : box26277_14_gram13.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box26277_14_gram13_run (by decide +kernel)

private def box26277_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram12_right.bind (run row26277Orientation.signs 12 0x80b7807387b1b140b1755471b54187b0b470547073407140))).map Grid.toRows)
private def box26277_14_gram14_run0 : Option (Grid 12) := box26277_14_gram14_run0Rows.map Grid.ofRows
private theorem box26277_14_gram14_run0_eq : (box26277_14_gram12_right.bind (run row26277Orientation.signs 12 0x80b7807387b1b140b1755471b54187b0b470547073407140)) = box26277_14_gram14_run0 := by decide +kernel

private theorem box26277_14_gram14_run : box26277_14_gram12_right.bind (run row26277Orientation.signs 12 0x80b7807387b1b140b1755471b54187b0b470547073407140) = box26277_14_gram14_run0 :=
  box26277_14_gram14_run0_eq

private def box26277_14_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram14_run0 0 0 0 11 (130180874589577) false).map Grid.toRows)
private def box26277_14_gram14_left : Option (Grid 12) := box26277_14_gram14_leftRows.map Grid.ofRows
private theorem box26277_14_gram14_left_eq : splitChild? row26277Orientation.signs box26277_14_gram14_run0 0 0 0 11 (130180874589577) false = box26277_14_gram14_left := by decide +kernel

private def box26277_14_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram14_run0 0 0 0 11 (130180874589577) true).map Grid.toRows)
private def box26277_14_gram14_right : Option (Grid 12) := box26277_14_gram14_rightRows.map Grid.ofRows
private theorem box26277_14_gram14_right_eq : splitChild? row26277Orientation.signs box26277_14_gram14_run0 0 0 0 11 (130180874589577) true = box26277_14_gram14_right := by decide +kernel

private def box26277_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram14_left.bind (run row26277Orientation.signs 32 0x81b991b89875917597b398738573975381438430b13093b873b885b793b780b7b38797b5b541b34187b084b09870b13090b780b7b38797b580439051b54187b084b05470b13080b750b7b387804387b184b0b470b140))).map Grid.toRows)
private def box26277_14_gram15_run0 : Option (Grid 12) := box26277_14_gram15_run0Rows.map Grid.ofRows
private theorem box26277_14_gram15_run0_eq : (box26277_14_gram14_left.bind (run row26277Orientation.signs 32 0x81b991b89875917597b398738573975381438430b13093b873b885b793b780b7b38797b5b541b34187b084b09870b13090b780b7b38797b580439051b54187b084b05470b13080b750b7b387804387b184b0b470b140)) = box26277_14_gram15_run0 := by decide +kernel

private def box26277_14_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram15_run0.bind (run row26277Orientation.signs 11 0x81b991b89875917597b398738573975381438430b130))).map Grid.toRows)
private def box26277_14_gram15_run32 : Option (Grid 12) := box26277_14_gram15_run32Rows.map Grid.ofRows
private theorem box26277_14_gram15_run32_eq : (box26277_14_gram15_run0.bind (run row26277Orientation.signs 11 0x81b991b89875917597b398738573975381438430b130)) = box26277_14_gram15_run32 := by decide +kernel

private theorem box26277_14_gram15_run : box26277_14_gram14_left.bind (run row26277Orientation.signs 43 0x81b991b89875917597b398738573975381438430b13093b873b885b793b780b7b38797b5b541b34187b084b09870b13090b780b7b38797b580439051b54187b084b05470b13080b750b7b387804387b184b0b470b140) = box26277_14_gram15_run32 :=
  run_from_eq row26277Orientation.signs 32 11 0x81b991b89875917597b398738573975381438430b13093b873b885b793b780b7b38797b5b541b34187b084b09870b13090b780b7b38797b580439051b54187b084b05470b13080b750b7b387804387b184b0b470b140 box26277_14_gram15_run0_eq (box26277_14_gram15_run32_eq)

def box26277_14_gram15 : Tree 12 := .close 43 0x81b991b89875917597b398738573975381438430b13093b873b885b793b780b7b38797b5b541b34187b084b09870b13090b780b7b38797b580439051b54187b084b05470b13080b750b7b387804387b184b0b470b140
private theorem box26277_14_gram15_checked : box26277_14_gram15.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram14_left = true :=
  Tree.checkToFrom_close_eq box26277_14_gram15_run (by decide +kernel)

private def box26277_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram14_right.bind (run row26277Orientation.signs 15 0xb38787b08740843070b880b7804387b084b080b7804387b084b0b470b340))).map Grid.toRows)
private def box26277_14_gram16_run0 : Option (Grid 12) := box26277_14_gram16_run0Rows.map Grid.ofRows
private theorem box26277_14_gram16_run0_eq : (box26277_14_gram14_right.bind (run row26277Orientation.signs 15 0xb38787b08740843070b880b7804387b084b080b7804387b084b0b470b340)) = box26277_14_gram16_run0 := by decide +kernel

private theorem box26277_14_gram16_run : box26277_14_gram14_right.bind (run row26277Orientation.signs 15 0xb38787b08740843070b880b7804387b084b080b7804387b084b0b470b340) = box26277_14_gram16_run0 :=
  box26277_14_gram16_run0_eq

def box26277_14_gram16 : Tree 12 := .close 15 0xb38787b08740843070b880b7804387b084b080b7804387b084b0b470b340
private theorem box26277_14_gram16_checked : box26277_14_gram16.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram14_right = true :=
  Tree.checkToFrom_close_eq box26277_14_gram16_run (by decide +kernel)

def box26277_14_gram14 : Tree 12 := .split 12 0x80b7807387b1b140b1755471b54187b0b470547073407140 0 11 (130180874589577) box26277_14_gram15 box26277_14_gram16
private theorem box26277_14_gram14_checked : box26277_14_gram14.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram12_right = true :=
  Tree.checkToFrom_split_eq box26277_14_gram14_run box26277_14_gram14_left_eq box26277_14_gram14_right_eq box26277_14_gram15_checked box26277_14_gram16_checked

def box26277_14_gram12 : Tree 12 := .split 2 0x80b3b340 0 7 (54583170145510) box26277_14_gram13 box26277_14_gram14
private theorem box26277_14_gram12_checked : box26277_14_gram12.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box26277_14_gram12_run box26277_14_gram12_left_eq box26277_14_gram12_right_eq box26277_14_gram13_checked box26277_14_gram14_checked

def box26277_14_gram8 : Tree 12 := .split 3 0x714071307340 0 11 (114351165158992) box26277_14_gram9 box26277_14_gram12
private theorem box26277_14_gram8_checked : box26277_14_gram8.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box26277_14_gram8_run box26277_14_gram8_left_eq box26277_14_gram8_right_eq box26277_14_gram9_checked box26277_14_gram12_checked

private def box26277_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram7_right.bind (run row26277Orientation.signs 8 0xa5b9b541b1757053b541504154707140))).map Grid.toRows)
private def box26277_14_gram17_run0 : Option (Grid 12) := box26277_14_gram17_run0Rows.map Grid.ofRows
private theorem box26277_14_gram17_run0_eq : (box26277_14_gram7_right.bind (run row26277Orientation.signs 8 0xa5b9b541b1757053b541504154707140)) = box26277_14_gram17_run0 := by decide +kernel

private theorem box26277_14_gram17_run : box26277_14_gram7_right.bind (run row26277Orientation.signs 8 0xa5b9b541b1757053b541504154707140) = box26277_14_gram17_run0 :=
  box26277_14_gram17_run0_eq

private def box26277_14_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram17_run0 0 0 0 11 (114351165158992) false).map Grid.toRows)
private def box26277_14_gram17_left : Option (Grid 12) := box26277_14_gram17_leftRows.map Grid.ofRows
private theorem box26277_14_gram17_left_eq : splitChild? row26277Orientation.signs box26277_14_gram17_run0 0 0 0 11 (114351165158992) false = box26277_14_gram17_left := by decide +kernel

private def box26277_14_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram17_run0 0 0 0 11 (114351165158992) true).map Grid.toRows)
private def box26277_14_gram17_right : Option (Grid 12) := box26277_14_gram17_rightRows.map Grid.ofRows
private theorem box26277_14_gram17_right_eq : splitChild? row26277Orientation.signs box26277_14_gram17_run0 0 0 0 11 (114351165158992) true = box26277_14_gram17_right := by decide +kernel

private theorem box26277_14_gram18_run : box26277_14_gram17_left.bind (run row26277Orientation.signs 0 0x0) = box26277_14_gram17_left :=
  run_from_zero row26277Orientation.signs 0 box26277_14_gram17_left

private def box26277_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram17_left 0 0 0 7 (105995085834082) false).map Grid.toRows)
private def box26277_14_gram18_left : Option (Grid 12) := box26277_14_gram18_leftRows.map Grid.ofRows
private theorem box26277_14_gram18_left_eq : splitChild? row26277Orientation.signs box26277_14_gram17_left 0 0 0 7 (105995085834082) false = box26277_14_gram18_left := by decide +kernel

private def box26277_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram17_left 0 0 0 7 (105995085834082) true).map Grid.toRows)
private def box26277_14_gram18_right : Option (Grid 12) := box26277_14_gram18_rightRows.map Grid.ofRows
private theorem box26277_14_gram18_right_eq : splitChild? row26277Orientation.signs box26277_14_gram17_left 0 0 0 7 (105995085834082) true = box26277_14_gram18_right := by decide +kernel

private def box26277_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram18_left.bind (run row26277Orientation.signs 29 0x97b39753b3415341b140b410541093b873b898b793b750b7b38797b587b1b541b341b041504187b05470b140b410541050b7b175b47073407140))).map Grid.toRows)
private def box26277_14_gram19_run0 : Option (Grid 12) := box26277_14_gram19_run0Rows.map Grid.ofRows
private theorem box26277_14_gram19_run0_eq : (box26277_14_gram18_left.bind (run row26277Orientation.signs 29 0x97b39753b3415341b140b410541093b873b898b793b750b7b38797b587b1b541b341b041504187b05470b140b410541050b7b175b47073407140)) = box26277_14_gram19_run0 := by decide +kernel

private theorem box26277_14_gram19_run : box26277_14_gram18_left.bind (run row26277Orientation.signs 29 0x97b39753b3415341b140b410541093b873b898b793b750b7b38797b587b1b541b341b041504187b05470b140b410541050b7b175b47073407140) = box26277_14_gram19_run0 :=
  box26277_14_gram19_run0_eq

def box26277_14_gram19 : Tree 12 := .close 29 0x97b39753b3415341b140b410541093b873b898b793b750b7b38797b587b1b541b341b041504187b05470b140b410541050b7b175b47073407140
private theorem box26277_14_gram19_checked : box26277_14_gram19.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box26277_14_gram19_run (by decide +kernel)

private def box26277_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram18_right.bind (run row26277Orientation.signs 8 0x541054b750b770b4b0745041b4705470))).map Grid.toRows)
private def box26277_14_gram20_run0 : Option (Grid 12) := box26277_14_gram20_run0Rows.map Grid.ofRows
private theorem box26277_14_gram20_run0_eq : (box26277_14_gram18_right.bind (run row26277Orientation.signs 8 0x541054b750b770b4b0745041b4705470)) = box26277_14_gram20_run0 := by decide +kernel

private theorem box26277_14_gram20_run : box26277_14_gram18_right.bind (run row26277Orientation.signs 8 0x541054b750b770b4b0745041b4705470) = box26277_14_gram20_run0 :=
  box26277_14_gram20_run0_eq

def box26277_14_gram20 : Tree 12 := .close 8 0x541054b750b770b4b0745041b4705470
private theorem box26277_14_gram20_checked : box26277_14_gram20.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram18_right = true :=
  Tree.checkToFrom_close_eq box26277_14_gram20_run (by decide +kernel)

def box26277_14_gram18 : Tree 12 := .split 0 0x0 0 7 (105995085834082) box26277_14_gram19 box26277_14_gram20
private theorem box26277_14_gram18_checked : box26277_14_gram18.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram17_left = true :=
  Tree.checkToFrom_split_eq box26277_14_gram18_run box26277_14_gram18_left_eq box26277_14_gram18_right_eq box26277_14_gram19_checked box26277_14_gram20_checked

private def box26277_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram17_right.bind (run row26277Orientation.signs 3 0x87b3b340b140))).map Grid.toRows)
private def box26277_14_gram21_run0 : Option (Grid 12) := box26277_14_gram21_run0Rows.map Grid.ofRows
private theorem box26277_14_gram21_run0_eq : (box26277_14_gram17_right.bind (run row26277Orientation.signs 3 0x87b3b340b140)) = box26277_14_gram21_run0 := by decide +kernel

private theorem box26277_14_gram21_run : box26277_14_gram17_right.bind (run row26277Orientation.signs 3 0x87b3b340b140) = box26277_14_gram21_run0 :=
  box26277_14_gram21_run0_eq

private def box26277_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram21_run0 0 0 0 7 (106108074028560) false).map Grid.toRows)
private def box26277_14_gram21_left : Option (Grid 12) := box26277_14_gram21_leftRows.map Grid.ofRows
private theorem box26277_14_gram21_left_eq : splitChild? row26277Orientation.signs box26277_14_gram21_run0 0 0 0 7 (106108074028560) false = box26277_14_gram21_left := by decide +kernel

private def box26277_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram21_run0 0 0 0 7 (106108074028560) true).map Grid.toRows)
private def box26277_14_gram21_right : Option (Grid 12) := box26277_14_gram21_rightRows.map Grid.ofRows
private theorem box26277_14_gram21_right_eq : splitChild? row26277Orientation.signs box26277_14_gram21_run0 0 0 0 7 (106108074028560) true = box26277_14_gram21_right := by decide +kernel

private def box26277_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram21_left.bind (run row26277Orientation.signs 7 0x8173b387807387b1b17573407140))).map Grid.toRows)
private def box26277_14_gram22_run0 : Option (Grid 12) := box26277_14_gram22_run0Rows.map Grid.ofRows
private theorem box26277_14_gram22_run0_eq : (box26277_14_gram21_left.bind (run row26277Orientation.signs 7 0x8173b387807387b1b17573407140)) = box26277_14_gram22_run0 := by decide +kernel

private theorem box26277_14_gram22_run : box26277_14_gram21_left.bind (run row26277Orientation.signs 7 0x8173b387807387b1b17573407140) = box26277_14_gram22_run0 :=
  box26277_14_gram22_run0_eq

private def box26277_14_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram22_run0 0 0 0 11 (130180874589577) false).map Grid.toRows)
private def box26277_14_gram22_left : Option (Grid 12) := box26277_14_gram22_leftRows.map Grid.ofRows
private theorem box26277_14_gram22_left_eq : splitChild? row26277Orientation.signs box26277_14_gram22_run0 0 0 0 11 (130180874589577) false = box26277_14_gram22_left := by decide +kernel

private def box26277_14_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram22_run0 0 0 0 11 (130180874589577) true).map Grid.toRows)
private def box26277_14_gram22_right : Option (Grid 12) := box26277_14_gram22_rightRows.map Grid.ofRows
private theorem box26277_14_gram22_right_eq : splitChild? row26277Orientation.signs box26277_14_gram22_run0 0 0 0 11 (130180874589577) true = box26277_14_gram22_right := by decide +kernel

private def box26277_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram22_left.bind (run row26277Orientation.signs 32 0xb985987597b38573875385b993b8b59798739753935093b893b79087978590b4987385739753804387b184b09450b13093b898b785b793b7b3879087978590b4857381738043905287b19871534184b0b130541085b794b7b38797b592b5917591658173804387b1b541504184b06540b130541092b752b7b38797b565748173804387b1b541504184b05470b130541050b7b38780b3b2738173607287b1b2707640b340b130))).map Grid.toRows)
private def box26277_14_gram23_run0 : Option (Grid 12) := box26277_14_gram23_run0Rows.map Grid.ofRows
private theorem box26277_14_gram23_run0_eq : (box26277_14_gram22_left.bind (run row26277Orientation.signs 32 0xb985987597b38573875385b993b8b59798739753935093b893b79087978590b4987385739753804387b184b09450b13093b898b785b793b7b3879087978590b4857381738043905287b19871534184b0b130541085b794b7b38797b592b5917591658173804387b1b541504184b06540b130541092b752b7b38797b565748173804387b1b541504184b05470b130541050b7b38780b3b2738173607287b1b2707640b340b130)) = box26277_14_gram23_run0 := by decide +kernel

private def box26277_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram23_run0.bind (run row26277Orientation.signs 32 0xb985987597b38573875385b993b8b59798739753935093b893b79087978590b4987385739753804387b184b09450b13093b898b785b793b7b3879087978590b4857381738043905287b19871534184b0b130541085b794b7b38797b592b59175916581738043))).map Grid.toRows)
private def box26277_14_gram23_run32 : Option (Grid 12) := box26277_14_gram23_run32Rows.map Grid.ofRows
private theorem box26277_14_gram23_run32_eq : (box26277_14_gram23_run0.bind (run row26277Orientation.signs 32 0xb985987597b38573875385b993b8b59798739753935093b893b79087978590b4987385739753804387b184b09450b13093b898b785b793b7b3879087978590b4857381738043905287b19871534184b0b130541085b794b7b38797b592b59175916581738043)) = box26277_14_gram23_run32 := by decide +kernel

private def box26277_14_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram23_run32.bind (run row26277Orientation.signs 19 0xb985987597b38573875385b993b8b59798739753935093b893b79087978590b4987385739753))).map Grid.toRows)
private def box26277_14_gram23_run64 : Option (Grid 12) := box26277_14_gram23_run64Rows.map Grid.ofRows
private theorem box26277_14_gram23_run64_eq : (box26277_14_gram23_run32.bind (run row26277Orientation.signs 19 0xb985987597b38573875385b993b8b59798739753935093b893b79087978590b4987385739753)) = box26277_14_gram23_run64 := by decide +kernel

private theorem box26277_14_gram23_run : box26277_14_gram22_left.bind (run row26277Orientation.signs 83 0xb985987597b38573875385b993b8b59798739753935093b893b79087978590b4987385739753804387b184b09450b13093b898b785b793b7b3879087978590b4857381738043905287b19871534184b0b130541085b794b7b38797b592b5917591658173804387b1b541504184b06540b130541092b752b7b38797b565748173804387b1b541504184b05470b130541050b7b38780b3b2738173607287b1b2707640b340b130) = box26277_14_gram23_run64 :=
  run_from_eq row26277Orientation.signs 32 51 0xb985987597b38573875385b993b8b59798739753935093b893b79087978590b4987385739753804387b184b09450b13093b898b785b793b7b3879087978590b4857381738043905287b19871534184b0b130541085b794b7b38797b592b5917591658173804387b1b541504184b06540b130541092b752b7b38797b565748173804387b1b541504184b05470b130541050b7b38780b3b2738173607287b1b2707640b340b130 box26277_14_gram23_run0_eq (run_from_eq row26277Orientation.signs 32 19 0xb985987597b38573875385b993b8b59798739753935093b893b79087978590b4987385739753804387b184b09450b13093b898b785b793b7b3879087978590b4857381738043905287b19871534184b0b130541085b794b7b38797b592b59175916581738043 box26277_14_gram23_run32_eq (box26277_14_gram23_run64_eq))

def box26277_14_gram23 : Tree 12 := .close 83 0xb985987597b38573875385b993b8b59798739753935093b893b79087978590b4987385739753804387b184b09450b13093b898b785b793b7b3879087978590b4857381738043905287b19871534184b0b130541085b794b7b38797b592b5917591658173804387b1b541504184b06540b130541092b752b7b38797b565748173804387b1b541504184b05470b130541050b7b38780b3b2738173607287b1b2707640b340b130
private theorem box26277_14_gram23_checked : box26277_14_gram23.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram22_left = true :=
  Tree.checkToFrom_close_eq box26277_14_gram23_run (by decide +kernel)

private def box26277_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram22_right.bind (run row26277Orientation.signs 25 0xb38780b387b1b130b387817387b1b130b387817387b1b130b387817387b1b130b3878173607287b142b0b2707640b340b130))).map Grid.toRows)
private def box26277_14_gram24_run0 : Option (Grid 12) := box26277_14_gram24_run0Rows.map Grid.ofRows
private theorem box26277_14_gram24_run0_eq : (box26277_14_gram22_right.bind (run row26277Orientation.signs 25 0xb38780b387b1b130b387817387b1b130b387817387b1b130b387817387b1b130b3878173607287b142b0b2707640b340b130)) = box26277_14_gram24_run0 := by decide +kernel

private theorem box26277_14_gram24_run : box26277_14_gram22_right.bind (run row26277Orientation.signs 25 0xb38780b387b1b130b387817387b1b130b387817387b1b130b387817387b1b130b3878173607287b142b0b2707640b340b130) = box26277_14_gram24_run0 :=
  box26277_14_gram24_run0_eq

private def box26277_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram24_run0 0 0 0 7 (93248026030435) false).map Grid.toRows)
private def box26277_14_gram24_left : Option (Grid 12) := box26277_14_gram24_leftRows.map Grid.ofRows
private theorem box26277_14_gram24_left_eq : splitChild? row26277Orientation.signs box26277_14_gram24_run0 0 0 0 7 (93248026030435) false = box26277_14_gram24_left := by decide +kernel

private def box26277_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_14_gram24_run0 0 0 0 7 (93248026030435) true).map Grid.toRows)
private def box26277_14_gram24_right : Option (Grid 12) := box26277_14_gram24_rightRows.map Grid.ofRows
private theorem box26277_14_gram24_right_eq : splitChild? row26277Orientation.signs box26277_14_gram24_run0 0 0 0 7 (93248026030435) true = box26277_14_gram24_right := by decide +kernel

private def box26277_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram24_left.bind (run row26277Orientation.signs 30 0x85b998b5b573857387b19871534187b0b340b13085b780b7b387918797b5b17591656574b573817380435471537187b084b0b470b370764073407140))).map Grid.toRows)
private def box26277_14_gram25_run0 : Option (Grid 12) := box26277_14_gram25_run0Rows.map Grid.ofRows
private theorem box26277_14_gram25_run0_eq : (box26277_14_gram24_left.bind (run row26277Orientation.signs 30 0x85b998b5b573857387b19871534187b0b340b13085b780b7b387918797b5b17591656574b573817380435471537187b084b0b470b370764073407140)) = box26277_14_gram25_run0 := by decide +kernel

private theorem box26277_14_gram25_run : box26277_14_gram24_left.bind (run row26277Orientation.signs 30 0x85b998b5b573857387b19871534187b0b340b13085b780b7b387918797b5b17591656574b573817380435471537187b084b0b470b370764073407140) = box26277_14_gram25_run0 :=
  box26277_14_gram25_run0_eq

def box26277_14_gram25 : Tree 12 := .close 30 0x85b998b5b573857387b19871534187b0b340b13085b780b7b387918797b5b17591656574b573817380435471537187b084b0b470b370764073407140
private theorem box26277_14_gram25_checked : box26277_14_gram25.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box26277_14_gram25_run (by decide +kernel)

private def box26277_14_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram24_right.bind (run row26277Orientation.signs 32 0x90a6a09590b4a07390739753a762a5629650945093507640b43093b898b794b793b790b7b38790879785a2859075a26565748573827352738073607287b1987153417640b13085b7b387918797b5b1759165657481736072764287b15471b5415041b470547042703270764073407140))).map Grid.toRows)
private def box26277_14_gram26_run0 : Option (Grid 12) := box26277_14_gram26_run0Rows.map Grid.ofRows
private theorem box26277_14_gram26_run0_eq : (box26277_14_gram24_right.bind (run row26277Orientation.signs 32 0x90a6a09590b4a07390739753a762a5629650945093507640b43093b898b794b793b790b7b38790879785a2859075a26565748573827352738073607287b1987153417640b13085b7b387918797b5b1759165657481736072764287b15471b5415041b470547042703270764073407140)) = box26277_14_gram26_run0 := by decide +kernel

private def box26277_14_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram26_run0.bind (run row26277Orientation.signs 24 0x90a6a09590b4a07390739753a762a5629650945093507640b43093b898b794b793b790b7b38790879785a2859075a265))).map Grid.toRows)
private def box26277_14_gram26_run32 : Option (Grid 12) := box26277_14_gram26_run32Rows.map Grid.ofRows
private theorem box26277_14_gram26_run32_eq : (box26277_14_gram26_run0.bind (run row26277Orientation.signs 24 0x90a6a09590b4a07390739753a762a5629650945093507640b43093b898b794b793b790b7b38790879785a2859075a265)) = box26277_14_gram26_run32 := by decide +kernel

private theorem box26277_14_gram26_run : box26277_14_gram24_right.bind (run row26277Orientation.signs 56 0x90a6a09590b4a07390739753a762a5629650945093507640b43093b898b794b793b790b7b38790879785a2859075a26565748573827352738073607287b1987153417640b13085b7b387918797b5b1759165657481736072764287b15471b5415041b470547042703270764073407140) = box26277_14_gram26_run32 :=
  run_from_eq row26277Orientation.signs 32 24 0x90a6a09590b4a07390739753a762a5629650945093507640b43093b898b794b793b790b7b38790879785a2859075a26565748573827352738073607287b1987153417640b13085b7b387918797b5b1759165657481736072764287b15471b5415041b470547042703270764073407140 box26277_14_gram26_run0_eq (box26277_14_gram26_run32_eq)

def box26277_14_gram26 : Tree 12 := .close 56 0x90a6a09590b4a07390739753a762a5629650945093507640b43093b898b794b793b790b7b38790879785a2859075a26565748573827352738073607287b1987153417640b13085b7b387918797b5b1759165657481736072764287b15471b5415041b470547042703270764073407140
private theorem box26277_14_gram26_checked : box26277_14_gram26.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram24_right = true :=
  Tree.checkToFrom_close_eq box26277_14_gram26_run (by decide +kernel)

def box26277_14_gram24 : Tree 12 := .split 25 0xb38780b387b1b130b387817387b1b130b387817387b1b130b387817387b1b130b3878173607287b142b0b2707640b340b130 0 7 (93248026030435) box26277_14_gram25 box26277_14_gram26
private theorem box26277_14_gram24_checked : box26277_14_gram24.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram22_right = true :=
  Tree.checkToFrom_split_eq box26277_14_gram24_run box26277_14_gram24_left_eq box26277_14_gram24_right_eq box26277_14_gram25_checked box26277_14_gram26_checked

def box26277_14_gram22 : Tree 12 := .split 7 0x8173b387807387b1b17573407140 0 11 (130180874589577) box26277_14_gram23 box26277_14_gram24
private theorem box26277_14_gram22_checked : box26277_14_gram22.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram21_left = true :=
  Tree.checkToFrom_split_eq box26277_14_gram22_run box26277_14_gram22_left_eq box26277_14_gram22_right_eq box26277_14_gram23_checked box26277_14_gram24_checked

private def box26277_14_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram21_right.bind (run row26277Orientation.signs 32 0x86a996a898a69873975387b186b193719650b140714093b891b896a890b7b3879087b37597b380b3987381739753b672703287b186b1b6719371b470b27032506140b53093b893b7b38797b5b375b17591759075b2735273817387b19871b1407140b530b38797b5b375916573648173703287b1b541b4703250b64065406340b1407140b17552737153b67260727032637153415041b4705470b2703270764071407320))).map Grid.toRows)
private def box26277_14_gram27_run0 : Option (Grid 12) := box26277_14_gram27_run0Rows.map Grid.ofRows
private theorem box26277_14_gram27_run0_eq : (box26277_14_gram21_right.bind (run row26277Orientation.signs 32 0x86a996a898a69873975387b186b193719650b140714093b891b896a890b7b3879087b37597b380b3987381739753b672703287b186b1b6719371b470b27032506140b53093b893b7b38797b5b375b17591759075b2735273817387b19871b1407140b530b38797b5b375916573648173703287b1b541b4703250b64065406340b1407140b17552737153b67260727032637153415041b4705470b2703270764071407320)) = box26277_14_gram27_run0 := by decide +kernel

private def box26277_14_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram27_run0.bind (run row26277Orientation.signs 32 0x86a996a898a69873975387b186b193719650b140714093b891b896a890b7b3879087b37597b380b3987381739753b672703287b186b1b6719371b470b27032506140b53093b893b7b38797b5b375b17591759075b2735273817387b19871b1407140b530))).map Grid.toRows)
private def box26277_14_gram27_run32 : Option (Grid 12) := box26277_14_gram27_run32Rows.map Grid.ofRows
private theorem box26277_14_gram27_run32_eq : (box26277_14_gram27_run0.bind (run row26277Orientation.signs 32 0x86a996a898a69873975387b186b193719650b140714093b891b896a890b7b3879087b37597b380b3987381739753b672703287b186b1b6719371b470b27032506140b53093b893b7b38797b5b375b17591759075b2735273817387b19871b1407140b530)) = box26277_14_gram27_run32 := by decide +kernel

private def box26277_14_gram27_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_14_gram27_run32.bind (run row26277Orientation.signs 18 0x86a996a898a69873975387b186b193719650b140714093b891b896a890b7b3879087b375))).map Grid.toRows)
private def box26277_14_gram27_run64 : Option (Grid 12) := box26277_14_gram27_run64Rows.map Grid.ofRows
private theorem box26277_14_gram27_run64_eq : (box26277_14_gram27_run32.bind (run row26277Orientation.signs 18 0x86a996a898a69873975387b186b193719650b140714093b891b896a890b7b3879087b375)) = box26277_14_gram27_run64 := by decide +kernel

private theorem box26277_14_gram27_run : box26277_14_gram21_right.bind (run row26277Orientation.signs 82 0x86a996a898a69873975387b186b193719650b140714093b891b896a890b7b3879087b37597b380b3987381739753b672703287b186b1b6719371b470b27032506140b53093b893b7b38797b5b375b17591759075b2735273817387b19871b1407140b530b38797b5b375916573648173703287b1b541b4703250b64065406340b1407140b17552737153b67260727032637153415041b4705470b2703270764071407320) = box26277_14_gram27_run64 :=
  run_from_eq row26277Orientation.signs 32 50 0x86a996a898a69873975387b186b193719650b140714093b891b896a890b7b3879087b37597b380b3987381739753b672703287b186b1b6719371b470b27032506140b53093b893b7b38797b5b375b17591759075b2735273817387b19871b1407140b530b38797b5b375916573648173703287b1b541b4703250b64065406340b1407140b17552737153b67260727032637153415041b4705470b2703270764071407320 box26277_14_gram27_run0_eq (run_from_eq row26277Orientation.signs 32 18 0x86a996a898a69873975387b186b193719650b140714093b891b896a890b7b3879087b37597b380b3987381739753b672703287b186b1b6719371b470b27032506140b53093b893b7b38797b5b375b17591759075b2735273817387b19871b1407140b530 box26277_14_gram27_run32_eq (box26277_14_gram27_run64_eq))

def box26277_14_gram27 : Tree 12 := .close 82 0x86a996a898a69873975387b186b193719650b140714093b891b896a890b7b3879087b37597b380b3987381739753b672703287b186b1b6719371b470b27032506140b53093b893b7b38797b5b375b17591759075b2735273817387b19871b1407140b530b38797b5b375916573648173703287b1b541b4703250b64065406340b1407140b17552737153b67260727032637153415041b4705470b2703270764071407320
private theorem box26277_14_gram27_checked : box26277_14_gram27.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box26277_14_gram27_run (by decide +kernel)

def box26277_14_gram21 : Tree 12 := .split 3 0x87b3b340b140 0 7 (106108074028560) box26277_14_gram22 box26277_14_gram27
private theorem box26277_14_gram21_checked : box26277_14_gram21.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram17_right = true :=
  Tree.checkToFrom_split_eq box26277_14_gram21_run box26277_14_gram21_left_eq box26277_14_gram21_right_eq box26277_14_gram22_checked box26277_14_gram27_checked

def box26277_14_gram17 : Tree 12 := .split 8 0xa5b9b541b1757053b541504154707140 0 11 (114351165158992) box26277_14_gram18 box26277_14_gram21
private theorem box26277_14_gram17_checked : box26277_14_gram17.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box26277_14_gram17_run box26277_14_gram17_left_eq box26277_14_gram17_right_eq box26277_14_gram18_checked box26277_14_gram21_checked

def box26277_14_gram7 : Tree 12 := .split 3 0xb140b130b340 0 7 (80387978032311) box26277_14_gram8 box26277_14_gram17
theorem box26277_14_gram7_checked : box26277_14_gram7.checkToFrom row26277Orientation.signs (fun _ => false) box26277_14_gram6_left = true :=
  Tree.checkToFrom_split_eq box26277_14_gram7_run box26277_14_gram7_left_eq box26277_14_gram7_right_eq box26277_14_gram8_checked box26277_14_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
