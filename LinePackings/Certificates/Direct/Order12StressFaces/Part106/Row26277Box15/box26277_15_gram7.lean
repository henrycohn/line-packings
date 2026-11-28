module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Box15.Bounds

/-! # Gram checks for row 26277 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box26277_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram6_left.bind (run row26277Orientation.signs 3 0xb130b273b340))).map Grid.toRows)
private def box26277_15_gram7_run0 : Option (Grid 12) := box26277_15_gram7_run0Rows.map Grid.ofRows
private theorem box26277_15_gram7_run0_eq : (box26277_15_gram6_left.bind (run row26277Orientation.signs 3 0xb130b273b340)) = box26277_15_gram7_run0 := by decide +kernel

private theorem box26277_15_gram7_run : box26277_15_gram6_left.bind (run row26277Orientation.signs 3 0xb130b273b340) = box26277_15_gram7_run0 :=
  box26277_15_gram7_run0_eq

private def box26277_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram7_run0 0 0 0 7 (80247028800549) false).map Grid.toRows)
private def box26277_15_gram7_left : Option (Grid 12) := box26277_15_gram7_leftRows.map Grid.ofRows
private theorem box26277_15_gram7_left_eq : splitChild? row26277Orientation.signs box26277_15_gram7_run0 0 0 0 7 (80247028800549) false = box26277_15_gram7_left := by decide +kernel

private def box26277_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram7_run0 0 0 0 7 (80247028800549) true).map Grid.toRows)
private def box26277_15_gram7_right : Option (Grid 12) := box26277_15_gram7_rightRows.map Grid.ofRows
private theorem box26277_15_gram7_right_eq : splitChild? row26277Orientation.signs box26277_15_gram7_run0 0 0 0 7 (80247028800549) true = box26277_15_gram7_right := by decide +kernel

private theorem box26277_15_gram8_run : box26277_15_gram7_left.bind (run row26277Orientation.signs 0 0x0) = box26277_15_gram7_left :=
  run_from_zero row26277Orientation.signs 0 box26277_15_gram7_left

private def box26277_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram7_left 0 0 0 11 (115765726411061) false).map Grid.toRows)
private def box26277_15_gram8_left : Option (Grid 12) := box26277_15_gram8_leftRows.map Grid.ofRows
private theorem box26277_15_gram8_left_eq : splitChild? row26277Orientation.signs box26277_15_gram7_left 0 0 0 11 (115765726411061) false = box26277_15_gram8_left := by decide +kernel

private def box26277_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram7_left 0 0 0 11 (115765726411061) true).map Grid.toRows)
private def box26277_15_gram8_right : Option (Grid 12) := box26277_15_gram8_rightRows.map Grid.ofRows
private theorem box26277_15_gram8_right_eq : splitChild? row26277Orientation.signs box26277_15_gram7_left 0 0 0 11 (115765726411061) true = box26277_15_gram8_right := by decide +kernel

private def box26277_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram8_left.bind (run row26277Orientation.signs 5 0x50b780b3b541b340b140))).map Grid.toRows)
private def box26277_15_gram9_run0 : Option (Grid 12) := box26277_15_gram9_run0Rows.map Grid.ofRows
private theorem box26277_15_gram9_run0_eq : (box26277_15_gram8_left.bind (run row26277Orientation.signs 5 0x50b780b3b541b340b140)) = box26277_15_gram9_run0 := by decide +kernel

private theorem box26277_15_gram9_run : box26277_15_gram8_left.bind (run row26277Orientation.signs 5 0x50b780b3b541b340b140) = box26277_15_gram9_run0 :=
  box26277_15_gram9_run0_eq

private def box26277_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram9_run0 0 0 0 7 (55061700377075) false).map Grid.toRows)
private def box26277_15_gram9_left : Option (Grid 12) := box26277_15_gram9_leftRows.map Grid.ofRows
private theorem box26277_15_gram9_left_eq : splitChild? row26277Orientation.signs box26277_15_gram9_run0 0 0 0 7 (55061700377075) false = box26277_15_gram9_left := by decide +kernel

private def box26277_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram9_run0 0 0 0 7 (55061700377075) true).map Grid.toRows)
private def box26277_15_gram9_right : Option (Grid 12) := box26277_15_gram9_rightRows.map Grid.ofRows
private theorem box26277_15_gram9_right_eq : splitChild? row26277Orientation.signs box26277_15_gram9_run0 0 0 0 7 (55061700377075) true = box26277_15_gram9_right := by decide +kernel

private def box26277_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram9_left.bind (run row26277Orientation.signs 32 0x91b89175817597b38143843184b0987093b873b898b785b781758573975381438043b341b04187b084b0b470843093b873b885b793b780b7b38797b5b1758043b541b341b04187b084b09870b470b14090b780b797b5b1758043b541b04187b084b0b470b14080b7b1758043b541b04187b084b0b470b140b17580b385619051b541b3415341b0415470b14080b750b7b17565746174b5715471b5417621652187b0b47054702170734071407130))).map Grid.toRows)
private def box26277_15_gram10_run0 : Option (Grid 12) := box26277_15_gram10_run0Rows.map Grid.ofRows
private theorem box26277_15_gram10_run0_eq : (box26277_15_gram9_left.bind (run row26277Orientation.signs 32 0x91b89175817597b38143843184b0987093b873b898b785b781758573975381438043b341b04187b084b0b470843093b873b885b793b780b7b38797b5b1758043b541b341b04187b084b09870b470b14090b780b797b5b1758043b541b04187b084b0b470b14080b7b1758043b541b04187b084b0b470b140b17580b385619051b541b3415341b0415470b14080b750b7b17565746174b5715471b5417621652187b0b47054702170734071407130)) = box26277_15_gram10_run0 := by decide +kernel

private def box26277_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram10_run0.bind (run row26277Orientation.signs 32 0x91b89175817597b38143843184b0987093b873b898b785b781758573975381438043b341b04187b084b0b470843093b873b885b793b780b7b38797b5b1758043b541b341b04187b084b09870b470b14090b780b797b5b1758043b541b04187b084b0b470b14080b7b1758043b541))).map Grid.toRows)
private def box26277_15_gram10_run32 : Option (Grid 12) := box26277_15_gram10_run32Rows.map Grid.ofRows
private theorem box26277_15_gram10_run32_eq : (box26277_15_gram10_run0.bind (run row26277Orientation.signs 32 0x91b89175817597b38143843184b0987093b873b898b785b781758573975381438043b341b04187b084b0b470843093b873b885b793b780b7b38797b5b1758043b541b341b04187b084b09870b470b14090b780b797b5b1758043b541b04187b084b0b470b14080b7b1758043b541)) = box26277_15_gram10_run32 := by decide +kernel

private def box26277_15_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram10_run32.bind (run row26277Orientation.signs 23 0x91b89175817597b38143843184b0987093b873b898b785b781758573975381438043b341b04187b084b0b4708430))).map Grid.toRows)
private def box26277_15_gram10_run64 : Option (Grid 12) := box26277_15_gram10_run64Rows.map Grid.ofRows
private theorem box26277_15_gram10_run64_eq : (box26277_15_gram10_run32.bind (run row26277Orientation.signs 23 0x91b89175817597b38143843184b0987093b873b898b785b781758573975381438043b341b04187b084b0b4708430)) = box26277_15_gram10_run64 := by decide +kernel

private theorem box26277_15_gram10_run : box26277_15_gram9_left.bind (run row26277Orientation.signs 87 0x91b89175817597b38143843184b0987093b873b898b785b781758573975381438043b341b04187b084b0b470843093b873b885b793b780b7b38797b5b1758043b541b341b04187b084b09870b470b14090b780b797b5b1758043b541b04187b084b0b470b14080b7b1758043b541b04187b084b0b470b140b17580b385619051b541b3415341b0415470b14080b750b7b17565746174b5715471b5417621652187b0b47054702170734071407130) = box26277_15_gram10_run64 :=
  run_from_eq row26277Orientation.signs 32 55 0x91b89175817597b38143843184b0987093b873b898b785b781758573975381438043b341b04187b084b0b470843093b873b885b793b780b7b38797b5b1758043b541b341b04187b084b09870b470b14090b780b797b5b1758043b541b04187b084b0b470b14080b7b1758043b541b04187b084b0b470b140b17580b385619051b541b3415341b0415470b14080b750b7b17565746174b5715471b5417621652187b0b47054702170734071407130 box26277_15_gram10_run0_eq (run_from_eq row26277Orientation.signs 32 23 0x91b89175817597b38143843184b0987093b873b898b785b781758573975381438043b341b04187b084b0b470843093b873b885b793b780b7b38797b5b1758043b541b341b04187b084b09870b470b14090b780b797b5b1758043b541b04187b084b0b470b14080b7b1758043b541 box26277_15_gram10_run32_eq (box26277_15_gram10_run64_eq))

def box26277_15_gram10 : Tree 12 := .close 87 0x91b89175817597b38143843184b0987093b873b898b785b781758573975381438043b341b04187b084b0b470843093b873b885b793b780b7b38797b5b1758043b541b341b04187b084b09870b470b14090b780b797b5b1758043b541b04187b084b0b470b14080b7b1758043b541b04187b084b0b470b140b17580b385619051b541b3415341b0415470b14080b750b7b17565746174b5715471b5417621652187b0b47054702170734071407130
private theorem box26277_15_gram10_checked : box26277_15_gram10.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box26277_15_gram10_run (by decide +kernel)

private def box26277_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram9_right.bind (run row26277Orientation.signs 32 0x85b998b5987385739753b541534187b0b140541093b873b898b785b793b7b38797b580b387b1b541b341b041504187b05470b140b41050b7b1755471734071407130))).map Grid.toRows)
private def box26277_15_gram11_run0 : Option (Grid 12) := box26277_15_gram11_run0Rows.map Grid.ofRows
private theorem box26277_15_gram11_run0_eq : (box26277_15_gram9_right.bind (run row26277Orientation.signs 32 0x85b998b5987385739753b541534187b0b140541093b873b898b785b793b7b38797b580b387b1b541b341b041504187b05470b140b41050b7b1755471734071407130)) = box26277_15_gram11_run0 := by decide +kernel

private def box26277_15_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram11_run0.bind (run row26277Orientation.signs 1 0x85b9))).map Grid.toRows)
private def box26277_15_gram11_run32 : Option (Grid 12) := box26277_15_gram11_run32Rows.map Grid.ofRows
private theorem box26277_15_gram11_run32_eq : (box26277_15_gram11_run0.bind (run row26277Orientation.signs 1 0x85b9)) = box26277_15_gram11_run32 := by decide +kernel

private theorem box26277_15_gram11_run : box26277_15_gram9_right.bind (run row26277Orientation.signs 33 0x85b998b5987385739753b541534187b0b140541093b873b898b785b793b7b38797b580b387b1b541b341b041504187b05470b140b41050b7b1755471734071407130) = box26277_15_gram11_run32 :=
  run_from_eq row26277Orientation.signs 32 1 0x85b998b5987385739753b541534187b0b140541093b873b898b785b793b7b38797b580b387b1b541b341b041504187b05470b140b41050b7b1755471734071407130 box26277_15_gram11_run0_eq (box26277_15_gram11_run32_eq)

def box26277_15_gram11 : Tree 12 := .close 33 0x85b998b5987385739753b541534187b0b140541093b873b898b785b793b7b38797b580b387b1b541b341b041504187b05470b140b41050b7b1755471734071407130
private theorem box26277_15_gram11_checked : box26277_15_gram11.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box26277_15_gram11_run (by decide +kernel)

def box26277_15_gram9 : Tree 12 := .split 5 0x50b780b3b541b340b140 0 7 (55061700377075) box26277_15_gram10 box26277_15_gram11
private theorem box26277_15_gram9_checked : box26277_15_gram9.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box26277_15_gram9_run box26277_15_gram9_left_eq box26277_15_gram9_right_eq box26277_15_gram10_checked box26277_15_gram11_checked

private def box26277_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram8_right.bind (run row26277Orientation.signs 3 0x80b3b340b140))).map Grid.toRows)
private def box26277_15_gram12_run0 : Option (Grid 12) := box26277_15_gram12_run0Rows.map Grid.ofRows
private theorem box26277_15_gram12_run0_eq : (box26277_15_gram8_right.bind (run row26277Orientation.signs 3 0x80b3b340b140)) = box26277_15_gram12_run0 := by decide +kernel

private theorem box26277_15_gram12_run : box26277_15_gram8_right.bind (run row26277Orientation.signs 3 0x80b3b340b140) = box26277_15_gram12_run0 :=
  box26277_15_gram12_run0_eq

private def box26277_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram12_run0 0 0 0 7 (55061700377075) false).map Grid.toRows)
private def box26277_15_gram12_left : Option (Grid 12) := box26277_15_gram12_leftRows.map Grid.ofRows
private theorem box26277_15_gram12_left_eq : splitChild? row26277Orientation.signs box26277_15_gram12_run0 0 0 0 7 (55061700377075) false = box26277_15_gram12_left := by decide +kernel

private def box26277_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram12_run0 0 0 0 7 (55061700377075) true).map Grid.toRows)
private def box26277_15_gram12_right : Option (Grid 12) := box26277_15_gram12_rightRows.map Grid.ofRows
private theorem box26277_15_gram12_right_eq : splitChild? row26277Orientation.signs box26277_15_gram12_run0 0 0 0 7 (55061700377075) true = box26277_15_gram12_right := by decide +kernel

private def box26277_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram12_left.bind (run row26277Orientation.signs 26 0x80b7804387b084b08740843070b880b7804387b084b080b7804387b084b080b7804387b084b080b780b387b0b34080b787b0b470))).map Grid.toRows)
private def box26277_15_gram13_run0 : Option (Grid 12) := box26277_15_gram13_run0Rows.map Grid.ofRows
private theorem box26277_15_gram13_run0_eq : (box26277_15_gram12_left.bind (run row26277Orientation.signs 26 0x80b7804387b084b08740843070b880b7804387b084b080b7804387b084b080b7804387b084b080b780b387b0b34080b787b0b470)) = box26277_15_gram13_run0 := by decide +kernel

private theorem box26277_15_gram13_run : box26277_15_gram12_left.bind (run row26277Orientation.signs 26 0x80b7804387b084b08740843070b880b7804387b084b080b7804387b084b080b7804387b084b080b780b387b0b34080b787b0b470) = box26277_15_gram13_run0 :=
  box26277_15_gram13_run0_eq

def box26277_15_gram13 : Tree 12 := .close 26 0x80b7804387b084b08740843070b880b7804387b084b080b7804387b084b080b7804387b084b080b780b387b0b34080b787b0b470
private theorem box26277_15_gram13_checked : box26277_15_gram13.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box26277_15_gram13_run (by decide +kernel)

private def box26277_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram12_right.bind (run row26277Orientation.signs 11 0x80b7807387b1b1755471b54187b05470734071407130))).map Grid.toRows)
private def box26277_15_gram14_run0 : Option (Grid 12) := box26277_15_gram14_run0Rows.map Grid.ofRows
private theorem box26277_15_gram14_run0_eq : (box26277_15_gram12_right.bind (run row26277Orientation.signs 11 0x80b7807387b1b1755471b54187b05470734071407130)) = box26277_15_gram14_run0 := by decide +kernel

private theorem box26277_15_gram14_run : box26277_15_gram12_right.bind (run row26277Orientation.signs 11 0x80b7807387b1b1755471b54187b05470734071407130) = box26277_15_gram14_run0 :=
  box26277_15_gram14_run0_eq

private def box26277_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram14_run0 0 0 0 11 (131421248284124) false).map Grid.toRows)
private def box26277_15_gram14_left : Option (Grid 12) := box26277_15_gram14_leftRows.map Grid.ofRows
private theorem box26277_15_gram14_left_eq : splitChild? row26277Orientation.signs box26277_15_gram14_run0 0 0 0 11 (131421248284124) false = box26277_15_gram14_left := by decide +kernel

private def box26277_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram14_run0 0 0 0 11 (131421248284124) true).map Grid.toRows)
private def box26277_15_gram14_right : Option (Grid 12) := box26277_15_gram14_rightRows.map Grid.ofRows
private theorem box26277_15_gram14_right_eq : splitChild? row26277Orientation.signs box26277_15_gram14_run0 0 0 0 11 (131421248284124) true = box26277_15_gram14_right := by decide +kernel

private def box26277_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram14_left.bind (run row26277Orientation.signs 32 0x31979387918773957195917597b39753b341534187b098709350b13093b891b898b793b790b780b7b3879087978597b38573814380435481b34187b084b098708430b13093b890b885b790b780b7b38797b5857381438043b54187b084b098708430b13090b780b7b38797b580439051b5415341504187b084b05470b13080b750b7b387804387b184b0b470b340b140))).map Grid.toRows)
private def box26277_15_gram15_run0 : Option (Grid 12) := box26277_15_gram15_run0Rows.map Grid.ofRows
private theorem box26277_15_gram15_run0_eq : (box26277_15_gram14_left.bind (run row26277Orientation.signs 32 0x31979387918773957195917597b39753b341534187b098709350b13093b891b898b793b790b780b7b3879087978597b38573814380435481b34187b084b098708430b13093b890b885b790b780b7b38797b5857381438043b54187b084b098708430b13090b780b7b38797b580439051b5415341504187b084b05470b13080b750b7b387804387b184b0b470b340b140)) = box26277_15_gram15_run0 := by decide +kernel

private def box26277_15_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram15_run0.bind (run row26277Orientation.signs 32 0x31979387918773957195917597b39753b341534187b098709350b13093b891b898b793b790b780b7b3879087978597b38573814380435481b34187b084b098708430b13093b890b885b790b780b7b387))).map Grid.toRows)
private def box26277_15_gram15_run32 : Option (Grid 12) := box26277_15_gram15_run32Rows.map Grid.ofRows
private theorem box26277_15_gram15_run32_eq : (box26277_15_gram15_run0.bind (run row26277Orientation.signs 32 0x31979387918773957195917597b39753b341534187b098709350b13093b891b898b793b790b780b7b3879087978597b38573814380435481b34187b084b098708430b13093b890b885b790b780b7b387)) = box26277_15_gram15_run32 := by decide +kernel

private def box26277_15_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram15_run32.bind (run row26277Orientation.signs 8 0x31979387918773957195917597b39753))).map Grid.toRows)
private def box26277_15_gram15_run64 : Option (Grid 12) := box26277_15_gram15_run64Rows.map Grid.ofRows
private theorem box26277_15_gram15_run64_eq : (box26277_15_gram15_run32.bind (run row26277Orientation.signs 8 0x31979387918773957195917597b39753)) = box26277_15_gram15_run64 := by decide +kernel

private theorem box26277_15_gram15_run : box26277_15_gram14_left.bind (run row26277Orientation.signs 72 0x31979387918773957195917597b39753b341534187b098709350b13093b891b898b793b790b780b7b3879087978597b38573814380435481b34187b084b098708430b13093b890b885b790b780b7b38797b5857381438043b54187b084b098708430b13090b780b7b38797b580439051b5415341504187b084b05470b13080b750b7b387804387b184b0b470b340b140) = box26277_15_gram15_run64 :=
  run_from_eq row26277Orientation.signs 32 40 0x31979387918773957195917597b39753b341534187b098709350b13093b891b898b793b790b780b7b3879087978597b38573814380435481b34187b084b098708430b13093b890b885b790b780b7b38797b5857381438043b54187b084b098708430b13090b780b7b38797b580439051b5415341504187b084b05470b13080b750b7b387804387b184b0b470b340b140 box26277_15_gram15_run0_eq (run_from_eq row26277Orientation.signs 32 8 0x31979387918773957195917597b39753b341534187b098709350b13093b891b898b793b790b780b7b3879087978597b38573814380435481b34187b084b098708430b13093b890b885b790b780b7b387 box26277_15_gram15_run32_eq (box26277_15_gram15_run64_eq))

def box26277_15_gram15 : Tree 12 := .close 72 0x31979387918773957195917597b39753b341534187b098709350b13093b891b898b793b790b780b7b3879087978597b38573814380435481b34187b084b098708430b13093b890b885b790b780b7b38797b5857381438043b54187b084b098708430b13090b780b7b38797b580439051b5415341504187b084b05470b13080b750b7b387804387b184b0b470b340b140
private theorem box26277_15_gram15_checked : box26277_15_gram15.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram14_left = true :=
  Tree.checkToFrom_close_eq box26277_15_gram15_run (by decide +kernel)

private def box26277_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram14_right.bind (run row26277Orientation.signs 14 0x80b787b08740843070b880b7804387b084b080b7804387b084b0b470))).map Grid.toRows)
private def box26277_15_gram16_run0 : Option (Grid 12) := box26277_15_gram16_run0Rows.map Grid.ofRows
private theorem box26277_15_gram16_run0_eq : (box26277_15_gram14_right.bind (run row26277Orientation.signs 14 0x80b787b08740843070b880b7804387b084b080b7804387b084b0b470)) = box26277_15_gram16_run0 := by decide +kernel

private theorem box26277_15_gram16_run : box26277_15_gram14_right.bind (run row26277Orientation.signs 14 0x80b787b08740843070b880b7804387b084b080b7804387b084b0b470) = box26277_15_gram16_run0 :=
  box26277_15_gram16_run0_eq

def box26277_15_gram16 : Tree 12 := .close 14 0x80b787b08740843070b880b7804387b084b080b7804387b084b0b470
private theorem box26277_15_gram16_checked : box26277_15_gram16.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box26277_15_gram16_run (by decide +kernel)

def box26277_15_gram14 : Tree 12 := .split 11 0x80b7807387b1b1755471b54187b05470734071407130 0 11 (131421248284124) box26277_15_gram15 box26277_15_gram16
private theorem box26277_15_gram14_checked : box26277_15_gram14.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box26277_15_gram14_run box26277_15_gram14_left_eq box26277_15_gram14_right_eq box26277_15_gram15_checked box26277_15_gram16_checked

def box26277_15_gram12 : Tree 12 := .split 3 0x80b3b340b140 0 7 (55061700377075) box26277_15_gram13 box26277_15_gram14
private theorem box26277_15_gram12_checked : box26277_15_gram12.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box26277_15_gram12_run box26277_15_gram12_left_eq box26277_15_gram12_right_eq box26277_15_gram13_checked box26277_15_gram14_checked

def box26277_15_gram8 : Tree 12 := .split 0 0x0 0 11 (115765726411061) box26277_15_gram9 box26277_15_gram12
private theorem box26277_15_gram8_checked : box26277_15_gram8.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box26277_15_gram8_run box26277_15_gram8_left_eq box26277_15_gram8_right_eq box26277_15_gram9_checked box26277_15_gram12_checked

private def box26277_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram7_right.bind (run row26277Orientation.signs 6 0x8073b6726072504154707640))).map Grid.toRows)
private def box26277_15_gram17_run0 : Option (Grid 12) := box26277_15_gram17_run0Rows.map Grid.ofRows
private theorem box26277_15_gram17_run0_eq : (box26277_15_gram7_right.bind (run row26277Orientation.signs 6 0x8073b6726072504154707640)) = box26277_15_gram17_run0 := by decide +kernel

private theorem box26277_15_gram17_run : box26277_15_gram7_right.bind (run row26277Orientation.signs 6 0x8073b6726072504154707640) = box26277_15_gram17_run0 :=
  box26277_15_gram17_run0_eq

private def box26277_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram17_run0 0 0 0 11 (115765726411061) false).map Grid.toRows)
private def box26277_15_gram17_left : Option (Grid 12) := box26277_15_gram17_leftRows.map Grid.ofRows
private theorem box26277_15_gram17_left_eq : splitChild? row26277Orientation.signs box26277_15_gram17_run0 0 0 0 11 (115765726411061) false = box26277_15_gram17_left := by decide +kernel

private def box26277_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram17_run0 0 0 0 11 (115765726411061) true).map Grid.toRows)
private def box26277_15_gram17_right : Option (Grid 12) := box26277_15_gram17_rightRows.map Grid.ofRows
private theorem box26277_15_gram17_right_eq : splitChild? row26277Orientation.signs box26277_15_gram17_run0 0 0 0 11 (115765726411061) true = box26277_15_gram17_right := by decide +kernel

private def box26277_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram17_left.bind (run row26277Orientation.signs 1 0xb140))).map Grid.toRows)
private def box26277_15_gram18_run0 : Option (Grid 12) := box26277_15_gram18_run0Rows.map Grid.ofRows
private theorem box26277_15_gram18_run0_eq : (box26277_15_gram17_left.bind (run row26277Orientation.signs 1 0xb140)) = box26277_15_gram18_run0 := by decide +kernel

private theorem box26277_15_gram18_run : box26277_15_gram17_left.bind (run row26277Orientation.signs 1 0xb140) = box26277_15_gram18_run0 :=
  box26277_15_gram18_run0_eq

private def box26277_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram18_run0 0 0 0 7 (105350909814690) false).map Grid.toRows)
private def box26277_15_gram18_left : Option (Grid 12) := box26277_15_gram18_leftRows.map Grid.ofRows
private theorem box26277_15_gram18_left_eq : splitChild? row26277Orientation.signs box26277_15_gram18_run0 0 0 0 7 (105350909814690) false = box26277_15_gram18_left := by decide +kernel

private def box26277_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram18_run0 0 0 0 7 (105350909814690) true).map Grid.toRows)
private def box26277_15_gram18_right : Option (Grid 12) := box26277_15_gram18_rightRows.map Grid.ofRows
private theorem box26277_15_gram18_right_eq : splitChild? row26277Orientation.signs box26277_15_gram18_run0 0 0 0 7 (105350909814690) true = box26277_15_gram18_right := by decide +kernel

private def box26277_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram18_left.bind (run row26277Orientation.signs 32 0x86a996a898b5857386b1b541534187b0547098509650b6406540b140b410541098b785b790b750b797b5657480b38573817387b1b541b341b041504187b05470b140b410541050b7b175b541b470734071408530))).map Grid.toRows)
private def box26277_15_gram19_run0 : Option (Grid 12) := box26277_15_gram19_run0Rows.map Grid.ofRows
private theorem box26277_15_gram19_run0_eq : (box26277_15_gram18_left.bind (run row26277Orientation.signs 32 0x86a996a898b5857386b1b541534187b0547098509650b6406540b140b410541098b785b790b750b797b5657480b38573817387b1b541b341b041504187b05470b140b410541050b7b175b541b470734071408530)) = box26277_15_gram19_run0 := by decide +kernel

private def box26277_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram19_run0.bind (run row26277Orientation.signs 10 0x86a996a898b5857386b1b541534187b054709850))).map Grid.toRows)
private def box26277_15_gram19_run32 : Option (Grid 12) := box26277_15_gram19_run32Rows.map Grid.ofRows
private theorem box26277_15_gram19_run32_eq : (box26277_15_gram19_run0.bind (run row26277Orientation.signs 10 0x86a996a898b5857386b1b541534187b054709850)) = box26277_15_gram19_run32 := by decide +kernel

private theorem box26277_15_gram19_run : box26277_15_gram18_left.bind (run row26277Orientation.signs 42 0x86a996a898b5857386b1b541534187b0547098509650b6406540b140b410541098b785b790b750b797b5657480b38573817387b1b541b341b041504187b05470b140b410541050b7b175b541b470734071408530) = box26277_15_gram19_run32 :=
  run_from_eq row26277Orientation.signs 32 10 0x86a996a898b5857386b1b541534187b0547098509650b6406540b140b410541098b785b790b750b797b5657480b38573817387b1b541b341b041504187b05470b140b410541050b7b175b541b470734071408530 box26277_15_gram19_run0_eq (box26277_15_gram19_run32_eq)

def box26277_15_gram19 : Tree 12 := .close 42 0x86a996a898b5857386b1b541534187b0547098509650b6406540b140b410541098b785b790b750b797b5657480b38573817387b1b541b341b041504187b05470b140b410541050b7b175b541b470734071408530
private theorem box26277_15_gram19_checked : box26277_15_gram19.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box26277_15_gram19_run (by decide +kernel)

private def box26277_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram18_right.bind (run row26277Orientation.signs 9 0x541054b750b770b4b074b5415041b4705470))).map Grid.toRows)
private def box26277_15_gram20_run0 : Option (Grid 12) := box26277_15_gram20_run0Rows.map Grid.ofRows
private theorem box26277_15_gram20_run0_eq : (box26277_15_gram18_right.bind (run row26277Orientation.signs 9 0x541054b750b770b4b074b5415041b4705470)) = box26277_15_gram20_run0 := by decide +kernel

private theorem box26277_15_gram20_run : box26277_15_gram18_right.bind (run row26277Orientation.signs 9 0x541054b750b770b4b074b5415041b4705470) = box26277_15_gram20_run0 :=
  box26277_15_gram20_run0_eq

def box26277_15_gram20 : Tree 12 := .close 9 0x541054b750b770b4b074b5415041b4705470
private theorem box26277_15_gram20_checked : box26277_15_gram20.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box26277_15_gram20_run (by decide +kernel)

def box26277_15_gram18 : Tree 12 := .split 1 0xb140 0 7 (105350909814690) box26277_15_gram19 box26277_15_gram20
private theorem box26277_15_gram18_checked : box26277_15_gram18.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box26277_15_gram18_run box26277_15_gram18_left_eq box26277_15_gram18_right_eq box26277_15_gram19_checked box26277_15_gram20_checked

private def box26277_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram17_right.bind (run row26277Orientation.signs 3 0xb54187b0b140))).map Grid.toRows)
private def box26277_15_gram21_run0 : Option (Grid 12) := box26277_15_gram21_run0Rows.map Grid.ofRows
private theorem box26277_15_gram21_run0_eq : (box26277_15_gram17_right.bind (run row26277Orientation.signs 3 0xb54187b0b140)) = box26277_15_gram21_run0 := by decide +kernel

private theorem box26277_15_gram21_run : box26277_15_gram17_right.bind (run row26277Orientation.signs 3 0xb54187b0b140) = box26277_15_gram21_run0 :=
  box26277_15_gram21_run0_eq

private def box26277_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram21_run0 0 0 0 7 (105350909814690) false).map Grid.toRows)
private def box26277_15_gram21_left : Option (Grid 12) := box26277_15_gram21_leftRows.map Grid.ofRows
private theorem box26277_15_gram21_left_eq : splitChild? row26277Orientation.signs box26277_15_gram21_run0 0 0 0 7 (105350909814690) false = box26277_15_gram21_left := by decide +kernel

private def box26277_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram21_run0 0 0 0 7 (105350909814690) true).map Grid.toRows)
private def box26277_15_gram21_right : Option (Grid 12) := box26277_15_gram21_rightRows.map Grid.ofRows
private theorem box26277_15_gram21_right_eq : splitChild? row26277Orientation.signs box26277_15_gram21_run0 0 0 0 7 (105350909814690) true = box26277_15_gram21_right := by decide +kernel

private def box26277_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram21_left.bind (run row26277Orientation.signs 4 0xb175807373407140))).map Grid.toRows)
private def box26277_15_gram22_run0 : Option (Grid 12) := box26277_15_gram22_run0Rows.map Grid.ofRows
private theorem box26277_15_gram22_run0_eq : (box26277_15_gram21_left.bind (run row26277Orientation.signs 4 0xb175807373407140)) = box26277_15_gram22_run0 := by decide +kernel

private theorem box26277_15_gram22_run : box26277_15_gram21_left.bind (run row26277Orientation.signs 4 0xb175807373407140) = box26277_15_gram22_run0 :=
  box26277_15_gram22_run0_eq

private def box26277_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram22_run0 0 0 0 11 (131421248284124) false).map Grid.toRows)
private def box26277_15_gram22_left : Option (Grid 12) := box26277_15_gram22_leftRows.map Grid.ofRows
private theorem box26277_15_gram22_left_eq : splitChild? row26277Orientation.signs box26277_15_gram22_run0 0 0 0 11 (131421248284124) false = box26277_15_gram22_left := by decide +kernel

private def box26277_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram22_run0 0 0 0 11 (131421248284124) true).map Grid.toRows)
private def box26277_15_gram22_right : Option (Grid 12) := box26277_15_gram22_rightRows.map Grid.ofRows
private theorem box26277_15_gram22_right_eq : splitChild? row26277Orientation.signs box26277_15_gram22_run0 0 0 0 11 (131421248284124) true = box26277_15_gram22_right := by decide +kernel

private def box26277_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram22_left.bind (run row26277Orientation.signs 27 0x85b7b38797b5804387b1b54184b0b130b3878173804387b1b130b387817387b1b130b387817387b084b0547050b780b342b0b270b340))).map Grid.toRows)
private def box26277_15_gram23_run0 : Option (Grid 12) := box26277_15_gram23_run0Rows.map Grid.ofRows
private theorem box26277_15_gram23_run0_eq : (box26277_15_gram22_left.bind (run row26277Orientation.signs 27 0x85b7b38797b5804387b1b54184b0b130b3878173804387b1b130b387817387b1b130b387817387b084b0547050b780b342b0b270b340)) = box26277_15_gram23_run0 := by decide +kernel

private theorem box26277_15_gram23_run : box26277_15_gram22_left.bind (run row26277Orientation.signs 27 0x85b7b38797b5804387b1b54184b0b130b3878173804387b1b130b387817387b1b130b387817387b084b0547050b780b342b0b270b340) = box26277_15_gram23_run0 :=
  box26277_15_gram23_run0_eq

private def box26277_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram23_run0 0 0 0 7 (92798969307619) false).map Grid.toRows)
private def box26277_15_gram23_left : Option (Grid 12) := box26277_15_gram23_leftRows.map Grid.ofRows
private theorem box26277_15_gram23_left_eq : splitChild? row26277Orientation.signs box26277_15_gram23_run0 0 0 0 7 (92798969307619) false = box26277_15_gram23_left := by decide +kernel

private def box26277_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram23_run0 0 0 0 7 (92798969307619) true).map Grid.toRows)
private def box26277_15_gram23_right : Option (Grid 12) := box26277_15_gram23_rightRows.map Grid.ofRows
private theorem box26277_15_gram23_right_eq : splitChild? row26277Orientation.signs box26277_15_gram23_run0 0 0 0 7 (92798969307619) true = box26277_15_gram23_right := by decide +kernel

private def box26277_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram23_left.bind (run row26277Orientation.signs 32 0x86a996a898b5857387b196b186b1b68198718671b54153415470b640b130541050b7b3879785b175916565746174857381736072764254715371504187b0b470427073407140))).map Grid.toRows)
private def box26277_15_gram24_run0 : Option (Grid 12) := box26277_15_gram24_run0Rows.map Grid.ofRows
private theorem box26277_15_gram24_run0_eq : (box26277_15_gram23_left.bind (run row26277Orientation.signs 32 0x86a996a898b5857387b196b186b1b68198718671b54153415470b640b130541050b7b3879785b175916565746174857381736072764254715371504187b0b470427073407140)) = box26277_15_gram24_run0 := by decide +kernel

private def box26277_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram24_run0.bind (run row26277Orientation.signs 3 0x86a996a898b5))).map Grid.toRows)
private def box26277_15_gram24_run32 : Option (Grid 12) := box26277_15_gram24_run32Rows.map Grid.ofRows
private theorem box26277_15_gram24_run32_eq : (box26277_15_gram24_run0.bind (run row26277Orientation.signs 3 0x86a996a898b5)) = box26277_15_gram24_run32 := by decide +kernel

private theorem box26277_15_gram24_run : box26277_15_gram23_left.bind (run row26277Orientation.signs 35 0x86a996a898b5857387b196b186b1b68198718671b54153415470b640b130541050b7b3879785b175916565746174857381736072764254715371504187b0b470427073407140) = box26277_15_gram24_run32 :=
  run_from_eq row26277Orientation.signs 32 3 0x86a996a898b5857387b196b186b1b68198718671b54153415470b640b130541050b7b3879785b175916565746174857381736072764254715371504187b0b470427073407140 box26277_15_gram24_run0_eq (box26277_15_gram24_run32_eq)

def box26277_15_gram24 : Tree 12 := .close 35 0x86a996a898b5857387b196b186b1b68198718671b54153415470b640b130541050b7b3879785b175916565746174857381736072764254715371504187b0b470427073407140
private theorem box26277_15_gram24_checked : box26277_15_gram24.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram23_left = true :=
  Tree.checkToFrom_close_eq box26277_15_gram24_run (by decide +kernel)

private def box26277_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram23_right.bind (run row26277Orientation.signs 32 0x86a996a898b596b5657498738573975387b186b1b681b54153415470b64076406140b130b410541093b898b785b793b750b7b3879785b175857381736072764287b1504154704270764073407140b130))).map Grid.toRows)
private def box26277_15_gram25_run0 : Option (Grid 12) := box26277_15_gram25_run0Rows.map Grid.ofRows
private theorem box26277_15_gram25_run0_eq : (box26277_15_gram23_right.bind (run row26277Orientation.signs 32 0x86a996a898b596b5657498738573975387b186b1b681b54153415470b64076406140b130b410541093b898b785b793b750b7b3879785b175857381736072764287b1504154704270764073407140b130)) = box26277_15_gram25_run0 := by decide +kernel

private def box26277_15_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram25_run0.bind (run row26277Orientation.signs 8 0x86a996a898b596b56574987385739753))).map Grid.toRows)
private def box26277_15_gram25_run32 : Option (Grid 12) := box26277_15_gram25_run32Rows.map Grid.ofRows
private theorem box26277_15_gram25_run32_eq : (box26277_15_gram25_run0.bind (run row26277Orientation.signs 8 0x86a996a898b596b56574987385739753)) = box26277_15_gram25_run32 := by decide +kernel

private theorem box26277_15_gram25_run : box26277_15_gram23_right.bind (run row26277Orientation.signs 40 0x86a996a898b596b5657498738573975387b186b1b681b54153415470b64076406140b130b410541093b898b785b793b750b7b3879785b175857381736072764287b1504154704270764073407140b130) = box26277_15_gram25_run32 :=
  run_from_eq row26277Orientation.signs 32 8 0x86a996a898b596b5657498738573975387b186b1b681b54153415470b64076406140b130b410541093b898b785b793b750b7b3879785b175857381736072764287b1504154704270764073407140b130 box26277_15_gram25_run0_eq (box26277_15_gram25_run32_eq)

def box26277_15_gram25 : Tree 12 := .close 40 0x86a996a898b596b5657498738573975387b186b1b681b54153415470b64076406140b130b410541093b898b785b793b750b7b3879785b175857381736072764287b1504154704270764073407140b130
private theorem box26277_15_gram25_checked : box26277_15_gram25.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram23_right = true :=
  Tree.checkToFrom_close_eq box26277_15_gram25_run (by decide +kernel)

def box26277_15_gram23 : Tree 12 := .split 27 0x85b7b38797b5804387b1b54184b0b130b3878173804387b1b130b387817387b1b130b387817387b084b0547050b780b342b0b270b340 0 7 (92798969307619) box26277_15_gram24 box26277_15_gram25
private theorem box26277_15_gram23_checked : box26277_15_gram23.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box26277_15_gram23_run box26277_15_gram23_left_eq box26277_15_gram23_right_eq box26277_15_gram24_checked box26277_15_gram25_checked

private def box26277_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram22_right.bind (run row26277Orientation.signs 10 0x80b3b38787b080b3b38787b080b342b0b270b340))).map Grid.toRows)
private def box26277_15_gram26_run0 : Option (Grid 12) := box26277_15_gram26_run0Rows.map Grid.ofRows
private theorem box26277_15_gram26_run0_eq : (box26277_15_gram22_right.bind (run row26277Orientation.signs 10 0x80b3b38787b080b3b38787b080b342b0b270b340)) = box26277_15_gram26_run0 := by decide +kernel

private theorem box26277_15_gram26_run : box26277_15_gram22_right.bind (run row26277Orientation.signs 10 0x80b3b38787b080b3b38787b080b342b0b270b340) = box26277_15_gram26_run0 :=
  box26277_15_gram26_run0_eq

private def box26277_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram26_run0 0 0 0 7 (92798969307619) false).map Grid.toRows)
private def box26277_15_gram26_left : Option (Grid 12) := box26277_15_gram26_leftRows.map Grid.ofRows
private theorem box26277_15_gram26_left_eq : splitChild? row26277Orientation.signs box26277_15_gram26_run0 0 0 0 7 (92798969307619) false = box26277_15_gram26_left := by decide +kernel

private def box26277_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_15_gram26_run0 0 0 0 7 (92798969307619) true).map Grid.toRows)
private def box26277_15_gram26_right : Option (Grid 12) := box26277_15_gram26_rightRows.map Grid.ofRows
private theorem box26277_15_gram26_right_eq : splitChild? row26277Orientation.signs box26277_15_gram26_run0 0 0 0 7 (92798969307619) true = box26277_15_gram26_right := by decide +kernel

private def box26277_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram26_left.bind (run row26277Orientation.signs 32 0x975397b1935093b891b898b793b790b7b387908797b597859075b5738573814387b198715341504187b084b0b3408430b13085b780b7b38797b5b17591656574b573817380735471537187b0b470764073407140))).map Grid.toRows)
private def box26277_15_gram27_run0 : Option (Grid 12) := box26277_15_gram27_run0Rows.map Grid.ofRows
private theorem box26277_15_gram27_run0_eq : (box26277_15_gram26_left.bind (run row26277Orientation.signs 32 0x975397b1935093b891b898b793b790b7b387908797b597859075b5738573814387b198715341504187b084b0b3408430b13085b780b7b38797b5b17591656574b573817380735471537187b0b470764073407140)) = box26277_15_gram27_run0 := by decide +kernel

private def box26277_15_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram27_run0.bind (run row26277Orientation.signs 10 0x975397b1935093b891b898b793b790b7b3879087))).map Grid.toRows)
private def box26277_15_gram27_run32 : Option (Grid 12) := box26277_15_gram27_run32Rows.map Grid.ofRows
private theorem box26277_15_gram27_run32_eq : (box26277_15_gram27_run0.bind (run row26277Orientation.signs 10 0x975397b1935093b891b898b793b790b7b3879087)) = box26277_15_gram27_run32 := by decide +kernel

private theorem box26277_15_gram27_run : box26277_15_gram26_left.bind (run row26277Orientation.signs 42 0x975397b1935093b891b898b793b790b7b387908797b597859075b5738573814387b198715341504187b084b0b3408430b13085b780b7b38797b5b17591656574b573817380735471537187b0b470764073407140) = box26277_15_gram27_run32 :=
  run_from_eq row26277Orientation.signs 32 10 0x975397b1935093b891b898b793b790b7b387908797b597859075b5738573814387b198715341504187b084b0b3408430b13085b780b7b38797b5b17591656574b573817380735471537187b0b470764073407140 box26277_15_gram27_run0_eq (box26277_15_gram27_run32_eq)

def box26277_15_gram27 : Tree 12 := .close 42 0x975397b1935093b891b898b793b790b7b387908797b597859075b5738573814387b198715341504187b084b0b3408430b13085b780b7b38797b5b17591656574b573817380735471537187b0b470764073407140
private theorem box26277_15_gram27_checked : box26277_15_gram27.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram26_left = true :=
  Tree.checkToFrom_close_eq box26277_15_gram27_run (by decide +kernel)

private def box26277_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram26_right.bind (run row26277Orientation.signs 32 0x8753538285b998b5987597b39873b573857382735273975387b1937132b0b13093b891b885b793b7b38797b59165657487b19871b541534187b0764097b5b17591656574817380736072764287b15471b541b4705470b2704270764073407140b130))).map Grid.toRows)
private def box26277_15_gram28_run0 : Option (Grid 12) := box26277_15_gram28_run0Rows.map Grid.ofRows
private theorem box26277_15_gram28_run0_eq : (box26277_15_gram26_right.bind (run row26277Orientation.signs 32 0x8753538285b998b5987597b39873b573857382735273975387b1937132b0b13093b891b885b793b7b38797b59165657487b19871b541534187b0764097b5b17591656574817380736072764287b15471b541b4705470b2704270764073407140b130)) = box26277_15_gram28_run0 := by decide +kernel

private def box26277_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram28_run0.bind (run row26277Orientation.signs 17 0x8753538285b998b5987597b39873b573857382735273975387b1937132b0b13093b8))).map Grid.toRows)
private def box26277_15_gram28_run32 : Option (Grid 12) := box26277_15_gram28_run32Rows.map Grid.ofRows
private theorem box26277_15_gram28_run32_eq : (box26277_15_gram28_run0.bind (run row26277Orientation.signs 17 0x8753538285b998b5987597b39873b573857382735273975387b1937132b0b13093b8)) = box26277_15_gram28_run32 := by decide +kernel

private theorem box26277_15_gram28_run : box26277_15_gram26_right.bind (run row26277Orientation.signs 49 0x8753538285b998b5987597b39873b573857382735273975387b1937132b0b13093b891b885b793b7b38797b59165657487b19871b541534187b0764097b5b17591656574817380736072764287b15471b541b4705470b2704270764073407140b130) = box26277_15_gram28_run32 :=
  run_from_eq row26277Orientation.signs 32 17 0x8753538285b998b5987597b39873b573857382735273975387b1937132b0b13093b891b885b793b7b38797b59165657487b19871b541534187b0764097b5b17591656574817380736072764287b15471b541b4705470b2704270764073407140b130 box26277_15_gram28_run0_eq (box26277_15_gram28_run32_eq)

def box26277_15_gram28 : Tree 12 := .close 49 0x8753538285b998b5987597b39873b573857382735273975387b1937132b0b13093b891b885b793b7b38797b59165657487b19871b541534187b0764097b5b17591656574817380736072764287b15471b541b4705470b2704270764073407140b130
private theorem box26277_15_gram28_checked : box26277_15_gram28.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box26277_15_gram28_run (by decide +kernel)

def box26277_15_gram26 : Tree 12 := .split 10 0x80b3b38787b080b3b38787b080b342b0b270b340 0 7 (92798969307619) box26277_15_gram27 box26277_15_gram28
private theorem box26277_15_gram26_checked : box26277_15_gram26.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram22_right = true :=
  Tree.checkToFrom_split_eq box26277_15_gram26_run box26277_15_gram26_left_eq box26277_15_gram26_right_eq box26277_15_gram27_checked box26277_15_gram28_checked

def box26277_15_gram22 : Tree 12 := .split 4 0xb175807373407140 0 11 (131421248284124) box26277_15_gram23 box26277_15_gram26
private theorem box26277_15_gram22_checked : box26277_15_gram22.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box26277_15_gram22_run box26277_15_gram22_left_eq box26277_15_gram22_right_eq box26277_15_gram23_checked box26277_15_gram26_checked

private def box26277_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram21_right.bind (run row26277Orientation.signs 32 0x938798a698b59875937597b3857397538753865396509350b53085b993b896a8b3879087b37590b4736497b380b39873975387b186b19371b4709450b14071406140b53093b891b8b3879087b375b1759075916590b480b38573817397537153b672703287b19871b470b27096503250b64065406340b1407140b53093b894b793b7b38797b5b375b1759175916590b47364b2735273817371536072703287b19871b4709650325065406340b1407140b53094b7b38797b5b375b175916590b47364527381736072703287b1b541b4709650325065406340b14071406310b17590b46574527371537053607253415041b47054703270764071407320))).map Grid.toRows)
private def box26277_15_gram29_run0 : Option (Grid 12) := box26277_15_gram29_run0Rows.map Grid.ofRows
private theorem box26277_15_gram29_run0_eq : (box26277_15_gram21_right.bind (run row26277Orientation.signs 32 0x938798a698b59875937597b3857397538753865396509350b53085b993b896a8b3879087b37590b4736497b380b39873975387b186b19371b4709450b14071406140b53093b891b8b3879087b375b1759075916590b480b38573817397537153b672703287b19871b470b27096503250b64065406340b1407140b53093b894b793b7b38797b5b375b1759175916590b47364b2735273817371536072703287b19871b4709650325065406340b1407140b53094b7b38797b5b375b175916590b47364527381736072703287b1b541b4709650325065406340b14071406310b17590b46574527371537053607253415041b47054703270764071407320)) = box26277_15_gram29_run0 := by decide +kernel

private def box26277_15_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram29_run0.bind (run row26277Orientation.signs 32 0x938798a698b59875937597b3857397538753865396509350b53085b993b896a8b3879087b37590b4736497b380b39873975387b186b19371b4709450b14071406140b53093b891b8b3879087b375b1759075916590b480b38573817397537153b672703287b19871b470b27096503250b64065406340b1407140b53093b894b793b7b38797b5b375b1759175916590b47364b2735273817371536072703287b19871b4709650325065406340b1407140b53094b7b38797b5b375b175))).map Grid.toRows)
private def box26277_15_gram29_run32 : Option (Grid 12) := box26277_15_gram29_run32Rows.map Grid.ofRows
private theorem box26277_15_gram29_run32_eq : (box26277_15_gram29_run0.bind (run row26277Orientation.signs 32 0x938798a698b59875937597b3857397538753865396509350b53085b993b896a8b3879087b37590b4736497b380b39873975387b186b19371b4709450b14071406140b53093b891b8b3879087b375b1759075916590b480b38573817397537153b672703287b19871b470b27096503250b64065406340b1407140b53093b894b793b7b38797b5b375b1759175916590b47364b2735273817371536072703287b19871b4709650325065406340b1407140b53094b7b38797b5b375b175)) = box26277_15_gram29_run32 := by decide +kernel

private def box26277_15_gram29_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram29_run32.bind (run row26277Orientation.signs 32 0x938798a698b59875937597b3857397538753865396509350b53085b993b896a8b3879087b37590b4736497b380b39873975387b186b19371b4709450b14071406140b53093b891b8b3879087b375b1759075916590b480b38573817397537153b672703287b19871b470b27096503250b64065406340b1407140b530))).map Grid.toRows)
private def box26277_15_gram29_run64 : Option (Grid 12) := box26277_15_gram29_run64Rows.map Grid.ofRows
private theorem box26277_15_gram29_run64_eq : (box26277_15_gram29_run32.bind (run row26277Orientation.signs 32 0x938798a698b59875937597b3857397538753865396509350b53085b993b896a8b3879087b37590b4736497b380b39873975387b186b19371b4709450b14071406140b53093b891b8b3879087b375b1759075916590b480b38573817397537153b672703287b19871b470b27096503250b64065406340b1407140b530)) = box26277_15_gram29_run64 := by decide +kernel

private def box26277_15_gram29_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_15_gram29_run64.bind (run row26277Orientation.signs 30 0x938798a698b59875937597b3857397538753865396509350b53085b993b896a8b3879087b37590b4736497b380b39873975387b186b19371b4709450))).map Grid.toRows)
private def box26277_15_gram29_run96 : Option (Grid 12) := box26277_15_gram29_run96Rows.map Grid.ofRows
private theorem box26277_15_gram29_run96_eq : (box26277_15_gram29_run64.bind (run row26277Orientation.signs 30 0x938798a698b59875937597b3857397538753865396509350b53085b993b896a8b3879087b37590b4736497b380b39873975387b186b19371b4709450)) = box26277_15_gram29_run96 := by decide +kernel

private theorem box26277_15_gram29_run : box26277_15_gram21_right.bind (run row26277Orientation.signs 126 0x938798a698b59875937597b3857397538753865396509350b53085b993b896a8b3879087b37590b4736497b380b39873975387b186b19371b4709450b14071406140b53093b891b8b3879087b375b1759075916590b480b38573817397537153b672703287b19871b470b27096503250b64065406340b1407140b53093b894b793b7b38797b5b375b1759175916590b47364b2735273817371536072703287b19871b4709650325065406340b1407140b53094b7b38797b5b375b175916590b47364527381736072703287b1b541b4709650325065406340b14071406310b17590b46574527371537053607253415041b47054703270764071407320) = box26277_15_gram29_run96 :=
  run_from_eq row26277Orientation.signs 32 94 0x938798a698b59875937597b3857397538753865396509350b53085b993b896a8b3879087b37590b4736497b380b39873975387b186b19371b4709450b14071406140b53093b891b8b3879087b375b1759075916590b480b38573817397537153b672703287b19871b470b27096503250b64065406340b1407140b53093b894b793b7b38797b5b375b1759175916590b47364b2735273817371536072703287b19871b4709650325065406340b1407140b53094b7b38797b5b375b175916590b47364527381736072703287b1b541b4709650325065406340b14071406310b17590b46574527371537053607253415041b47054703270764071407320 box26277_15_gram29_run0_eq (run_from_eq row26277Orientation.signs 32 62 0x938798a698b59875937597b3857397538753865396509350b53085b993b896a8b3879087b37590b4736497b380b39873975387b186b19371b4709450b14071406140b53093b891b8b3879087b375b1759075916590b480b38573817397537153b672703287b19871b470b27096503250b64065406340b1407140b53093b894b793b7b38797b5b375b1759175916590b47364b2735273817371536072703287b19871b4709650325065406340b1407140b53094b7b38797b5b375b175 box26277_15_gram29_run32_eq (run_from_eq row26277Orientation.signs 32 30 0x938798a698b59875937597b3857397538753865396509350b53085b993b896a8b3879087b37590b4736497b380b39873975387b186b19371b4709450b14071406140b53093b891b8b3879087b375b1759075916590b480b38573817397537153b672703287b19871b470b27096503250b64065406340b1407140b530 box26277_15_gram29_run64_eq (box26277_15_gram29_run96_eq)))

def box26277_15_gram29 : Tree 12 := .close 126 0x938798a698b59875937597b3857397538753865396509350b53085b993b896a8b3879087b37590b4736497b380b39873975387b186b19371b4709450b14071406140b53093b891b8b3879087b375b1759075916590b480b38573817397537153b672703287b19871b470b27096503250b64065406340b1407140b53093b894b793b7b38797b5b375b1759175916590b47364b2735273817371536072703287b19871b4709650325065406340b1407140b53094b7b38797b5b375b175916590b47364527381736072703287b1b541b4709650325065406340b14071406310b17590b46574527371537053607253415041b47054703270764071407320
private theorem box26277_15_gram29_checked : box26277_15_gram29.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box26277_15_gram29_run (by decide +kernel)

def box26277_15_gram21 : Tree 12 := .split 3 0xb54187b0b140 0 7 (105350909814690) box26277_15_gram22 box26277_15_gram29
private theorem box26277_15_gram21_checked : box26277_15_gram21.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram17_right = true :=
  Tree.checkToFrom_split_eq box26277_15_gram21_run box26277_15_gram21_left_eq box26277_15_gram21_right_eq box26277_15_gram22_checked box26277_15_gram29_checked

def box26277_15_gram17 : Tree 12 := .split 6 0x8073b6726072504154707640 0 11 (115765726411061) box26277_15_gram18 box26277_15_gram21
private theorem box26277_15_gram17_checked : box26277_15_gram17.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box26277_15_gram17_run box26277_15_gram17_left_eq box26277_15_gram17_right_eq box26277_15_gram18_checked box26277_15_gram21_checked

def box26277_15_gram7 : Tree 12 := .split 3 0xb130b273b340 0 7 (80247028800549) box26277_15_gram8 box26277_15_gram17
theorem box26277_15_gram7_checked : box26277_15_gram7.checkToFrom row26277Orientation.signs (fun _ => false) box26277_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box26277_15_gram7_run box26277_15_gram7_left_eq box26277_15_gram7_right_eq box26277_15_gram8_checked box26277_15_gram17_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
