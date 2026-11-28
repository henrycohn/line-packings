module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box07.Bounds

/-! # Gram checks for row 30312 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30312_7_gram14_run : box30312_7_gram13_left.bind (run row30312Orientation.signs 0 0x0) = box30312_7_gram13_left :=
  run_from_zero row30312Orientation.signs 0 box30312_7_gram13_left

private def box30312_7_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_7_gram13_left 0 0 5 11 (-67263995620297) false).map Grid.toRows)
private def box30312_7_gram14_left : Option (Grid 12) := box30312_7_gram14_leftRows.map Grid.ofRows
private theorem box30312_7_gram14_left_eq : splitChild? row30312Orientation.signs box30312_7_gram13_left 0 0 5 11 (-67263995620297) false = box30312_7_gram14_left := by decide +kernel

private def box30312_7_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_7_gram13_left 0 0 5 11 (-67263995620297) true).map Grid.toRows)
private def box30312_7_gram14_right : Option (Grid 12) := box30312_7_gram14_rightRows.map Grid.ofRows
private theorem box30312_7_gram14_right_eq : splitChild? row30312Orientation.signs box30312_7_gram13_left 0 0 5 11 (-67263995620297) true = box30312_7_gram14_right := by decide +kernel

private def box30312_7_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram14_left.bind (run row30312Orientation.signs 2 0xb1a5b195))).map Grid.toRows)
private def box30312_7_gram15_run0 : Option (Grid 12) := box30312_7_gram15_run0Rows.map Grid.ofRows
private theorem box30312_7_gram15_run0_eq : (box30312_7_gram14_left.bind (run row30312Orientation.signs 2 0xb1a5b195)) = box30312_7_gram15_run0 := by decide +kernel

private theorem box30312_7_gram15_run : box30312_7_gram14_left.bind (run row30312Orientation.signs 2 0xb1a5b195) = box30312_7_gram15_run0 :=
  box30312_7_gram15_run0_eq

private def box30312_7_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_7_gram15_run0 0 0 1 6 (8046993193680) false).map Grid.toRows)
private def box30312_7_gram15_left : Option (Grid 12) := box30312_7_gram15_leftRows.map Grid.ofRows
private theorem box30312_7_gram15_left_eq : splitChild? row30312Orientation.signs box30312_7_gram15_run0 0 0 1 6 (8046993193680) false = box30312_7_gram15_left := by decide +kernel

private def box30312_7_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_7_gram15_run0 0 0 1 6 (8046993193680) true).map Grid.toRows)
private def box30312_7_gram15_right : Option (Grid 12) := box30312_7_gram15_rightRows.map Grid.ofRows
private theorem box30312_7_gram15_right_eq : splitChild? row30312Orientation.signs box30312_7_gram15_run0 0 0 1 6 (8046993193680) true = box30312_7_gram15_right := by decide +kernel

private theorem box30312_7_gram16_run : box30312_7_gram15_left.bind (run row30312Orientation.signs 0 0x0) = box30312_7_gram15_left :=
  run_from_zero row30312Orientation.signs 0 box30312_7_gram15_left

private def box30312_7_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_7_gram15_left 0 0 5 6 (52528080495622) false).map Grid.toRows)
private def box30312_7_gram16_left : Option (Grid 12) := box30312_7_gram16_leftRows.map Grid.ofRows
private theorem box30312_7_gram16_left_eq : splitChild? row30312Orientation.signs box30312_7_gram15_left 0 0 5 6 (52528080495622) false = box30312_7_gram16_left := by decide +kernel

private def box30312_7_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_7_gram15_left 0 0 5 6 (52528080495622) true).map Grid.toRows)
private def box30312_7_gram16_right : Option (Grid 12) := box30312_7_gram16_rightRows.map Grid.ofRows
private theorem box30312_7_gram16_right_eq : splitChild? row30312Orientation.signs box30312_7_gram15_left 0 0 5 6 (52528080495622) true = box30312_7_gram16_right := by decide +kernel

private def box30312_7_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram16_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_7_gram17_run0 : Option (Grid 12) := box30312_7_gram17_run0Rows.map Grid.ofRows
private theorem box30312_7_gram17_run0_eq : (box30312_7_gram16_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_7_gram17_run0 := by decide +kernel

private theorem box30312_7_gram17_run : box30312_7_gram16_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_7_gram17_run0 :=
  box30312_7_gram17_run0_eq

def box30312_7_gram17 : Tree 12 := .close 1 0xa652
private theorem box30312_7_gram17_checked : box30312_7_gram17.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram16_left = true :=
  Tree.checkToFrom_close_eq box30312_7_gram17_run (by decide +kernel)

private def box30312_7_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram16_right.bind (run row30312Orientation.signs 7 0x82a686a9b372b2a996a1ba61a265))).map Grid.toRows)
private def box30312_7_gram18_run0 : Option (Grid 12) := box30312_7_gram18_run0Rows.map Grid.ofRows
private theorem box30312_7_gram18_run0_eq : (box30312_7_gram16_right.bind (run row30312Orientation.signs 7 0x82a686a9b372b2a996a1ba61a265)) = box30312_7_gram18_run0 := by decide +kernel

private theorem box30312_7_gram18_run : box30312_7_gram16_right.bind (run row30312Orientation.signs 7 0x82a686a9b372b2a996a1ba61a265) = box30312_7_gram18_run0 :=
  box30312_7_gram18_run0_eq

private def box30312_7_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_7_gram18_run0 0 0 5 11 (-90322692694056) false).map Grid.toRows)
private def box30312_7_gram18_left : Option (Grid 12) := box30312_7_gram18_leftRows.map Grid.ofRows
private theorem box30312_7_gram18_left_eq : splitChild? row30312Orientation.signs box30312_7_gram18_run0 0 0 5 11 (-90322692694056) false = box30312_7_gram18_left := by decide +kernel

private def box30312_7_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_7_gram18_run0 0 0 5 11 (-90322692694056) true).map Grid.toRows)
private def box30312_7_gram18_right : Option (Grid 12) := box30312_7_gram18_rightRows.map Grid.ofRows
private theorem box30312_7_gram18_right_eq : splitChild? row30312Orientation.signs box30312_7_gram18_run0 0 0 5 11 (-90322692694056) true = box30312_7_gram18_right := by decide +kernel

private def box30312_7_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram18_left.bind (run row30312Orientation.signs 32 0x91849872873282313120321082a9317672a5a9756372a7b176b1876198413120321082ba81bab8a931b7b27672a521a57195a9758194a7b176b1ba61312097b5a1b591b5b1a5b195))).map Grid.toRows)
private def box30312_7_gram19_run0 : Option (Grid 12) := box30312_7_gram19_run0Rows.map Grid.ofRows
private theorem box30312_7_gram19_run0_eq : (box30312_7_gram18_left.bind (run row30312Orientation.signs 32 0x91849872873282313120321082a9317672a5a9756372a7b176b1876198413120321082ba81bab8a931b7b27672a521a57195a9758194a7b176b1ba61312097b5a1b591b5b1a5b195)) = box30312_7_gram19_run0 := by decide +kernel

private def box30312_7_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram19_run0.bind (run row30312Orientation.signs 4 0x9184987287328231))).map Grid.toRows)
private def box30312_7_gram19_run32 : Option (Grid 12) := box30312_7_gram19_run32Rows.map Grid.ofRows
private theorem box30312_7_gram19_run32_eq : (box30312_7_gram19_run0.bind (run row30312Orientation.signs 4 0x9184987287328231)) = box30312_7_gram19_run32 := by decide +kernel

private theorem box30312_7_gram19_run : box30312_7_gram18_left.bind (run row30312Orientation.signs 36 0x91849872873282313120321082a9317672a5a9756372a7b176b1876198413120321082ba81bab8a931b7b27672a521a57195a9758194a7b176b1ba61312097b5a1b591b5b1a5b195) = box30312_7_gram19_run32 :=
  run_from_eq row30312Orientation.signs 32 4 0x91849872873282313120321082a9317672a5a9756372a7b176b1876198413120321082ba81bab8a931b7b27672a521a57195a9758194a7b176b1ba61312097b5a1b591b5b1a5b195 box30312_7_gram19_run0_eq (box30312_7_gram19_run32_eq)

def box30312_7_gram19 : Tree 12 := .close 36 0x91849872873282313120321082a9317672a5a9756372a7b176b1876198413120321082ba81bab8a931b7b27672a521a57195a9758194a7b176b1ba61312097b5a1b591b5b1a5b195
private theorem box30312_7_gram19_checked : box30312_7_gram19.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram18_left = true :=
  Tree.checkToFrom_close_eq box30312_7_gram19_run (by decide +kernel)

private def box30312_7_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram18_right.bind (run row30312Orientation.signs 1 0xb195))).map Grid.toRows)
private def box30312_7_gram20_run0 : Option (Grid 12) := box30312_7_gram20_run0Rows.map Grid.ofRows
private theorem box30312_7_gram20_run0_eq : (box30312_7_gram18_right.bind (run row30312Orientation.signs 1 0xb195)) = box30312_7_gram20_run0 := by decide +kernel

private theorem box30312_7_gram20_run : box30312_7_gram18_right.bind (run row30312Orientation.signs 1 0xb195) = box30312_7_gram20_run0 :=
  box30312_7_gram20_run0_eq

private def box30312_7_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_7_gram20_run0 0 0 1 6 (-11048761217713) false).map Grid.toRows)
private def box30312_7_gram20_left : Option (Grid 12) := box30312_7_gram20_leftRows.map Grid.ofRows
private theorem box30312_7_gram20_left_eq : splitChild? row30312Orientation.signs box30312_7_gram20_run0 0 0 1 6 (-11048761217713) false = box30312_7_gram20_left := by decide +kernel

private def box30312_7_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_7_gram20_run0 0 0 1 6 (-11048761217713) true).map Grid.toRows)
private def box30312_7_gram20_right : Option (Grid 12) := box30312_7_gram20_rightRows.map Grid.ofRows
private theorem box30312_7_gram20_right_eq : splitChild? row30312Orientation.signs box30312_7_gram20_run0 0 0 1 6 (-11048761217713) true = box30312_7_gram20_right := by decide +kernel

private def box30312_7_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram20_left.bind (run row30312Orientation.signs 10 0xb372b265b2a9a9758194ba619175b1657165a761))).map Grid.toRows)
private def box30312_7_gram21_run0 : Option (Grid 12) := box30312_7_gram21_run0Rows.map Grid.ofRows
private theorem box30312_7_gram21_run0_eq : (box30312_7_gram20_left.bind (run row30312Orientation.signs 10 0xb372b265b2a9a9758194ba619175b1657165a761)) = box30312_7_gram21_run0 := by decide +kernel

private theorem box30312_7_gram21_run : box30312_7_gram20_left.bind (run row30312Orientation.signs 10 0xb372b265b2a9a9758194ba619175b1657165a761) = box30312_7_gram21_run0 :=
  box30312_7_gram21_run0_eq

private def box30312_7_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_7_gram21_run0 0 0 5 6 (66969251276777) false).map Grid.toRows)
private def box30312_7_gram21_left : Option (Grid 12) := box30312_7_gram21_leftRows.map Grid.ofRows
private theorem box30312_7_gram21_left_eq : splitChild? row30312Orientation.signs box30312_7_gram21_run0 0 0 5 6 (66969251276777) false = box30312_7_gram21_left := by decide +kernel

private def box30312_7_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_7_gram21_run0 0 0 5 6 (66969251276777) true).map Grid.toRows)
private def box30312_7_gram21_right : Option (Grid 12) := box30312_7_gram21_rightRows.map Grid.ofRows
private theorem box30312_7_gram21_right_eq : splitChild? row30312Orientation.signs box30312_7_gram21_run0 0 0 5 6 (66969251276777) true = box30312_7_gram21_right := by decide +kernel

private def box30312_7_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram21_left.bind (run row30312Orientation.signs 4 0xa2b6b26565a2a265))).map Grid.toRows)
private def box30312_7_gram22_run0 : Option (Grid 12) := box30312_7_gram22_run0Rows.map Grid.ofRows
private theorem box30312_7_gram22_run0_eq : (box30312_7_gram21_left.bind (run row30312Orientation.signs 4 0xa2b6b26565a2a265)) = box30312_7_gram22_run0 := by decide +kernel

private theorem box30312_7_gram22_run : box30312_7_gram21_left.bind (run row30312Orientation.signs 4 0xa2b6b26565a2a265) = box30312_7_gram22_run0 :=
  box30312_7_gram22_run0_eq

def box30312_7_gram22 : Tree 12 := .close 4 0xa2b6b26565a2a265
private theorem box30312_7_gram22_checked : box30312_7_gram22.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram21_left = true :=
  Tree.checkToFrom_close_eq box30312_7_gram22_run (by decide +kernel)

private def box30312_7_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram21_right.bind (run row30312Orientation.signs 32 0x98329841321082ba81bab8a931768194b873b372937263728732876198418231321082ba81bab8a982a9b27631768194637276b1ba61975198413120321081bab8a931b772a5a9759175a765b265b165a16571652165))).map Grid.toRows)
private def box30312_7_gram23_run0 : Option (Grid 12) := box30312_7_gram23_run0Rows.map Grid.ofRows
private theorem box30312_7_gram23_run0_eq : (box30312_7_gram21_right.bind (run row30312Orientation.signs 32 0x98329841321082ba81bab8a931768194b873b372937263728732876198418231321082ba81bab8a982a9b27631768194637276b1ba61975198413120321081bab8a931b772a5a9759175a765b265b165a16571652165)) = box30312_7_gram23_run0 := by decide +kernel

private def box30312_7_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram23_run0.bind (run row30312Orientation.signs 11 0x98329841321082ba81bab8a931768194b873b3729372))).map Grid.toRows)
private def box30312_7_gram23_run32 : Option (Grid 12) := box30312_7_gram23_run32Rows.map Grid.ofRows
private theorem box30312_7_gram23_run32_eq : (box30312_7_gram23_run0.bind (run row30312Orientation.signs 11 0x98329841321082ba81bab8a931768194b873b3729372)) = box30312_7_gram23_run32 := by decide +kernel

private theorem box30312_7_gram23_run : box30312_7_gram21_right.bind (run row30312Orientation.signs 43 0x98329841321082ba81bab8a931768194b873b372937263728732876198418231321082ba81bab8a982a9b27631768194637276b1ba61975198413120321081bab8a931b772a5a9759175a765b265b165a16571652165) = box30312_7_gram23_run32 :=
  run_from_eq row30312Orientation.signs 32 11 0x98329841321082ba81bab8a931768194b873b372937263728732876198418231321082ba81bab8a982a9b27631768194637276b1ba61975198413120321081bab8a931b772a5a9759175a765b265b165a16571652165 box30312_7_gram23_run0_eq (box30312_7_gram23_run32_eq)

def box30312_7_gram23 : Tree 12 := .close 43 0x98329841321082ba81bab8a931768194b873b372937263728732876198418231321082ba81bab8a982a9b27631768194637276b1ba61975198413120321081bab8a931b772a5a9759175a765b265b165a16571652165
private theorem box30312_7_gram23_checked : box30312_7_gram23.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram21_right = true :=
  Tree.checkToFrom_close_eq box30312_7_gram23_run (by decide +kernel)

def box30312_7_gram21 : Tree 12 := .split 10 0xb372b265b2a9a9758194ba619175b1657165a761 5 6 (66969251276777) box30312_7_gram22 box30312_7_gram23
private theorem box30312_7_gram21_checked : box30312_7_gram21.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram20_left = true :=
  Tree.checkToFrom_split_eq box30312_7_gram21_run box30312_7_gram21_left_eq box30312_7_gram21_right_eq box30312_7_gram22_checked box30312_7_gram23_checked

private def box30312_7_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram20_right.bind (run row30312Orientation.signs 2 0x3270ba61))).map Grid.toRows)
private def box30312_7_gram24_run0 : Option (Grid 12) := box30312_7_gram24_run0Rows.map Grid.ofRows
private theorem box30312_7_gram24_run0_eq : (box30312_7_gram20_right.bind (run row30312Orientation.signs 2 0x3270ba61)) = box30312_7_gram24_run0 := by decide +kernel

private theorem box30312_7_gram24_run : box30312_7_gram20_right.bind (run row30312Orientation.signs 2 0x3270ba61) = box30312_7_gram24_run0 :=
  box30312_7_gram24_run0_eq

private def box30312_7_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_7_gram24_run0 0 0 5 6 (66969251276777) false).map Grid.toRows)
private def box30312_7_gram24_left : Option (Grid 12) := box30312_7_gram24_leftRows.map Grid.ofRows
private theorem box30312_7_gram24_left_eq : splitChild? row30312Orientation.signs box30312_7_gram24_run0 0 0 5 6 (66969251276777) false = box30312_7_gram24_left := by decide +kernel

private def box30312_7_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_7_gram24_run0 0 0 5 6 (66969251276777) true).map Grid.toRows)
private def box30312_7_gram24_right : Option (Grid 12) := box30312_7_gram24_rightRows.map Grid.ofRows
private theorem box30312_7_gram24_right_eq : splitChild? row30312Orientation.signs box30312_7_gram24_run0 0 0 5 6 (66969251276777) true = box30312_7_gram24_right := by decide +kernel

private def box30312_7_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram24_left.bind (run row30312Orientation.signs 9 0xb2a6b265a26565a2ba62b5a6b2a6b265a265))).map Grid.toRows)
private def box30312_7_gram25_run0 : Option (Grid 12) := box30312_7_gram25_run0Rows.map Grid.ofRows
private theorem box30312_7_gram25_run0_eq : (box30312_7_gram24_left.bind (run row30312Orientation.signs 9 0xb2a6b265a26565a2ba62b5a6b2a6b265a265)) = box30312_7_gram25_run0 := by decide +kernel

private theorem box30312_7_gram25_run : box30312_7_gram24_left.bind (run row30312Orientation.signs 9 0xb2a6b265a26565a2ba62b5a6b2a6b265a265) = box30312_7_gram25_run0 :=
  box30312_7_gram25_run0_eq

def box30312_7_gram25 : Tree 12 := .close 9 0xb2a6b265a26565a2ba62b5a6b2a6b265a265
private theorem box30312_7_gram25_checked : box30312_7_gram25.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram24_left = true :=
  Tree.checkToFrom_close_eq box30312_7_gram25_run (by decide +kernel)

private def box30312_7_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram24_right.bind (run row30312Orientation.signs 32 0x9184983282ba81bab853b3729372b861936186313120321085ba81bab8a9537631768194637285b198413120321096ba81bab8a993b7b276317698a48194637276b1a491ba61312072a5a9759175a765b165a16571652165))).map Grid.toRows)
private def box30312_7_gram26_run0 : Option (Grid 12) := box30312_7_gram26_run0Rows.map Grid.ofRows
private theorem box30312_7_gram26_run0_eq : (box30312_7_gram24_right.bind (run row30312Orientation.signs 32 0x9184983282ba81bab853b3729372b861936186313120321085ba81bab8a9537631768194637285b198413120321096ba81bab8a993b7b276317698a48194637276b1a491ba61312072a5a9759175a765b165a16571652165)) = box30312_7_gram26_run0 := by decide +kernel

private def box30312_7_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram26_run0.bind (run row30312Orientation.signs 12 0x9184983282ba81bab853b3729372b8619361863131203210))).map Grid.toRows)
private def box30312_7_gram26_run32 : Option (Grid 12) := box30312_7_gram26_run32Rows.map Grid.ofRows
private theorem box30312_7_gram26_run32_eq : (box30312_7_gram26_run0.bind (run row30312Orientation.signs 12 0x9184983282ba81bab853b3729372b8619361863131203210)) = box30312_7_gram26_run32 := by decide +kernel

private theorem box30312_7_gram26_run : box30312_7_gram24_right.bind (run row30312Orientation.signs 44 0x9184983282ba81bab853b3729372b861936186313120321085ba81bab8a9537631768194637285b198413120321096ba81bab8a993b7b276317698a48194637276b1a491ba61312072a5a9759175a765b165a16571652165) = box30312_7_gram26_run32 :=
  run_from_eq row30312Orientation.signs 32 12 0x9184983282ba81bab853b3729372b861936186313120321085ba81bab8a9537631768194637285b198413120321096ba81bab8a993b7b276317698a48194637276b1a491ba61312072a5a9759175a765b165a16571652165 box30312_7_gram26_run0_eq (box30312_7_gram26_run32_eq)

def box30312_7_gram26 : Tree 12 := .close 44 0x9184983282ba81bab853b3729372b861936186313120321085ba81bab8a9537631768194637285b198413120321096ba81bab8a993b7b276317698a48194637276b1a491ba61312072a5a9759175a765b165a16571652165
private theorem box30312_7_gram26_checked : box30312_7_gram26.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram24_right = true :=
  Tree.checkToFrom_close_eq box30312_7_gram26_run (by decide +kernel)

def box30312_7_gram24 : Tree 12 := .split 2 0x3270ba61 5 6 (66969251276777) box30312_7_gram25 box30312_7_gram26
private theorem box30312_7_gram24_checked : box30312_7_gram24.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram20_right = true :=
  Tree.checkToFrom_split_eq box30312_7_gram24_run box30312_7_gram24_left_eq box30312_7_gram24_right_eq box30312_7_gram25_checked box30312_7_gram26_checked

def box30312_7_gram20 : Tree 12 := .split 1 0xb195 1 6 (-11048761217713) box30312_7_gram21 box30312_7_gram24
private theorem box30312_7_gram20_checked : box30312_7_gram20.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram18_right = true :=
  Tree.checkToFrom_split_eq box30312_7_gram20_run box30312_7_gram20_left_eq box30312_7_gram20_right_eq box30312_7_gram21_checked box30312_7_gram24_checked

def box30312_7_gram18 : Tree 12 := .split 7 0x82a686a9b372b2a996a1ba61a265 5 11 (-90322692694056) box30312_7_gram19 box30312_7_gram20
private theorem box30312_7_gram18_checked : box30312_7_gram18.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram16_right = true :=
  Tree.checkToFrom_split_eq box30312_7_gram18_run box30312_7_gram18_left_eq box30312_7_gram18_right_eq box30312_7_gram19_checked box30312_7_gram20_checked

def box30312_7_gram16 : Tree 12 := .split 0 0x0 5 6 (52528080495622) box30312_7_gram17 box30312_7_gram18
private theorem box30312_7_gram16_checked : box30312_7_gram16.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram15_left = true :=
  Tree.checkToFrom_split_eq box30312_7_gram16_run box30312_7_gram16_left_eq box30312_7_gram16_right_eq box30312_7_gram17_checked box30312_7_gram18_checked

private def box30312_7_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram15_right.bind (run row30312Orientation.signs 12 0x42a982a6b372327086a9b4a9b2a9a975a265ba61a7619651))).map Grid.toRows)
private def box30312_7_gram27_run0 : Option (Grid 12) := box30312_7_gram27_run0Rows.map Grid.ofRows
private theorem box30312_7_gram27_run0_eq : (box30312_7_gram15_right.bind (run row30312Orientation.signs 12 0x42a982a6b372327086a9b4a9b2a9a975a265ba61a7619651)) = box30312_7_gram27_run0 := by decide +kernel

private theorem box30312_7_gram27_run : box30312_7_gram15_right.bind (run row30312Orientation.signs 12 0x42a982a6b372327086a9b4a9b2a9a975a265ba61a7619651) = box30312_7_gram27_run0 :=
  box30312_7_gram27_run0_eq

private def box30312_7_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_7_gram27_run0 0 0 5 11 (-90322692694056) false).map Grid.toRows)
private def box30312_7_gram27_left : Option (Grid 12) := box30312_7_gram27_leftRows.map Grid.ofRows
private theorem box30312_7_gram27_left_eq : splitChild? row30312Orientation.signs box30312_7_gram27_run0 0 0 5 11 (-90322692694056) false = box30312_7_gram27_left := by decide +kernel

private def box30312_7_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_7_gram27_run0 0 0 5 11 (-90322692694056) true).map Grid.toRows)
private def box30312_7_gram27_right : Option (Grid 12) := box30312_7_gram27_rightRows.map Grid.ofRows
private theorem box30312_7_gram27_right_eq : splitChild? row30312Orientation.signs box30312_7_gram27_run0 0 0 5 11 (-90322692694056) true = box30312_7_gram27_right := by decide +kernel

private def box30312_7_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram27_left.bind (run row30312Orientation.signs 32 0x31a8a39898a48194a3849184a39243929872937293428732a4b1427182313120321042bab4a982a943a8a498317672a5a97581947492a39293726372a7b176b1a4b142519841321082ba42ba81ba74b9b8a9b4a931b7b27672a57195a9758194a7b176b14271ba61312054b993b721a697b5a1b591b5b1a5b195))).map Grid.toRows)
private def box30312_7_gram28_run0 : Option (Grid 12) := box30312_7_gram28_run0Rows.map Grid.ofRows
private theorem box30312_7_gram28_run0_eq : (box30312_7_gram27_left.bind (run row30312Orientation.signs 32 0x31a8a39898a48194a3849184a39243929872937293428732a4b1427182313120321042bab4a982a943a8a498317672a5a97581947492a39293726372a7b176b1a4b142519841321082ba42ba81ba74b9b8a9b4a931b7b27672a57195a9758194a7b176b14271ba61312054b993b721a697b5a1b591b5b1a5b195)) = box30312_7_gram28_run0 := by decide +kernel

private def box30312_7_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram28_run0.bind (run row30312Orientation.signs 29 0x31a8a39898a48194a3849184a39243929872937293428732a4b1427182313120321042bab4a982a943a8a498317672a5a97581947492a3929372))).map Grid.toRows)
private def box30312_7_gram28_run32 : Option (Grid 12) := box30312_7_gram28_run32Rows.map Grid.ofRows
private theorem box30312_7_gram28_run32_eq : (box30312_7_gram28_run0.bind (run row30312Orientation.signs 29 0x31a8a39898a48194a3849184a39243929872937293428732a4b1427182313120321042bab4a982a943a8a498317672a5a97581947492a3929372)) = box30312_7_gram28_run32 := by decide +kernel

private theorem box30312_7_gram28_run : box30312_7_gram27_left.bind (run row30312Orientation.signs 61 0x31a8a39898a48194a3849184a39243929872937293428732a4b1427182313120321042bab4a982a943a8a498317672a5a97581947492a39293726372a7b176b1a4b142519841321082ba42ba81ba74b9b8a9b4a931b7b27672a57195a9758194a7b176b14271ba61312054b993b721a697b5a1b591b5b1a5b195) = box30312_7_gram28_run32 :=
  run_from_eq row30312Orientation.signs 32 29 0x31a8a39898a48194a3849184a39243929872937293428732a4b1427182313120321042bab4a982a943a8a498317672a5a97581947492a39293726372a7b176b1a4b142519841321082ba42ba81ba74b9b8a9b4a931b7b27672a57195a9758194a7b176b14271ba61312054b993b721a697b5a1b591b5b1a5b195 box30312_7_gram28_run0_eq (box30312_7_gram28_run32_eq)

def box30312_7_gram28 : Tree 12 := .close 61 0x31a8a39898a48194a3849184a39243929872937293428732a4b1427182313120321042bab4a982a943a8a498317672a5a97581947492a39293726372a7b176b1a4b142519841321082ba42ba81ba74b9b8a9b4a931b7b27672a57195a9758194a7b176b14271ba61312054b993b721a697b5a1b591b5b1a5b195
private theorem box30312_7_gram28_checked : box30312_7_gram28.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram27_left = true :=
  Tree.checkToFrom_close_eq box30312_7_gram28_run (by decide +kernel)

private def box30312_7_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram27_right.bind (run row30312Orientation.signs 2 0x74b997b5))).map Grid.toRows)
private def box30312_7_gram29_run0 : Option (Grid 12) := box30312_7_gram29_run0Rows.map Grid.ofRows
private theorem box30312_7_gram29_run0_eq : (box30312_7_gram27_right.bind (run row30312Orientation.signs 2 0x74b997b5)) = box30312_7_gram29_run0 := by decide +kernel

private theorem box30312_7_gram29_run : box30312_7_gram27_right.bind (run row30312Orientation.signs 2 0x74b997b5) = box30312_7_gram29_run0 :=
  box30312_7_gram29_run0_eq

private def box30312_7_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_7_gram29_run0 0 0 5 6 (60807252561257) false).map Grid.toRows)
private def box30312_7_gram29_left : Option (Grid 12) := box30312_7_gram29_leftRows.map Grid.ofRows
private theorem box30312_7_gram29_left_eq : splitChild? row30312Orientation.signs box30312_7_gram29_run0 0 0 5 6 (60807252561257) false = box30312_7_gram29_left := by decide +kernel

private def box30312_7_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_7_gram29_run0 0 0 5 6 (60807252561257) true).map Grid.toRows)
private def box30312_7_gram29_right : Option (Grid 12) := box30312_7_gram29_rightRows.map Grid.ofRows
private theorem box30312_7_gram29_right_eq : splitChild? row30312Orientation.signs box30312_7_gram29_run0 0 0 5 6 (60807252561257) true = box30312_7_gram29_right := by decide +kernel

private def box30312_7_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram29_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_7_gram30_run0 : Option (Grid 12) := box30312_7_gram30_run0Rows.map Grid.ofRows
private theorem box30312_7_gram30_run0_eq : (box30312_7_gram29_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_7_gram30_run0 := by decide +kernel

private theorem box30312_7_gram30_run : box30312_7_gram29_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_7_gram30_run0 :=
  box30312_7_gram30_run0_eq

def box30312_7_gram30 : Tree 12 := .close 1 0xa652
private theorem box30312_7_gram30_checked : box30312_7_gram30.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram29_left = true :=
  Tree.checkToFrom_close_eq box30312_7_gram30_run (by decide +kernel)

private def box30312_7_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram29_right.bind (run row30312Orientation.signs 18 0x32703120749270324271327093b774924271702172a5a765a265b165a165716521656152))).map Grid.toRows)
private def box30312_7_gram31_run0 : Option (Grid 12) := box30312_7_gram31_run0Rows.map Grid.ofRows
private theorem box30312_7_gram31_run0_eq : (box30312_7_gram29_right.bind (run row30312Orientation.signs 18 0x32703120749270324271327093b774924271702172a5a765a265b165a165716521656152)) = box30312_7_gram31_run0 := by decide +kernel

private theorem box30312_7_gram31_run : box30312_7_gram29_right.bind (run row30312Orientation.signs 18 0x32703120749270324271327093b774924271702172a5a765a265b165a165716521656152) = box30312_7_gram31_run0 :=
  box30312_7_gram31_run0_eq

private def box30312_7_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_7_gram31_run0 0 0 1 6 (23783865275723) false).map Grid.toRows)
private def box30312_7_gram31_left : Option (Grid 12) := box30312_7_gram31_leftRows.map Grid.ofRows
private theorem box30312_7_gram31_left_eq : splitChild? row30312Orientation.signs box30312_7_gram31_run0 0 0 1 6 (23783865275723) false = box30312_7_gram31_left := by decide +kernel

private def box30312_7_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_7_gram31_run0 0 0 1 6 (23783865275723) true).map Grid.toRows)
private def box30312_7_gram31_right : Option (Grid 12) := box30312_7_gram31_rightRows.map Grid.ofRows
private theorem box30312_7_gram31_right_eq : splitChild? row30312Orientation.signs box30312_7_gram31_run0 0 0 1 6 (23783865275723) true = box30312_7_gram31_right := by decide +kernel

private def box30312_7_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram31_left.bind (run row30312Orientation.signs 32 0xa9839843a3924392937298429742934274324271321082a943a8a384a4838243a4927492a3924392937231729842743242713120321043a882a6a4927492a3927432427186313120321043a8a492a3929372637231729342743242713120321043a8a492a39293723172743242713120321082a943a8a4927492a39293723172427131203210317672a5a97581947492637276b14271a76131203210317672a59175a1657165637276b1a761))).map Grid.toRows)
private def box30312_7_gram32_run0 : Option (Grid 12) := box30312_7_gram32_run0Rows.map Grid.ofRows
private theorem box30312_7_gram32_run0_eq : (box30312_7_gram31_left.bind (run row30312Orientation.signs 32 0xa9839843a3924392937298429742934274324271321082a943a8a384a4838243a4927492a3924392937231729842743242713120321043a882a6a4927492a3927432427186313120321043a8a492a3929372637231729342743242713120321043a8a492a39293723172743242713120321082a943a8a4927492a39293723172427131203210317672a5a97581947492637276b14271a76131203210317672a59175a1657165637276b1a761)) = box30312_7_gram32_run0 := by decide +kernel

private def box30312_7_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram32_run0.bind (run row30312Orientation.signs 32 0xa9839843a3924392937298429742934274324271321082a943a8a384a4838243a4927492a3924392937231729842743242713120321043a882a6a4927492a3927432427186313120321043a8a492a3929372637231729342743242713120321043a8a492a392937231727432))).map Grid.toRows)
private def box30312_7_gram32_run32 : Option (Grid 12) := box30312_7_gram32_run32Rows.map Grid.ofRows
private theorem box30312_7_gram32_run32_eq : (box30312_7_gram32_run0.bind (run row30312Orientation.signs 32 0xa9839843a3924392937298429742934274324271321082a943a8a384a4838243a4927492a3924392937231729842743242713120321043a882a6a4927492a3927432427186313120321043a8a492a3929372637231729342743242713120321043a8a492a392937231727432)) = box30312_7_gram32_run32 := by decide +kernel

private def box30312_7_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram32_run32.bind (run row30312Orientation.signs 22 0xa9839843a3924392937298429742934274324271321082a943a8a384a4838243a4927492a392439293723172))).map Grid.toRows)
private def box30312_7_gram32_run64 : Option (Grid 12) := box30312_7_gram32_run64Rows.map Grid.ofRows
private theorem box30312_7_gram32_run64_eq : (box30312_7_gram32_run32.bind (run row30312Orientation.signs 22 0xa9839843a3924392937298429742934274324271321082a943a8a384a4838243a4927492a392439293723172)) = box30312_7_gram32_run64 := by decide +kernel

private theorem box30312_7_gram32_run : box30312_7_gram31_left.bind (run row30312Orientation.signs 86 0xa9839843a3924392937298429742934274324271321082a943a8a384a4838243a4927492a3924392937231729842743242713120321043a882a6a4927492a3927432427186313120321043a8a492a3929372637231729342743242713120321043a8a492a39293723172743242713120321082a943a8a4927492a39293723172427131203210317672a5a97581947492637276b14271a76131203210317672a59175a1657165637276b1a761) = box30312_7_gram32_run64 :=
  run_from_eq row30312Orientation.signs 32 54 0xa9839843a3924392937298429742934274324271321082a943a8a384a4838243a4927492a3924392937231729842743242713120321043a882a6a4927492a3927432427186313120321043a8a492a3929372637231729342743242713120321043a8a492a39293723172743242713120321082a943a8a4927492a39293723172427131203210317672a5a97581947492637276b14271a76131203210317672a59175a1657165637276b1a761 box30312_7_gram32_run0_eq (run_from_eq row30312Orientation.signs 32 22 0xa9839843a3924392937298429742934274324271321082a943a8a384a4838243a4927492a3924392937231729842743242713120321043a882a6a4927492a3927432427186313120321043a8a492a3929372637231729342743242713120321043a8a492a392937231727432 box30312_7_gram32_run32_eq (box30312_7_gram32_run64_eq))

def box30312_7_gram32 : Tree 12 := .close 86 0xa9839843a3924392937298429742934274324271321082a943a8a384a4838243a4927492a3924392937231729842743242713120321043a882a6a4927492a3927432427186313120321043a8a492a3929372637231729342743242713120321043a8a492a39293723172743242713120321082a943a8a4927492a39293723172427131203210317672a5a97581947492637276b14271a76131203210317672a59175a1657165637276b1a761
private theorem box30312_7_gram32_checked : box30312_7_gram32.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram31_left = true :=
  Tree.checkToFrom_close_eq box30312_7_gram32_run (by decide +kernel)

private def box30312_7_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram31_right.bind (run row30312Orientation.signs 32 0x9372974293427432427174313120321043a8a3843184a483a4927492a39243929372743242713120321081bab8a943a8a39293723172934274323120321043a898a4a4927492a39293723172427131203210a498317674926372427131203210317672a5a975637276b1ba61a76172a5b165a1652165a761))).map Grid.toRows)
private def box30312_7_gram33_run0 : Option (Grid 12) := box30312_7_gram33_run0Rows.map Grid.ofRows
private theorem box30312_7_gram33_run0_eq : (box30312_7_gram31_right.bind (run row30312Orientation.signs 32 0x9372974293427432427174313120321043a8a3843184a483a4927492a39243929372743242713120321081bab8a943a8a39293723172934274323120321043a898a4a4927492a39293723172427131203210a498317674926372427131203210317672a5a975637276b1ba61a76172a5b165a1652165a761)) = box30312_7_gram33_run0 := by decide +kernel

private def box30312_7_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram33_run0.bind (run row30312Orientation.signs 28 0x9372974293427432427174313120321043a8a3843184a483a4927492a39243929372743242713120321081bab8a943a8a392937231729342))).map Grid.toRows)
private def box30312_7_gram33_run32 : Option (Grid 12) := box30312_7_gram33_run32Rows.map Grid.ofRows
private theorem box30312_7_gram33_run32_eq : (box30312_7_gram33_run0.bind (run row30312Orientation.signs 28 0x9372974293427432427174313120321043a8a3843184a483a4927492a39243929372743242713120321081bab8a943a8a392937231729342)) = box30312_7_gram33_run32 := by decide +kernel

private theorem box30312_7_gram33_run : box30312_7_gram31_right.bind (run row30312Orientation.signs 60 0x9372974293427432427174313120321043a8a3843184a483a4927492a39243929372743242713120321081bab8a943a8a39293723172934274323120321043a898a4a4927492a39293723172427131203210a498317674926372427131203210317672a5a975637276b1ba61a76172a5b165a1652165a761) = box30312_7_gram33_run32 :=
  run_from_eq row30312Orientation.signs 32 28 0x9372974293427432427174313120321043a8a3843184a483a4927492a39243929372743242713120321081bab8a943a8a39293723172934274323120321043a898a4a4927492a39293723172427131203210a498317674926372427131203210317672a5a975637276b1ba61a76172a5b165a1652165a761 box30312_7_gram33_run0_eq (box30312_7_gram33_run32_eq)

def box30312_7_gram33 : Tree 12 := .close 60 0x9372974293427432427174313120321043a8a3843184a483a4927492a39243929372743242713120321081bab8a943a8a39293723172934274323120321043a898a4a4927492a39293723172427131203210a498317674926372427131203210317672a5a975637276b1ba61a76172a5b165a1652165a761
private theorem box30312_7_gram33_checked : box30312_7_gram33.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram31_right = true :=
  Tree.checkToFrom_close_eq box30312_7_gram33_run (by decide +kernel)

def box30312_7_gram31 : Tree 12 := .split 18 0x32703120749270324271327093b774924271702172a5a765a265b165a165716521656152 1 6 (23783865275723) box30312_7_gram32 box30312_7_gram33
private theorem box30312_7_gram31_checked : box30312_7_gram31.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box30312_7_gram31_run box30312_7_gram31_left_eq box30312_7_gram31_right_eq box30312_7_gram32_checked box30312_7_gram33_checked

def box30312_7_gram29 : Tree 12 := .split 2 0x74b997b5 5 6 (60807252561257) box30312_7_gram30 box30312_7_gram31
private theorem box30312_7_gram29_checked : box30312_7_gram29.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram27_right = true :=
  Tree.checkToFrom_split_eq box30312_7_gram29_run box30312_7_gram29_left_eq box30312_7_gram29_right_eq box30312_7_gram30_checked box30312_7_gram31_checked

def box30312_7_gram27 : Tree 12 := .split 12 0x42a982a6b372327086a9b4a9b2a9a975a265ba61a7619651 5 11 (-90322692694056) box30312_7_gram28 box30312_7_gram29
private theorem box30312_7_gram27_checked : box30312_7_gram27.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram15_right = true :=
  Tree.checkToFrom_split_eq box30312_7_gram27_run box30312_7_gram27_left_eq box30312_7_gram27_right_eq box30312_7_gram28_checked box30312_7_gram29_checked

def box30312_7_gram15 : Tree 12 := .split 2 0xb1a5b195 1 6 (8046993193680) box30312_7_gram16 box30312_7_gram27
private theorem box30312_7_gram15_checked : box30312_7_gram15.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram14_left = true :=
  Tree.checkToFrom_split_eq box30312_7_gram15_run box30312_7_gram15_left_eq box30312_7_gram15_right_eq box30312_7_gram16_checked box30312_7_gram27_checked

private def box30312_7_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_7_gram14_right.bind (run row30312Orientation.signs 20 0x65b265b996b7b297b27697b596b576b572a5967265b7b59797b576b576a1b597a7b597b5b59797b5))).map Grid.toRows)
private def box30312_7_gram34_run0 : Option (Grid 12) := box30312_7_gram34_run0Rows.map Grid.ofRows
private theorem box30312_7_gram34_run0_eq : (box30312_7_gram14_right.bind (run row30312Orientation.signs 20 0x65b265b996b7b297b27697b596b576b572a5967265b7b59797b576b576a1b597a7b597b5b59797b5)) = box30312_7_gram34_run0 := by decide +kernel

private theorem box30312_7_gram34_run : box30312_7_gram14_right.bind (run row30312Orientation.signs 20 0x65b265b996b7b297b27697b596b576b572a5967265b7b59797b576b576a1b597a7b597b5b59797b5) = box30312_7_gram34_run0 :=
  box30312_7_gram34_run0_eq

def box30312_7_gram34 : Tree 12 := .close 20 0x65b265b996b7b297b27697b596b576b572a5967265b7b59797b576b576a1b597a7b597b5b59797b5
private theorem box30312_7_gram34_checked : box30312_7_gram34.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram14_right = true :=
  Tree.checkToFrom_close_eq box30312_7_gram34_run (by decide +kernel)

def box30312_7_gram14 : Tree 12 := .split 0 0x0 5 11 (-67263995620297) box30312_7_gram15 box30312_7_gram34
theorem box30312_7_gram14_checked : box30312_7_gram14.checkToFrom row30312Orientation.signs (fun _ => false) box30312_7_gram13_left = true :=
  Tree.checkToFrom_split_eq box30312_7_gram14_run box30312_7_gram14_left_eq box30312_7_gram14_right_eq box30312_7_gram15_checked box30312_7_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
