module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30312Box06.Bounds

/-! # Gram checks for row 30312 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30312_6_gram14_run : box30312_6_gram13_left.bind (run row30312Orientation.signs 0 0x0) = box30312_6_gram13_left :=
  run_from_zero row30312Orientation.signs 0 box30312_6_gram13_left

private def box30312_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_6_gram13_left 0 0 5 11 (-66641564686245) false).map Grid.toRows)
private def box30312_6_gram14_left : Option (Grid 12) := box30312_6_gram14_leftRows.map Grid.ofRows
private theorem box30312_6_gram14_left_eq : splitChild? row30312Orientation.signs box30312_6_gram13_left 0 0 5 11 (-66641564686245) false = box30312_6_gram14_left := by decide +kernel

private def box30312_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_6_gram13_left 0 0 5 11 (-66641564686245) true).map Grid.toRows)
private def box30312_6_gram14_right : Option (Grid 12) := box30312_6_gram14_rightRows.map Grid.ofRows
private theorem box30312_6_gram14_right_eq : splitChild? row30312Orientation.signs box30312_6_gram13_left 0 0 5 11 (-66641564686245) true = box30312_6_gram14_right := by decide +kernel

private def box30312_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram14_left.bind (run row30312Orientation.signs 2 0xb1a5b195))).map Grid.toRows)
private def box30312_6_gram15_run0 : Option (Grid 12) := box30312_6_gram15_run0Rows.map Grid.ofRows
private theorem box30312_6_gram15_run0_eq : (box30312_6_gram14_left.bind (run row30312Orientation.signs 2 0xb1a5b195)) = box30312_6_gram15_run0 := by decide +kernel

private theorem box30312_6_gram15_run : box30312_6_gram14_left.bind (run row30312Orientation.signs 2 0xb1a5b195) = box30312_6_gram15_run0 :=
  box30312_6_gram15_run0_eq

private def box30312_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_6_gram15_run0 0 0 1 6 (6630577830565) false).map Grid.toRows)
private def box30312_6_gram15_left : Option (Grid 12) := box30312_6_gram15_leftRows.map Grid.ofRows
private theorem box30312_6_gram15_left_eq : splitChild? row30312Orientation.signs box30312_6_gram15_run0 0 0 1 6 (6630577830565) false = box30312_6_gram15_left := by decide +kernel

private def box30312_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_6_gram15_run0 0 0 1 6 (6630577830565) true).map Grid.toRows)
private def box30312_6_gram15_right : Option (Grid 12) := box30312_6_gram15_rightRows.map Grid.ofRows
private theorem box30312_6_gram15_right_eq : splitChild? row30312Orientation.signs box30312_6_gram15_run0 0 0 1 6 (6630577830565) true = box30312_6_gram15_right := by decide +kernel

private theorem box30312_6_gram16_run : box30312_6_gram15_left.bind (run row30312Orientation.signs 0 0x0) = box30312_6_gram15_left :=
  run_from_zero row30312Orientation.signs 0 box30312_6_gram15_left

private def box30312_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_6_gram15_left 0 0 5 6 (51443194284879) false).map Grid.toRows)
private def box30312_6_gram16_left : Option (Grid 12) := box30312_6_gram16_leftRows.map Grid.ofRows
private theorem box30312_6_gram16_left_eq : splitChild? row30312Orientation.signs box30312_6_gram15_left 0 0 5 6 (51443194284879) false = box30312_6_gram16_left := by decide +kernel

private def box30312_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_6_gram15_left 0 0 5 6 (51443194284879) true).map Grid.toRows)
private def box30312_6_gram16_right : Option (Grid 12) := box30312_6_gram16_rightRows.map Grid.ofRows
private theorem box30312_6_gram16_right_eq : splitChild? row30312Orientation.signs box30312_6_gram15_left 0 0 5 6 (51443194284879) true = box30312_6_gram16_right := by decide +kernel

private def box30312_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram16_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_6_gram17_run0 : Option (Grid 12) := box30312_6_gram17_run0Rows.map Grid.ofRows
private theorem box30312_6_gram17_run0_eq : (box30312_6_gram16_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_6_gram17_run0 := by decide +kernel

private theorem box30312_6_gram17_run : box30312_6_gram16_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_6_gram17_run0 :=
  box30312_6_gram17_run0_eq

def box30312_6_gram17 : Tree 12 := .close 1 0xa652
private theorem box30312_6_gram17_checked : box30312_6_gram17.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box30312_6_gram17_run (by decide +kernel)

private def box30312_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram16_right.bind (run row30312Orientation.signs 11 0x82a686a964a9b37296a1b2a9a975ba61a761a265b165))).map Grid.toRows)
private def box30312_6_gram18_run0 : Option (Grid 12) := box30312_6_gram18_run0Rows.map Grid.ofRows
private theorem box30312_6_gram18_run0_eq : (box30312_6_gram16_right.bind (run row30312Orientation.signs 11 0x82a686a964a9b37296a1b2a9a975ba61a761a265b165)) = box30312_6_gram18_run0 := by decide +kernel

private theorem box30312_6_gram18_run : box30312_6_gram16_right.bind (run row30312Orientation.signs 11 0x82a686a964a9b37296a1b2a9a975ba61a761a265b165) = box30312_6_gram18_run0 :=
  box30312_6_gram18_run0_eq

private def box30312_6_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_6_gram18_run0 0 0 5 11 (-89930292986378) false).map Grid.toRows)
private def box30312_6_gram18_left : Option (Grid 12) := box30312_6_gram18_leftRows.map Grid.ofRows
private theorem box30312_6_gram18_left_eq : splitChild? row30312Orientation.signs box30312_6_gram18_run0 0 0 5 11 (-89930292986378) false = box30312_6_gram18_left := by decide +kernel

private def box30312_6_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_6_gram18_run0 0 0 5 11 (-89930292986378) true).map Grid.toRows)
private def box30312_6_gram18_right : Option (Grid 12) := box30312_6_gram18_rightRows.map Grid.ofRows
private theorem box30312_6_gram18_right_eq : splitChild? row30312Orientation.signs box30312_6_gram18_run0 0 0 5 11 (-89930292986378) true = box30312_6_gram18_right := by decide +kernel

private def box30312_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram18_left.bind (run row30312Orientation.signs 27 0x918498728732321082a9317672a5a9756372a7b176b198413120321081bab8a931b721a57195a9758194ba6197b5a1b591b5b1a5b195))).map Grid.toRows)
private def box30312_6_gram19_run0 : Option (Grid 12) := box30312_6_gram19_run0Rows.map Grid.ofRows
private theorem box30312_6_gram19_run0_eq : (box30312_6_gram18_left.bind (run row30312Orientation.signs 27 0x918498728732321082a9317672a5a9756372a7b176b198413120321081bab8a931b721a57195a9758194ba6197b5a1b591b5b1a5b195)) = box30312_6_gram19_run0 := by decide +kernel

private theorem box30312_6_gram19_run : box30312_6_gram18_left.bind (run row30312Orientation.signs 27 0x918498728732321082a9317672a5a9756372a7b176b198413120321081bab8a931b721a57195a9758194ba6197b5a1b591b5b1a5b195) = box30312_6_gram19_run0 :=
  box30312_6_gram19_run0_eq

def box30312_6_gram19 : Tree 12 := .close 27 0x918498728732321082a9317672a5a9756372a7b176b198413120321081bab8a931b721a57195a9758194ba6197b5a1b591b5b1a5b195
private theorem box30312_6_gram19_checked : box30312_6_gram19.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram18_left = true :=
  Tree.checkToFrom_close_eq box30312_6_gram19_run (by decide +kernel)

private def box30312_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram18_right.bind (run row30312Orientation.signs 2 0x97b5b195))).map Grid.toRows)
private def box30312_6_gram20_run0 : Option (Grid 12) := box30312_6_gram20_run0Rows.map Grid.ofRows
private theorem box30312_6_gram20_run0_eq : (box30312_6_gram18_right.bind (run row30312Orientation.signs 2 0x97b5b195)) = box30312_6_gram20_run0 := by decide +kernel

private theorem box30312_6_gram20_run : box30312_6_gram18_right.bind (run row30312Orientation.signs 2 0x97b5b195) = box30312_6_gram20_run0 :=
  box30312_6_gram20_run0_eq

private def box30312_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_6_gram20_run0 0 0 1 6 (-12648819214347) false).map Grid.toRows)
private def box30312_6_gram20_left : Option (Grid 12) := box30312_6_gram20_leftRows.map Grid.ofRows
private theorem box30312_6_gram20_left_eq : splitChild? row30312Orientation.signs box30312_6_gram20_run0 0 0 1 6 (-12648819214347) false = box30312_6_gram20_left := by decide +kernel

private def box30312_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_6_gram20_run0 0 0 1 6 (-12648819214347) true).map Grid.toRows)
private def box30312_6_gram20_right : Option (Grid 12) := box30312_6_gram20_rightRows.map Grid.ofRows
private theorem box30312_6_gram20_right_eq : splitChild? row30312Orientation.signs box30312_6_gram20_run0 0 0 1 6 (-12648819214347) true = box30312_6_gram20_right := by decide +kernel

private def box30312_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram20_left.bind (run row30312Orientation.signs 17 0x7492b3724271b26574b9b4a9b2a94295a97581945491ba61a7619175b16571652165))).map Grid.toRows)
private def box30312_6_gram21_run0 : Option (Grid 12) := box30312_6_gram21_run0Rows.map Grid.ofRows
private theorem box30312_6_gram21_run0_eq : (box30312_6_gram20_left.bind (run row30312Orientation.signs 17 0x7492b3724271b26574b9b4a9b2a94295a97581945491ba61a7619175b16571652165)) = box30312_6_gram21_run0 := by decide +kernel

private theorem box30312_6_gram21_run : box30312_6_gram20_left.bind (run row30312Orientation.signs 17 0x7492b3724271b26574b9b4a9b2a94295a97581945491ba61a7619175b16571652165) = box30312_6_gram21_run0 :=
  box30312_6_gram21_run0_eq

private def box30312_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_6_gram21_run0 0 0 5 6 (66162560829170) false).map Grid.toRows)
private def box30312_6_gram21_left : Option (Grid 12) := box30312_6_gram21_leftRows.map Grid.ofRows
private theorem box30312_6_gram21_left_eq : splitChild? row30312Orientation.signs box30312_6_gram21_run0 0 0 5 6 (66162560829170) false = box30312_6_gram21_left := by decide +kernel

private def box30312_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_6_gram21_run0 0 0 5 6 (66162560829170) true).map Grid.toRows)
private def box30312_6_gram21_right : Option (Grid 12) := box30312_6_gram21_rightRows.map Grid.ofRows
private theorem box30312_6_gram21_right_eq : splitChild? row30312Orientation.signs box30312_6_gram21_run0 0 0 5 6 (66162560829170) true = box30312_6_gram21_right := by decide +kernel

private def box30312_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram21_left.bind (run row30312Orientation.signs 8 0xb2a6b265a26565a2ba62b2a6b265a265))).map Grid.toRows)
private def box30312_6_gram22_run0 : Option (Grid 12) := box30312_6_gram22_run0Rows.map Grid.ofRows
private theorem box30312_6_gram22_run0_eq : (box30312_6_gram21_left.bind (run row30312Orientation.signs 8 0xb2a6b265a26565a2ba62b2a6b265a265)) = box30312_6_gram22_run0 := by decide +kernel

private theorem box30312_6_gram22_run : box30312_6_gram21_left.bind (run row30312Orientation.signs 8 0xb2a6b265a26565a2ba62b2a6b265a265) = box30312_6_gram22_run0 :=
  box30312_6_gram22_run0_eq

def box30312_6_gram22 : Tree 12 := .close 8 0xb2a6b265a26565a2ba62b2a6b265a265
private theorem box30312_6_gram22_checked : box30312_6_gram22.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram21_left = true :=
  Tree.checkToFrom_close_eq box30312_6_gram22_run (by decide +kernel)

private def box30312_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram21_right.bind (run row30312Orientation.signs 32 0x87328741321082ba81ba74b9b8a9b4a974a8a498b4a631768194b873b372637287326471876198418231321082ba81bab8a982a9a498b2a63176a76581947492637276b1a4914271ba61975198413120321081bab8a931b772a5a9759175a765b265a265b165a16571652165))).map Grid.toRows)
private def box30312_6_gram23_run0 : Option (Grid 12) := box30312_6_gram23_run0Rows.map Grid.ofRows
private theorem box30312_6_gram23_run0_eq : (box30312_6_gram21_right.bind (run row30312Orientation.signs 32 0x87328741321082ba81ba74b9b8a9b4a974a8a498b4a631768194b873b372637287326471876198418231321082ba81bab8a982a9a498b2a63176a76581947492637276b1a4914271ba61975198413120321081bab8a931b772a5a9759175a765b265a265b165a16571652165)) = box30312_6_gram23_run0 := by decide +kernel

private def box30312_6_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram23_run0.bind (run row30312Orientation.signs 22 0x87328741321082ba81ba74b9b8a9b4a974a8a498b4a631768194b873b3726372873264718761984182313210))).map Grid.toRows)
private def box30312_6_gram23_run32 : Option (Grid 12) := box30312_6_gram23_run32Rows.map Grid.ofRows
private theorem box30312_6_gram23_run32_eq : (box30312_6_gram23_run0.bind (run row30312Orientation.signs 22 0x87328741321082ba81ba74b9b8a9b4a974a8a498b4a631768194b873b3726372873264718761984182313210)) = box30312_6_gram23_run32 := by decide +kernel

private theorem box30312_6_gram23_run : box30312_6_gram21_right.bind (run row30312Orientation.signs 54 0x87328741321082ba81ba74b9b8a9b4a974a8a498b4a631768194b873b372637287326471876198418231321082ba81bab8a982a9a498b2a63176a76581947492637276b1a4914271ba61975198413120321081bab8a931b772a5a9759175a765b265a265b165a16571652165) = box30312_6_gram23_run32 :=
  run_from_eq row30312Orientation.signs 32 22 0x87328741321082ba81ba74b9b8a9b4a974a8a498b4a631768194b873b372637287326471876198418231321082ba81bab8a982a9a498b2a63176a76581947492637276b1a4914271ba61975198413120321081bab8a931b772a5a9759175a765b265a265b165a16571652165 box30312_6_gram23_run0_eq (box30312_6_gram23_run32_eq)

def box30312_6_gram23 : Tree 12 := .close 54 0x87328741321082ba81ba74b9b8a9b4a974a8a498b4a631768194b873b372637287326471876198418231321082ba81bab8a982a9a498b2a63176a76581947492637276b1a4914271ba61975198413120321081bab8a931b772a5a9759175a765b265a265b165a16571652165
private theorem box30312_6_gram23_checked : box30312_6_gram23.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram21_right = true :=
  Tree.checkToFrom_close_eq box30312_6_gram23_run (by decide +kernel)

def box30312_6_gram21 : Tree 12 := .split 17 0x7492b3724271b26574b9b4a9b2a94295a97581945491ba61a7619175b16571652165 5 6 (66162560829170) box30312_6_gram22 box30312_6_gram23
private theorem box30312_6_gram21_checked : box30312_6_gram21.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box30312_6_gram21_run box30312_6_gram21_left_eq box30312_6_gram21_right_eq box30312_6_gram22_checked box30312_6_gram23_checked

private def box30312_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram20_right.bind (run row30312Orientation.signs 2 0x96baba61))).map Grid.toRows)
private def box30312_6_gram24_run0 : Option (Grid 12) := box30312_6_gram24_run0Rows.map Grid.ofRows
private theorem box30312_6_gram24_run0_eq : (box30312_6_gram20_right.bind (run row30312Orientation.signs 2 0x96baba61)) = box30312_6_gram24_run0 := by decide +kernel

private theorem box30312_6_gram24_run : box30312_6_gram20_right.bind (run row30312Orientation.signs 2 0x96baba61) = box30312_6_gram24_run0 :=
  box30312_6_gram24_run0_eq

private def box30312_6_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_6_gram24_run0 0 0 5 6 (66162560829170) false).map Grid.toRows)
private def box30312_6_gram24_left : Option (Grid 12) := box30312_6_gram24_leftRows.map Grid.ofRows
private theorem box30312_6_gram24_left_eq : splitChild? row30312Orientation.signs box30312_6_gram24_run0 0 0 5 6 (66162560829170) false = box30312_6_gram24_left := by decide +kernel

private def box30312_6_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_6_gram24_run0 0 0 5 6 (66162560829170) true).map Grid.toRows)
private def box30312_6_gram24_right : Option (Grid 12) := box30312_6_gram24_rightRows.map Grid.ofRows
private theorem box30312_6_gram24_right_eq : splitChild? row30312Orientation.signs box30312_6_gram24_run0 0 0 5 6 (66162560829170) true = box30312_6_gram24_right := by decide +kernel

private def box30312_6_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram24_left.bind (run row30312Orientation.signs 15 0x916565b2b5a265a2ba62ba52915296ba21baa9b692b6b2a696b5b265a265))).map Grid.toRows)
private def box30312_6_gram25_run0 : Option (Grid 12) := box30312_6_gram25_run0Rows.map Grid.ofRows
private theorem box30312_6_gram25_run0_eq : (box30312_6_gram24_left.bind (run row30312Orientation.signs 15 0x916565b2b5a265a2ba62ba52915296ba21baa9b692b6b2a696b5b265a265)) = box30312_6_gram25_run0 := by decide +kernel

private theorem box30312_6_gram25_run : box30312_6_gram24_left.bind (run row30312Orientation.signs 15 0x916565b2b5a265a2ba62ba52915296ba21baa9b692b6b2a696b5b265a265) = box30312_6_gram25_run0 :=
  box30312_6_gram25_run0_eq

def box30312_6_gram25 : Tree 12 := .close 15 0x916565b2b5a265a2ba62ba52915296ba21baa9b692b6b2a696b5b265a265
private theorem box30312_6_gram25_checked : box30312_6_gram25.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram24_left = true :=
  Tree.checkToFrom_close_eq box30312_6_gram25_run (by decide +kernel)

private def box30312_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram24_right.bind (run row30312Orientation.signs 32 0x9184983282ba81bab853b3729372321085bab8a953763176637285b198413120321081bab8a9b276317698a48194637276b1a491ba61327072a5a9759175a765b16571652165))).map Grid.toRows)
private def box30312_6_gram26_run0 : Option (Grid 12) := box30312_6_gram26_run0Rows.map Grid.ofRows
private theorem box30312_6_gram26_run0_eq : (box30312_6_gram24_right.bind (run row30312Orientation.signs 32 0x9184983282ba81bab853b3729372321085bab8a953763176637285b198413120321081bab8a9b276317698a48194637276b1a491ba61327072a5a9759175a765b16571652165)) = box30312_6_gram26_run0 := by decide +kernel

private def box30312_6_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram26_run0.bind (run row30312Orientation.signs 3 0x9184983282ba))).map Grid.toRows)
private def box30312_6_gram26_run32 : Option (Grid 12) := box30312_6_gram26_run32Rows.map Grid.ofRows
private theorem box30312_6_gram26_run32_eq : (box30312_6_gram26_run0.bind (run row30312Orientation.signs 3 0x9184983282ba)) = box30312_6_gram26_run32 := by decide +kernel

private theorem box30312_6_gram26_run : box30312_6_gram24_right.bind (run row30312Orientation.signs 35 0x9184983282ba81bab853b3729372321085bab8a953763176637285b198413120321081bab8a9b276317698a48194637276b1a491ba61327072a5a9759175a765b16571652165) = box30312_6_gram26_run32 :=
  run_from_eq row30312Orientation.signs 32 3 0x9184983282ba81bab853b3729372321085bab8a953763176637285b198413120321081bab8a9b276317698a48194637276b1a491ba61327072a5a9759175a765b16571652165 box30312_6_gram26_run0_eq (box30312_6_gram26_run32_eq)

def box30312_6_gram26 : Tree 12 := .close 35 0x9184983282ba81bab853b3729372321085bab8a953763176637285b198413120321081bab8a9b276317698a48194637276b1a491ba61327072a5a9759175a765b16571652165
private theorem box30312_6_gram26_checked : box30312_6_gram26.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram24_right = true :=
  Tree.checkToFrom_close_eq box30312_6_gram26_run (by decide +kernel)

def box30312_6_gram24 : Tree 12 := .split 2 0x96baba61 5 6 (66162560829170) box30312_6_gram25 box30312_6_gram26
private theorem box30312_6_gram24_checked : box30312_6_gram24.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box30312_6_gram24_run box30312_6_gram24_left_eq box30312_6_gram24_right_eq box30312_6_gram25_checked box30312_6_gram26_checked

def box30312_6_gram20 : Tree 12 := .split 2 0x97b5b195 1 6 (-12648819214347) box30312_6_gram21 box30312_6_gram24
private theorem box30312_6_gram20_checked : box30312_6_gram20.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram18_right = true :=
  Tree.checkToFrom_split_eq box30312_6_gram20_run box30312_6_gram20_left_eq box30312_6_gram20_right_eq box30312_6_gram21_checked box30312_6_gram24_checked

def box30312_6_gram18 : Tree 12 := .split 11 0x82a686a964a9b37296a1b2a9a975ba61a761a265b165 5 11 (-89930292986378) box30312_6_gram19 box30312_6_gram20
private theorem box30312_6_gram18_checked : box30312_6_gram18.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram16_right = true :=
  Tree.checkToFrom_split_eq box30312_6_gram18_run box30312_6_gram18_left_eq box30312_6_gram18_right_eq box30312_6_gram19_checked box30312_6_gram20_checked

def box30312_6_gram16 : Tree 12 := .split 0 0x0 5 6 (51443194284879) box30312_6_gram17 box30312_6_gram18
private theorem box30312_6_gram16_checked : box30312_6_gram16.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box30312_6_gram16_run box30312_6_gram16_left_eq box30312_6_gram16_right_eq box30312_6_gram17_checked box30312_6_gram18_checked

private def box30312_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram15_right.bind (run row30312Orientation.signs 10 0x42a982a6b37286a964a9b2a9a26565a1ba619651))).map Grid.toRows)
private def box30312_6_gram27_run0 : Option (Grid 12) := box30312_6_gram27_run0Rows.map Grid.ofRows
private theorem box30312_6_gram27_run0_eq : (box30312_6_gram15_right.bind (run row30312Orientation.signs 10 0x42a982a6b37286a964a9b2a9a26565a1ba619651)) = box30312_6_gram27_run0 := by decide +kernel

private theorem box30312_6_gram27_run : box30312_6_gram15_right.bind (run row30312Orientation.signs 10 0x42a982a6b37286a964a9b2a9a26565a1ba619651) = box30312_6_gram27_run0 :=
  box30312_6_gram27_run0_eq

private def box30312_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_6_gram27_run0 0 0 5 11 (-89930292986378) false).map Grid.toRows)
private def box30312_6_gram27_left : Option (Grid 12) := box30312_6_gram27_leftRows.map Grid.ofRows
private theorem box30312_6_gram27_left_eq : splitChild? row30312Orientation.signs box30312_6_gram27_run0 0 0 5 11 (-89930292986378) false = box30312_6_gram27_left := by decide +kernel

private def box30312_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_6_gram27_run0 0 0 5 11 (-89930292986378) true).map Grid.toRows)
private def box30312_6_gram27_right : Option (Grid 12) := box30312_6_gram27_rightRows.map Grid.ofRows
private theorem box30312_6_gram27_right_eq : splitChild? row30312Orientation.signs box30312_6_gram27_run0 0 0 5 11 (-89930292986378) true = box30312_6_gram27_right := by decide +kernel

private def box30312_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram27_left.bind (run row30312Orientation.signs 30 0x91849872873282313120321082a9317672a5a9756372a7b176b198413120321081bab8a931b721a67195a9758194ba61a76197b5a1b591b5b1a5b195))).map Grid.toRows)
private def box30312_6_gram28_run0 : Option (Grid 12) := box30312_6_gram28_run0Rows.map Grid.ofRows
private theorem box30312_6_gram28_run0_eq : (box30312_6_gram27_left.bind (run row30312Orientation.signs 30 0x91849872873282313120321082a9317672a5a9756372a7b176b198413120321081bab8a931b721a67195a9758194ba61a76197b5a1b591b5b1a5b195)) = box30312_6_gram28_run0 := by decide +kernel

private theorem box30312_6_gram28_run : box30312_6_gram27_left.bind (run row30312Orientation.signs 30 0x91849872873282313120321082a9317672a5a9756372a7b176b198413120321081bab8a931b721a67195a9758194ba61a76197b5a1b591b5b1a5b195) = box30312_6_gram28_run0 :=
  box30312_6_gram28_run0_eq

def box30312_6_gram28 : Tree 12 := .close 30 0x91849872873282313120321082a9317672a5a9756372a7b176b198413120321081bab8a931b721a67195a9758194ba61a76197b5a1b591b5b1a5b195
private theorem box30312_6_gram28_checked : box30312_6_gram28.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box30312_6_gram28_run (by decide +kernel)

private def box30312_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram27_right.bind (run row30312Orientation.signs 3 0x74b9b4a997b5))).map Grid.toRows)
private def box30312_6_gram29_run0 : Option (Grid 12) := box30312_6_gram29_run0Rows.map Grid.ofRows
private theorem box30312_6_gram29_run0_eq : (box30312_6_gram27_right.bind (run row30312Orientation.signs 3 0x74b9b4a997b5)) = box30312_6_gram29_run0 := by decide +kernel

private theorem box30312_6_gram29_run : box30312_6_gram27_right.bind (run row30312Orientation.signs 3 0x74b9b4a997b5) = box30312_6_gram29_run0 :=
  box30312_6_gram29_run0_eq

private def box30312_6_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_6_gram29_run0 0 0 5 6 (59974383035511) false).map Grid.toRows)
private def box30312_6_gram29_left : Option (Grid 12) := box30312_6_gram29_leftRows.map Grid.ofRows
private theorem box30312_6_gram29_left_eq : splitChild? row30312Orientation.signs box30312_6_gram29_run0 0 0 5 6 (59974383035511) false = box30312_6_gram29_left := by decide +kernel

private def box30312_6_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_6_gram29_run0 0 0 5 6 (59974383035511) true).map Grid.toRows)
private def box30312_6_gram29_right : Option (Grid 12) := box30312_6_gram29_rightRows.map Grid.ofRows
private theorem box30312_6_gram29_right_eq : splitChild? row30312Orientation.signs box30312_6_gram29_run0 0 0 5 6 (59974383035511) true = box30312_6_gram29_right := by decide +kernel

private def box30312_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram29_left.bind (run row30312Orientation.signs 1 0xa652))).map Grid.toRows)
private def box30312_6_gram30_run0 : Option (Grid 12) := box30312_6_gram30_run0Rows.map Grid.ofRows
private theorem box30312_6_gram30_run0_eq : (box30312_6_gram29_left.bind (run row30312Orientation.signs 1 0xa652)) = box30312_6_gram30_run0 := by decide +kernel

private theorem box30312_6_gram30_run : box30312_6_gram29_left.bind (run row30312Orientation.signs 1 0xa652) = box30312_6_gram30_run0 :=
  box30312_6_gram30_run0_eq

def box30312_6_gram30 : Tree 12 := .close 1 0xa652
private theorem box30312_6_gram30_checked : box30312_6_gram30.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram29_left = true :=
  Tree.checkToFrom_close_eq box30312_6_gram30_run (by decide +kernel)

private def box30312_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram29_right.bind (run row30312Orientation.signs 19 0x327031207492703242713270749242717492427193b7702172a5a765a265b165a16521656152))).map Grid.toRows)
private def box30312_6_gram31_run0 : Option (Grid 12) := box30312_6_gram31_run0Rows.map Grid.ofRows
private theorem box30312_6_gram31_run0_eq : (box30312_6_gram29_right.bind (run row30312Orientation.signs 19 0x327031207492703242713270749242717492427193b7702172a5a765a265b165a16521656152)) = box30312_6_gram31_run0 := by decide +kernel

private theorem box30312_6_gram31_run : box30312_6_gram29_right.bind (run row30312Orientation.signs 19 0x327031207492703242713270749242717492427193b7702172a5a765a265b165a16521656152) = box30312_6_gram31_run0 :=
  box30312_6_gram31_run0_eq

private def box30312_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_6_gram31_run0 0 0 1 6 (22596797757382) false).map Grid.toRows)
private def box30312_6_gram31_left : Option (Grid 12) := box30312_6_gram31_leftRows.map Grid.ofRows
private theorem box30312_6_gram31_left_eq : splitChild? row30312Orientation.signs box30312_6_gram31_run0 0 0 1 6 (22596797757382) false = box30312_6_gram31_left := by decide +kernel

private def box30312_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30312Orientation.signs box30312_6_gram31_run0 0 0 1 6 (22596797757382) true).map Grid.toRows)
private def box30312_6_gram31_right : Option (Grid 12) := box30312_6_gram31_rightRows.map Grid.ofRows
private theorem box30312_6_gram31_right_eq : splitChild? row30312Orientation.signs box30312_6_gram31_run0 0 0 1 6 (22596797757382) true = box30312_6_gram31_right := by decide +kernel

private def box30312_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram31_left.bind (run row30312Orientation.signs 32 0x8743749243729742873274328741321082ba42ba74b9b8a9b4a943a8b4a63194a3844293a483b853a492b392a3924392b3729372984293426471427153613120321085bab8a943a885a682a698a48293a4927492a39293726372317293427432427186313120321081bab8a943a898a48194a492a3929372637231729342743242713120321043a8a49853769176a4927492a39293723172427153613120321096bab276317672a5a975749263724271ba61a7613120321082a9317672a5a1657165637276b1a761))).map Grid.toRows)
private def box30312_6_gram32_run0 : Option (Grid 12) := box30312_6_gram32_run0Rows.map Grid.ofRows
private theorem box30312_6_gram32_run0_eq : (box30312_6_gram31_left.bind (run row30312Orientation.signs 32 0x8743749243729742873274328741321082ba42ba74b9b8a9b4a943a8b4a63194a3844293a483b853a492b392a3924392b3729372984293426471427153613120321085bab8a943a885a682a698a48293a4927492a39293726372317293427432427186313120321081bab8a943a898a48194a492a3929372637231729342743242713120321043a8a49853769176a4927492a39293723172427153613120321096bab276317672a5a975749263724271ba61a7613120321082a9317672a5a1657165637276b1a761)) = box30312_6_gram32_run0 := by decide +kernel

private def box30312_6_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram32_run0.bind (run row30312Orientation.signs 32 0x8743749243729742873274328741321082ba42ba74b9b8a9b4a943a8b4a63194a3844293a483b853a492b392a3924392b3729372984293426471427153613120321085bab8a943a885a682a698a48293a4927492a39293726372317293427432427186313120321081bab8a943a898a48194a492a3929372637231729342743242713120321043a8))).map Grid.toRows)
private def box30312_6_gram32_run32 : Option (Grid 12) := box30312_6_gram32_run32Rows.map Grid.ofRows
private theorem box30312_6_gram32_run32_eq : (box30312_6_gram32_run0.bind (run row30312Orientation.signs 32 0x8743749243729742873274328741321082ba42ba74b9b8a9b4a943a8b4a63194a3844293a483b853a492b392a3924392b3729372984293426471427153613120321085bab8a943a885a682a698a48293a4927492a39293726372317293427432427186313120321081bab8a943a898a48194a492a3929372637231729342743242713120321043a8)) = box30312_6_gram32_run32 := by decide +kernel

private def box30312_6_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram32_run32.bind (run row30312Orientation.signs 32 0x8743749243729742873274328741321082ba42ba74b9b8a9b4a943a8b4a63194a3844293a483b853a492b392a3924392b3729372984293426471427153613120321085bab8a943a8))).map Grid.toRows)
private def box30312_6_gram32_run64 : Option (Grid 12) := box30312_6_gram32_run64Rows.map Grid.ofRows
private theorem box30312_6_gram32_run64_eq : (box30312_6_gram32_run32.bind (run row30312Orientation.signs 32 0x8743749243729742873274328741321082ba42ba74b9b8a9b4a943a8b4a63194a3844293a483b853a492b392a3924392b3729372984293426471427153613120321085bab8a943a8)) = box30312_6_gram32_run64 := by decide +kernel

private def box30312_6_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram32_run64.bind (run row30312Orientation.signs 4 0x8743749243729742))).map Grid.toRows)
private def box30312_6_gram32_run96 : Option (Grid 12) := box30312_6_gram32_run96Rows.map Grid.ofRows
private theorem box30312_6_gram32_run96_eq : (box30312_6_gram32_run64.bind (run row30312Orientation.signs 4 0x8743749243729742)) = box30312_6_gram32_run96 := by decide +kernel

private theorem box30312_6_gram32_run : box30312_6_gram31_left.bind (run row30312Orientation.signs 100 0x8743749243729742873274328741321082ba42ba74b9b8a9b4a943a8b4a63194a3844293a483b853a492b392a3924392b3729372984293426471427153613120321085bab8a943a885a682a698a48293a4927492a39293726372317293427432427186313120321081bab8a943a898a48194a492a3929372637231729342743242713120321043a8a49853769176a4927492a39293723172427153613120321096bab276317672a5a975749263724271ba61a7613120321082a9317672a5a1657165637276b1a761) = box30312_6_gram32_run96 :=
  run_from_eq row30312Orientation.signs 32 68 0x8743749243729742873274328741321082ba42ba74b9b8a9b4a943a8b4a63194a3844293a483b853a492b392a3924392b3729372984293426471427153613120321085bab8a943a885a682a698a48293a4927492a39293726372317293427432427186313120321081bab8a943a898a48194a492a3929372637231729342743242713120321043a8a49853769176a4927492a39293723172427153613120321096bab276317672a5a975749263724271ba61a7613120321082a9317672a5a1657165637276b1a761 box30312_6_gram32_run0_eq (run_from_eq row30312Orientation.signs 32 36 0x8743749243729742873274328741321082ba42ba74b9b8a9b4a943a8b4a63194a3844293a483b853a492b392a3924392b3729372984293426471427153613120321085bab8a943a885a682a698a48293a4927492a39293726372317293427432427186313120321081bab8a943a898a48194a492a3929372637231729342743242713120321043a8 box30312_6_gram32_run32_eq (run_from_eq row30312Orientation.signs 32 4 0x8743749243729742873274328741321082ba42ba74b9b8a9b4a943a8b4a63194a3844293a483b853a492b392a3924392b3729372984293426471427153613120321085bab8a943a8 box30312_6_gram32_run64_eq (box30312_6_gram32_run96_eq)))

def box30312_6_gram32 : Tree 12 := .close 100 0x8743749243729742873274328741321082ba42ba74b9b8a9b4a943a8b4a63194a3844293a483b853a492b392a3924392b3729372984293426471427153613120321085bab8a943a885a682a698a48293a4927492a39293726372317293427432427186313120321081bab8a943a898a48194a492a3929372637231729342743242713120321043a8a49853769176a4927492a39293723172427153613120321096bab276317672a5a975749263724271ba61a7613120321082a9317672a5a1657165637276b1a761
private theorem box30312_6_gram32_checked : box30312_6_gram32.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram31_left = true :=
  Tree.checkToFrom_close_eq box30312_6_gram32_run (by decide +kernel)

private def box30312_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram31_right.bind (run row30312Orientation.signs 32 0x43a8a384a483a492a3924392937242713210317293427432321043a8a492a39293723172427131203210317674926372427131203210317672a5637276b1a975b1652165a761))).map Grid.toRows)
private def box30312_6_gram33_run0 : Option (Grid 12) := box30312_6_gram33_run0Rows.map Grid.ofRows
private theorem box30312_6_gram33_run0_eq : (box30312_6_gram31_right.bind (run row30312Orientation.signs 32 0x43a8a384a483a492a3924392937242713210317293427432321043a8a492a39293723172427131203210317674926372427131203210317672a5637276b1a975b1652165a761)) = box30312_6_gram33_run0 := by decide +kernel

private def box30312_6_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram33_run0.bind (run row30312Orientation.signs 3 0x43a8a384a483))).map Grid.toRows)
private def box30312_6_gram33_run32 : Option (Grid 12) := box30312_6_gram33_run32Rows.map Grid.ofRows
private theorem box30312_6_gram33_run32_eq : (box30312_6_gram33_run0.bind (run row30312Orientation.signs 3 0x43a8a384a483)) = box30312_6_gram33_run32 := by decide +kernel

private theorem box30312_6_gram33_run : box30312_6_gram31_right.bind (run row30312Orientation.signs 35 0x43a8a384a483a492a3924392937242713210317293427432321043a8a492a39293723172427131203210317674926372427131203210317672a5637276b1a975b1652165a761) = box30312_6_gram33_run32 :=
  run_from_eq row30312Orientation.signs 32 3 0x43a8a384a483a492a3924392937242713210317293427432321043a8a492a39293723172427131203210317674926372427131203210317672a5637276b1a975b1652165a761 box30312_6_gram33_run0_eq (box30312_6_gram33_run32_eq)

def box30312_6_gram33 : Tree 12 := .close 35 0x43a8a384a483a492a3924392937242713210317293427432321043a8a492a39293723172427131203210317674926372427131203210317672a5637276b1a975b1652165a761
private theorem box30312_6_gram33_checked : box30312_6_gram33.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box30312_6_gram33_run (by decide +kernel)

def box30312_6_gram31 : Tree 12 := .split 19 0x327031207492703242713270749242717492427193b7702172a5a765a265b165a16521656152 1 6 (22596797757382) box30312_6_gram32 box30312_6_gram33
private theorem box30312_6_gram31_checked : box30312_6_gram31.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram29_right = true :=
  Tree.checkToFrom_split_eq box30312_6_gram31_run box30312_6_gram31_left_eq box30312_6_gram31_right_eq box30312_6_gram32_checked box30312_6_gram33_checked

def box30312_6_gram29 : Tree 12 := .split 3 0x74b9b4a997b5 5 6 (59974383035511) box30312_6_gram30 box30312_6_gram31
private theorem box30312_6_gram29_checked : box30312_6_gram29.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram27_right = true :=
  Tree.checkToFrom_split_eq box30312_6_gram29_run box30312_6_gram29_left_eq box30312_6_gram29_right_eq box30312_6_gram30_checked box30312_6_gram31_checked

def box30312_6_gram27 : Tree 12 := .split 10 0x42a982a6b37286a964a9b2a9a26565a1ba619651 5 11 (-89930292986378) box30312_6_gram28 box30312_6_gram29
private theorem box30312_6_gram27_checked : box30312_6_gram27.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box30312_6_gram27_run box30312_6_gram27_left_eq box30312_6_gram27_right_eq box30312_6_gram28_checked box30312_6_gram29_checked

def box30312_6_gram15 : Tree 12 := .split 2 0xb1a5b195 1 6 (6630577830565) box30312_6_gram16 box30312_6_gram27
private theorem box30312_6_gram15_checked : box30312_6_gram15.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box30312_6_gram15_run box30312_6_gram15_left_eq box30312_6_gram15_right_eq box30312_6_gram16_checked box30312_6_gram27_checked

private def box30312_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30312_6_gram14_right.bind (run row30312Orientation.signs 23 0x65b265b996b7b297b27697b596b576b572b5967265b7b597b297b27697b576b572a576a1b597a7b597b5b59797b5))).map Grid.toRows)
private def box30312_6_gram34_run0 : Option (Grid 12) := box30312_6_gram34_run0Rows.map Grid.ofRows
private theorem box30312_6_gram34_run0_eq : (box30312_6_gram14_right.bind (run row30312Orientation.signs 23 0x65b265b996b7b297b27697b596b576b572b5967265b7b597b297b27697b576b572a576a1b597a7b597b5b59797b5)) = box30312_6_gram34_run0 := by decide +kernel

private theorem box30312_6_gram34_run : box30312_6_gram14_right.bind (run row30312Orientation.signs 23 0x65b265b996b7b297b27697b596b576b572b5967265b7b597b297b27697b576b572a576a1b597a7b597b5b59797b5) = box30312_6_gram34_run0 :=
  box30312_6_gram34_run0_eq

def box30312_6_gram34 : Tree 12 := .close 23 0x65b265b996b7b297b27697b596b576b572b5967265b7b597b297b27697b576b572a576a1b597a7b597b5b59797b5
private theorem box30312_6_gram34_checked : box30312_6_gram34.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram14_right = true :=
  Tree.checkToFrom_close_eq box30312_6_gram34_run (by decide +kernel)

def box30312_6_gram14 : Tree 12 := .split 0 0x0 5 11 (-66641564686245) box30312_6_gram15 box30312_6_gram34
theorem box30312_6_gram14_checked : box30312_6_gram14.checkToFrom row30312Orientation.signs (fun _ => false) box30312_6_gram13_left = true :=
  Tree.checkToFrom_split_eq box30312_6_gram14_run box30312_6_gram14_left_eq box30312_6_gram14_right_eq box30312_6_gram15_checked box30312_6_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
