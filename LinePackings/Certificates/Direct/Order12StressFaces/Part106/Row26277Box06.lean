module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part106.Row26277Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26277 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26277_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26277Pattern row26277Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box26277_6_start : Option (Grid 12) := box26277_6_startRows.map Grid.ofRows
private theorem box26277_6_start_eq : (some (angleStart row26277Pattern row26277Cuts (206004498580110, 206373934487043))) = box26277_6_start := by decide +kernel

private def box26277_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_start.bind (run row26277Orientation.signs 4 0x7153853150212150))).map Grid.toRows)
private def box26277_6_gram0_run0 : Option (Grid 12) := box26277_6_gram0_run0Rows.map Grid.ofRows
private theorem box26277_6_gram0_run0_eq : (box26277_6_start.bind (run row26277Orientation.signs 4 0x7153853150212150)) = box26277_6_gram0_run0 := by decide +kernel

private theorem box26277_6_gram0_run : box26277_6_start.bind (run row26277Orientation.signs 4 0x7153853150212150) = box26277_6_gram0_run0 :=
  box26277_6_gram0_run0_eq

private def box26277_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram0_run0 0 0 0 11 (69297713696376) false).map Grid.toRows)
private def box26277_6_gram0_left : Option (Grid 12) := box26277_6_gram0_leftRows.map Grid.ofRows
private theorem box26277_6_gram0_left_eq : splitChild? row26277Orientation.signs box26277_6_gram0_run0 0 0 0 11 (69297713696376) false = box26277_6_gram0_left := by decide +kernel

private def box26277_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram0_run0 0 0 0 11 (69297713696376) true).map Grid.toRows)
private def box26277_6_gram0_right : Option (Grid 12) := box26277_6_gram0_rightRows.map Grid.ofRows
private theorem box26277_6_gram0_right_eq : splitChild? row26277Orientation.signs box26277_6_gram0_run0 0 0 0 11 (69297713696376) true = box26277_6_gram0_right := by decide +kernel

private def box26277_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram0_left.bind (run row26277Orientation.signs 8 0xb073b375b175b540b340b073714070b4))).map Grid.toRows)
private def box26277_6_gram1_run0 : Option (Grid 12) := box26277_6_gram1_run0Rows.map Grid.ofRows
private theorem box26277_6_gram1_run0_eq : (box26277_6_gram0_left.bind (run row26277Orientation.signs 8 0xb073b375b175b540b340b073714070b4)) = box26277_6_gram1_run0 := by decide +kernel

private theorem box26277_6_gram1_run : box26277_6_gram0_left.bind (run row26277Orientation.signs 8 0xb073b375b175b540b340b073714070b4) = box26277_6_gram1_run0 :=
  box26277_6_gram1_run0_eq

private def box26277_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram1_run0 0 0 0 11 (4749181771756) false).map Grid.toRows)
private def box26277_6_gram1_left : Option (Grid 12) := box26277_6_gram1_leftRows.map Grid.ofRows
private theorem box26277_6_gram1_left_eq : splitChild? row26277Orientation.signs box26277_6_gram1_run0 0 0 0 11 (4749181771756) false = box26277_6_gram1_left := by decide +kernel

private def box26277_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram1_run0 0 0 0 11 (4749181771756) true).map Grid.toRows)
private def box26277_6_gram1_right : Option (Grid 12) := box26277_6_gram1_rightRows.map Grid.ofRows
private theorem box26277_6_gram1_right_eq : splitChild? row26277Orientation.signs box26277_6_gram1_run0 0 0 0 11 (4749181771756) true = box26277_6_gram1_right := by decide +kernel

private def box26277_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram1_left.bind (run row26277Orientation.signs 8 0xb054504354b1b04154b0b470b140b120))).map Grid.toRows)
private def box26277_6_gram2_run0 : Option (Grid 12) := box26277_6_gram2_run0Rows.map Grid.ofRows
private theorem box26277_6_gram2_run0_eq : (box26277_6_gram1_left.bind (run row26277Orientation.signs 8 0xb054504354b1b04154b0b470b140b120)) = box26277_6_gram2_run0 := by decide +kernel

private theorem box26277_6_gram2_run : box26277_6_gram1_left.bind (run row26277Orientation.signs 8 0xb054504354b1b04154b0b470b140b120) = box26277_6_gram2_run0 :=
  box26277_6_gram2_run0_eq

def box26277_6_gram2 : Tree 12 := .close 8 0xb054504354b1b04154b0b470b140b120
private theorem box26277_6_gram2_checked : box26277_6_gram2.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box26277_6_gram2_run (by decide +kernel)

private def box26277_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram1_right.bind (run row26277Orientation.signs 8 0xb041b175b5415470b17571b4b140b130))).map Grid.toRows)
private def box26277_6_gram3_run0 : Option (Grid 12) := box26277_6_gram3_run0Rows.map Grid.ofRows
private theorem box26277_6_gram3_run0_eq : (box26277_6_gram1_right.bind (run row26277Orientation.signs 8 0xb041b175b5415470b17571b4b140b130)) = box26277_6_gram3_run0 := by decide +kernel

private theorem box26277_6_gram3_run : box26277_6_gram1_right.bind (run row26277Orientation.signs 8 0xb041b175b5415470b17571b4b140b130) = box26277_6_gram3_run0 :=
  box26277_6_gram3_run0_eq

private def box26277_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram3_run0 0 0 0 7 (72556287718169) false).map Grid.toRows)
private def box26277_6_gram3_left : Option (Grid 12) := box26277_6_gram3_leftRows.map Grid.ofRows
private theorem box26277_6_gram3_left_eq : splitChild? row26277Orientation.signs box26277_6_gram3_run0 0 0 0 7 (72556287718169) false = box26277_6_gram3_left := by decide +kernel

private def box26277_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram3_run0 0 0 0 7 (72556287718169) true).map Grid.toRows)
private def box26277_6_gram3_right : Option (Grid 12) := box26277_6_gram3_rightRows.map Grid.ofRows
private theorem box26277_6_gram3_right_eq : splitChild? row26277Orientation.signs box26277_6_gram3_run0 0 0 0 7 (72556287718169) true = box26277_6_gram3_right := by decide +kernel

private def box26277_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram3_left.bind (run row26277Orientation.signs 5 0xb041b175b541b1407140))).map Grid.toRows)
private def box26277_6_gram4_run0 : Option (Grid 12) := box26277_6_gram4_run0Rows.map Grid.ofRows
private theorem box26277_6_gram4_run0_eq : (box26277_6_gram3_left.bind (run row26277Orientation.signs 5 0xb041b175b541b1407140)) = box26277_6_gram4_run0 := by decide +kernel

private theorem box26277_6_gram4_run : box26277_6_gram3_left.bind (run row26277Orientation.signs 5 0xb041b175b541b1407140) = box26277_6_gram4_run0 :=
  box26277_6_gram4_run0_eq

def box26277_6_gram4 : Tree 12 := .close 5 0xb041b175b541b1407140
private theorem box26277_6_gram4_checked : box26277_6_gram4.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box26277_6_gram4_run (by decide +kernel)

private def box26277_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram3_right.bind (run row26277Orientation.signs 2 0xb1757140))).map Grid.toRows)
private def box26277_6_gram5_run0 : Option (Grid 12) := box26277_6_gram5_run0Rows.map Grid.ofRows
private theorem box26277_6_gram5_run0_eq : (box26277_6_gram3_right.bind (run row26277Orientation.signs 2 0xb1757140)) = box26277_6_gram5_run0 := by decide +kernel

private theorem box26277_6_gram5_run : box26277_6_gram3_right.bind (run row26277Orientation.signs 2 0xb1757140) = box26277_6_gram5_run0 :=
  box26277_6_gram5_run0_eq

def box26277_6_gram5 : Tree 12 := .close 2 0xb1757140
private theorem box26277_6_gram5_checked : box26277_6_gram5.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box26277_6_gram5_run (by decide +kernel)

def box26277_6_gram3 : Tree 12 := .split 8 0xb041b175b5415470b17571b4b140b130 0 7 (72556287718169) box26277_6_gram4 box26277_6_gram5
private theorem box26277_6_gram3_checked : box26277_6_gram3.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box26277_6_gram3_run box26277_6_gram3_left_eq box26277_6_gram3_right_eq box26277_6_gram4_checked box26277_6_gram5_checked

def box26277_6_gram1 : Tree 12 := .split 8 0xb073b375b175b540b340b073714070b4 0 11 (4749181771756) box26277_6_gram2 box26277_6_gram3
private theorem box26277_6_gram1_checked : box26277_6_gram1.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box26277_6_gram1_run box26277_6_gram1_left_eq box26277_6_gram1_right_eq box26277_6_gram2_checked box26277_6_gram3_checked

private theorem box26277_6_gram6_run : box26277_6_gram0_right.bind (run row26277Orientation.signs 0 0x0) = box26277_6_gram0_right :=
  run_from_zero row26277Orientation.signs 0 box26277_6_gram0_right

private def box26277_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram0_right 0 0 0 11 (137835824091709) false).map Grid.toRows)
private def box26277_6_gram6_left : Option (Grid 12) := box26277_6_gram6_leftRows.map Grid.ofRows
private theorem box26277_6_gram6_left_eq : splitChild? row26277Orientation.signs box26277_6_gram0_right 0 0 0 11 (137835824091709) false = box26277_6_gram6_left := by decide +kernel

private def box26277_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram0_right 0 0 0 11 (137835824091709) true).map Grid.toRows)
private def box26277_6_gram6_right : Option (Grid 12) := box26277_6_gram6_rightRows.map Grid.ofRows
private theorem box26277_6_gram6_right_eq : splitChild? row26277Orientation.signs box26277_6_gram0_right 0 0 0 11 (137835824091709) true = box26277_6_gram6_right := by decide +kernel

private def box26277_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram6_left.bind (run row26277Orientation.signs 2 0xb130b340))).map Grid.toRows)
private def box26277_6_gram7_run0 : Option (Grid 12) := box26277_6_gram7_run0Rows.map Grid.ofRows
private theorem box26277_6_gram7_run0_eq : (box26277_6_gram6_left.bind (run row26277Orientation.signs 2 0xb130b340)) = box26277_6_gram7_run0 := by decide +kernel

private theorem box26277_6_gram7_run : box26277_6_gram6_left.bind (run row26277Orientation.signs 2 0xb130b340) = box26277_6_gram7_run0 :=
  box26277_6_gram7_run0_eq

private def box26277_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram7_run0 0 0 0 7 (79199230906519) false).map Grid.toRows)
private def box26277_6_gram7_left : Option (Grid 12) := box26277_6_gram7_leftRows.map Grid.ofRows
private theorem box26277_6_gram7_left_eq : splitChild? row26277Orientation.signs box26277_6_gram7_run0 0 0 0 7 (79199230906519) false = box26277_6_gram7_left := by decide +kernel

private def box26277_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram7_run0 0 0 0 7 (79199230906519) true).map Grid.toRows)
private def box26277_6_gram7_right : Option (Grid 12) := box26277_6_gram7_rightRows.map Grid.ofRows
private theorem box26277_6_gram7_right_eq : splitChild? row26277Orientation.signs box26277_6_gram7_run0 0 0 0 7 (79199230906519) true = box26277_6_gram7_right := by decide +kernel

private theorem box26277_6_gram8_run : box26277_6_gram7_left.bind (run row26277Orientation.signs 0 0x0) = box26277_6_gram7_left :=
  run_from_zero row26277Orientation.signs 0 box26277_6_gram7_left

private def box26277_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram7_left 0 0 0 11 (103566768894042) false).map Grid.toRows)
private def box26277_6_gram8_left : Option (Grid 12) := box26277_6_gram8_leftRows.map Grid.ofRows
private theorem box26277_6_gram8_left_eq : splitChild? row26277Orientation.signs box26277_6_gram7_left 0 0 0 11 (103566768894042) false = box26277_6_gram8_left := by decide +kernel

private def box26277_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram7_left 0 0 0 11 (103566768894042) true).map Grid.toRows)
private def box26277_6_gram8_right : Option (Grid 12) := box26277_6_gram8_rightRows.map Grid.ofRows
private theorem box26277_6_gram8_right_eq : splitChild? row26277Orientation.signs box26277_6_gram7_left 0 0 0 11 (103566768894042) true = box26277_6_gram8_right := by decide +kernel

private def box26277_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram8_left.bind (run row26277Orientation.signs 16 0x85b7804387b084b0804384b0804384b050b78043b54184b0547080b3b340b140))).map Grid.toRows)
private def box26277_6_gram9_run0 : Option (Grid 12) := box26277_6_gram9_run0Rows.map Grid.ofRows
private theorem box26277_6_gram9_run0_eq : (box26277_6_gram8_left.bind (run row26277Orientation.signs 16 0x85b7804387b084b0804384b0804384b050b78043b54184b0547080b3b340b140)) = box26277_6_gram9_run0 := by decide +kernel

private theorem box26277_6_gram9_run : box26277_6_gram8_left.bind (run row26277Orientation.signs 16 0x85b7804387b084b0804384b0804384b050b78043b54184b0547080b3b340b140) = box26277_6_gram9_run0 :=
  box26277_6_gram9_run0_eq

private def box26277_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram9_run0 0 0 0 7 (49631669496248) false).map Grid.toRows)
private def box26277_6_gram9_left : Option (Grid 12) := box26277_6_gram9_leftRows.map Grid.ofRows
private theorem box26277_6_gram9_left_eq : splitChild? row26277Orientation.signs box26277_6_gram9_run0 0 0 0 7 (49631669496248) false = box26277_6_gram9_left := by decide +kernel

private def box26277_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram9_run0 0 0 0 7 (49631669496248) true).map Grid.toRows)
private def box26277_6_gram9_right : Option (Grid 12) := box26277_6_gram9_rightRows.map Grid.ofRows
private theorem box26277_6_gram9_right_eq : splitChild? row26277Orientation.signs box26277_6_gram9_run0 0 0 0 7 (49631669496248) true = box26277_6_gram9_right := by decide +kernel

private def box26277_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram9_left.bind (run row26277Orientation.signs 18 0x51b771858143b5418431b140843085b780b781758573804387b084b0b470734071407130))).map Grid.toRows)
private def box26277_6_gram10_run0 : Option (Grid 12) := box26277_6_gram10_run0Rows.map Grid.ofRows
private theorem box26277_6_gram10_run0_eq : (box26277_6_gram9_left.bind (run row26277Orientation.signs 18 0x51b771858143b5418431b140843085b780b781758573804387b084b0b470734071407130)) = box26277_6_gram10_run0 := by decide +kernel

private theorem box26277_6_gram10_run : box26277_6_gram9_left.bind (run row26277Orientation.signs 18 0x51b771858143b5418431b140843085b780b781758573804387b084b0b470734071407130) = box26277_6_gram10_run0 :=
  box26277_6_gram10_run0_eq

def box26277_6_gram10 : Tree 12 := .close 18 0x51b771858143b5418431b140843085b780b781758573804387b084b0b470734071407130
private theorem box26277_6_gram10_checked : box26277_6_gram10.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box26277_6_gram10_run (by decide +kernel)

private def box26277_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram9_right.bind (run row26277Orientation.signs 7 0xb041b410b175b541547071407130))).map Grid.toRows)
private def box26277_6_gram11_run0 : Option (Grid 12) := box26277_6_gram11_run0Rows.map Grid.ofRows
private theorem box26277_6_gram11_run0_eq : (box26277_6_gram9_right.bind (run row26277Orientation.signs 7 0xb041b410b175b541547071407130)) = box26277_6_gram11_run0 := by decide +kernel

private theorem box26277_6_gram11_run : box26277_6_gram9_right.bind (run row26277Orientation.signs 7 0xb041b410b175b541547071407130) = box26277_6_gram11_run0 :=
  box26277_6_gram11_run0_eq

def box26277_6_gram11 : Tree 12 := .close 7 0xb041b410b175b541547071407130
private theorem box26277_6_gram11_checked : box26277_6_gram11.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram9_right = true :=
  Tree.checkToFrom_close_eq box26277_6_gram11_run (by decide +kernel)

def box26277_6_gram9 : Tree 12 := .split 16 0x85b7804387b084b0804384b0804384b050b78043b54184b0547080b3b340b140 0 7 (49631669496248) box26277_6_gram10 box26277_6_gram11
private theorem box26277_6_gram9_checked : box26277_6_gram9.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram8_left = true :=
  Tree.checkToFrom_split_eq box26277_6_gram9_run box26277_6_gram9_left_eq box26277_6_gram9_right_eq box26277_6_gram10_checked box26277_6_gram11_checked

private def box26277_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram8_right.bind (run row26277Orientation.signs 19 0x80b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b080b3b340b140))).map Grid.toRows)
private def box26277_6_gram12_run0 : Option (Grid 12) := box26277_6_gram12_run0Rows.map Grid.ofRows
private theorem box26277_6_gram12_run0_eq : (box26277_6_gram8_right.bind (run row26277Orientation.signs 19 0x80b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b080b3b340b140)) = box26277_6_gram12_run0 := by decide +kernel

private theorem box26277_6_gram12_run : box26277_6_gram8_right.bind (run row26277Orientation.signs 19 0x80b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b080b3b340b140) = box26277_6_gram12_run0 :=
  box26277_6_gram12_run0_eq

private def box26277_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram12_run0 0 0 0 7 (49631669496248) false).map Grid.toRows)
private def box26277_6_gram12_left : Option (Grid 12) := box26277_6_gram12_leftRows.map Grid.ofRows
private theorem box26277_6_gram12_left_eq : splitChild? row26277Orientation.signs box26277_6_gram12_run0 0 0 0 7 (49631669496248) false = box26277_6_gram12_left := by decide +kernel

private def box26277_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram12_run0 0 0 0 7 (49631669496248) true).map Grid.toRows)
private def box26277_6_gram12_right : Option (Grid 12) := box26277_6_gram12_rightRows.map Grid.ofRows
private theorem box26277_6_gram12_right_eq : splitChild? row26277Orientation.signs box26277_6_gram12_run0 0 0 0 7 (49631669496248) true = box26277_6_gram12_right := by decide +kernel

private def box26277_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram12_left.bind (run row26277Orientation.signs 17 0x81758143857187b084b087408430813070b885b780b7804387b084b0b47071407130))).map Grid.toRows)
private def box26277_6_gram13_run0 : Option (Grid 12) := box26277_6_gram13_run0Rows.map Grid.ofRows
private theorem box26277_6_gram13_run0_eq : (box26277_6_gram12_left.bind (run row26277Orientation.signs 17 0x81758143857187b084b087408430813070b885b780b7804387b084b0b47071407130)) = box26277_6_gram13_run0 := by decide +kernel

private theorem box26277_6_gram13_run : box26277_6_gram12_left.bind (run row26277Orientation.signs 17 0x81758143857187b084b087408430813070b885b780b7804387b084b0b47071407130) = box26277_6_gram13_run0 :=
  box26277_6_gram13_run0_eq

def box26277_6_gram13 : Tree 12 := .close 17 0x81758143857187b084b087408430813070b885b780b7804387b084b0b47071407130
private theorem box26277_6_gram13_checked : box26277_6_gram13.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box26277_6_gram13_run (by decide +kernel)

private def box26277_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram12_right.bind (run row26277Orientation.signs 32 0x81b991b891759873975397b1b13093b873b891b893b7b38797b5b1758175b57385738143b34187b09870843073b885b790b7b38797b5b175b5738043b541b34187b084b0b13073b880b7b387b34187b080b7b17580439051b541534187b084b05470b14080b750b7b175917580435471b54187b084b0b4705470734071407130))).map Grid.toRows)
private def box26277_6_gram14_run0 : Option (Grid 12) := box26277_6_gram14_run0Rows.map Grid.ofRows
private theorem box26277_6_gram14_run0_eq : (box26277_6_gram12_right.bind (run row26277Orientation.signs 32 0x81b991b891759873975397b1b13093b873b891b893b7b38797b5b1758175b57385738143b34187b09870843073b885b790b7b38797b5b175b5738043b541b34187b084b0b13073b880b7b387b34187b080b7b17580439051b541534187b084b05470b14080b750b7b175917580435471b54187b084b0b4705470734071407130)) = box26277_6_gram14_run0 := by decide +kernel

private def box26277_6_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram14_run0.bind (run row26277Orientation.signs 32 0x81b991b891759873975397b1b13093b873b891b893b7b38797b5b1758175b57385738143b34187b09870843073b885b790b7b38797b5b175b5738043b541b341))).map Grid.toRows)
private def box26277_6_gram14_run32 : Option (Grid 12) := box26277_6_gram14_run32Rows.map Grid.ofRows
private theorem box26277_6_gram14_run32_eq : (box26277_6_gram14_run0.bind (run row26277Orientation.signs 32 0x81b991b891759873975397b1b13093b873b891b893b7b38797b5b1758175b57385738143b34187b09870843073b885b790b7b38797b5b175b5738043b541b341)) = box26277_6_gram14_run32 := by decide +kernel

private theorem box26277_6_gram14_run : box26277_6_gram12_right.bind (run row26277Orientation.signs 64 0x81b991b891759873975397b1b13093b873b891b893b7b38797b5b1758175b57385738143b34187b09870843073b885b790b7b38797b5b175b5738043b541b34187b084b0b13073b880b7b387b34187b080b7b17580439051b541534187b084b05470b14080b750b7b175917580435471b54187b084b0b4705470734071407130) = box26277_6_gram14_run32 :=
  run_from_eq row26277Orientation.signs 32 32 0x81b991b891759873975397b1b13093b873b891b893b7b38797b5b1758175b57385738143b34187b09870843073b885b790b7b38797b5b175b5738043b541b34187b084b0b13073b880b7b387b34187b080b7b17580439051b541534187b084b05470b14080b750b7b175917580435471b54187b084b0b4705470734071407130 box26277_6_gram14_run0_eq (box26277_6_gram14_run32_eq)

def box26277_6_gram14 : Tree 12 := .close 64 0x81b991b891759873975397b1b13093b873b891b893b7b38797b5b1758175b57385738143b34187b09870843073b885b790b7b38797b5b175b5738043b541b34187b084b0b13073b880b7b387b34187b080b7b17580439051b541534187b084b05470b14080b750b7b175917580435471b54187b084b0b4705470734071407130
private theorem box26277_6_gram14_checked : box26277_6_gram14.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box26277_6_gram14_run (by decide +kernel)

def box26277_6_gram12 : Tree 12 := .split 19 0x80b7804387b084b080b7804387b084b080b7804387b084b080b7804387b084b080b3b340b140 0 7 (49631669496248) box26277_6_gram13 box26277_6_gram14
private theorem box26277_6_gram12_checked : box26277_6_gram12.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box26277_6_gram12_run box26277_6_gram12_left_eq box26277_6_gram12_right_eq box26277_6_gram13_checked box26277_6_gram14_checked

def box26277_6_gram8 : Tree 12 := .split 0 0x0 0 11 (103566768894042) box26277_6_gram9 box26277_6_gram12
private theorem box26277_6_gram8_checked : box26277_6_gram8.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram7_left = true :=
  Tree.checkToFrom_split_eq box26277_6_gram8_run box26277_6_gram8_left_eq box26277_6_gram8_right_eq box26277_6_gram9_checked box26277_6_gram12_checked

private def box26277_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram7_right.bind (run row26277Orientation.signs 6 0x714070323250504154703270))).map Grid.toRows)
private def box26277_6_gram15_run0 : Option (Grid 12) := box26277_6_gram15_run0Rows.map Grid.ofRows
private theorem box26277_6_gram15_run0_eq : (box26277_6_gram7_right.bind (run row26277Orientation.signs 6 0x714070323250504154703270)) = box26277_6_gram15_run0 := by decide +kernel

private theorem box26277_6_gram15_run : box26277_6_gram7_right.bind (run row26277Orientation.signs 6 0x714070323250504154703270) = box26277_6_gram15_run0 :=
  box26277_6_gram15_run0_eq

private def box26277_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram15_run0 0 0 0 11 (103566768894042) false).map Grid.toRows)
private def box26277_6_gram15_left : Option (Grid 12) := box26277_6_gram15_leftRows.map Grid.ofRows
private theorem box26277_6_gram15_left_eq : splitChild? row26277Orientation.signs box26277_6_gram15_run0 0 0 0 11 (103566768894042) false = box26277_6_gram15_left := by decide +kernel

private def box26277_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram15_run0 0 0 0 11 (103566768894042) true).map Grid.toRows)
private def box26277_6_gram15_right : Option (Grid 12) := box26277_6_gram15_rightRows.map Grid.ofRows
private theorem box26277_6_gram15_right_eq : splitChild? row26277Orientation.signs box26277_6_gram15_run0 0 0 0 11 (103566768894042) true = box26277_6_gram15_right := by decide +kernel

private def box26277_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram15_left.bind (run row26277Orientation.signs 17 0x51b771b571b4b5415470b140b41050b7b17571b4b041b140b410b17571b4b541b140))).map Grid.toRows)
private def box26277_6_gram16_run0 : Option (Grid 12) := box26277_6_gram16_run0Rows.map Grid.ofRows
private theorem box26277_6_gram16_run0_eq : (box26277_6_gram15_left.bind (run row26277Orientation.signs 17 0x51b771b571b4b5415470b140b41050b7b17571b4b041b140b410b17571b4b541b140)) = box26277_6_gram16_run0 := by decide +kernel

private theorem box26277_6_gram16_run : box26277_6_gram15_left.bind (run row26277Orientation.signs 17 0x51b771b571b4b5415470b140b41050b7b17571b4b041b140b410b17571b4b541b140) = box26277_6_gram16_run0 :=
  box26277_6_gram16_run0_eq

def box26277_6_gram16 : Tree 12 := .close 17 0x51b771b571b4b5415470b140b41050b7b17571b4b041b140b410b17571b4b541b140
private theorem box26277_6_gram16_checked : box26277_6_gram16.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram15_left = true :=
  Tree.checkToFrom_close_eq box26277_6_gram16_run (by decide +kernel)

private def box26277_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram15_right.bind (run row26277Orientation.signs 4 0x80b3b541b340b140))).map Grid.toRows)
private def box26277_6_gram17_run0 : Option (Grid 12) := box26277_6_gram17_run0Rows.map Grid.ofRows
private theorem box26277_6_gram17_run0_eq : (box26277_6_gram15_right.bind (run row26277Orientation.signs 4 0x80b3b541b340b140)) = box26277_6_gram17_run0 := by decide +kernel

private theorem box26277_6_gram17_run : box26277_6_gram15_right.bind (run row26277Orientation.signs 4 0x80b3b541b340b140) = box26277_6_gram17_run0 :=
  box26277_6_gram17_run0_eq

private def box26277_6_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram17_run0 0 0 0 7 (107025170440231) false).map Grid.toRows)
private def box26277_6_gram17_left : Option (Grid 12) := box26277_6_gram17_leftRows.map Grid.ofRows
private theorem box26277_6_gram17_left_eq : splitChild? row26277Orientation.signs box26277_6_gram17_run0 0 0 0 7 (107025170440231) false = box26277_6_gram17_left := by decide +kernel

private def box26277_6_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram17_run0 0 0 0 7 (107025170440231) true).map Grid.toRows)
private def box26277_6_gram17_right : Option (Grid 12) := box26277_6_gram17_rightRows.map Grid.ofRows
private theorem box26277_6_gram17_right_eq : splitChild? row26277Orientation.signs box26277_6_gram17_run0 0 0 0 7 (107025170440231) true = box26277_6_gram17_right := by decide +kernel

private def box26277_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram17_left.bind (run row26277Orientation.signs 30 0x85b998b59873b573975393b898b793b7b3879785857387b15341b130541085b7b38797b5817387b1b541b341504187b05470541050b7b17573407140))).map Grid.toRows)
private def box26277_6_gram18_run0 : Option (Grid 12) := box26277_6_gram18_run0Rows.map Grid.ofRows
private theorem box26277_6_gram18_run0_eq : (box26277_6_gram17_left.bind (run row26277Orientation.signs 30 0x85b998b59873b573975393b898b793b7b3879785857387b15341b130541085b7b38797b5817387b1b541b341504187b05470541050b7b17573407140)) = box26277_6_gram18_run0 := by decide +kernel

private theorem box26277_6_gram18_run : box26277_6_gram17_left.bind (run row26277Orientation.signs 30 0x85b998b59873b573975393b898b793b7b3879785857387b15341b130541085b7b38797b5817387b1b541b341504187b05470541050b7b17573407140) = box26277_6_gram18_run0 :=
  box26277_6_gram18_run0_eq

def box26277_6_gram18 : Tree 12 := .close 30 0x85b998b59873b573975393b898b793b7b3879785857387b15341b130541085b7b38797b5817387b1b541b341504187b05470541050b7b17573407140
private theorem box26277_6_gram18_checked : box26277_6_gram18.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram17_left = true :=
  Tree.checkToFrom_close_eq box26277_6_gram18_run (by decide +kernel)

private def box26277_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram17_right.bind (run row26277Orientation.signs 32 0x61a991b8a186a143814396b186b1b681987184b0b640a486a38697b5a1659165846386438043b681b54187b084b065406340b140614086106310b17565748073715360725041b4705470764071407320))).map Grid.toRows)
private def box26277_6_gram19_run0 : Option (Grid 12) := box26277_6_gram19_run0Rows.map Grid.ofRows
private theorem box26277_6_gram19_run0_eq : (box26277_6_gram17_right.bind (run row26277Orientation.signs 32 0x61a991b8a186a143814396b186b1b681987184b0b640a486a38697b5a1659165846386438043b681b54187b084b065406340b140614086106310b17565748073715360725041b4705470764071407320)) = box26277_6_gram19_run0 := by decide +kernel

private def box26277_6_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram19_run0.bind (run row26277Orientation.signs 8 0x61a991b8a186a143814396b186b1b681))).map Grid.toRows)
private def box26277_6_gram19_run32 : Option (Grid 12) := box26277_6_gram19_run32Rows.map Grid.ofRows
private theorem box26277_6_gram19_run32_eq : (box26277_6_gram19_run0.bind (run row26277Orientation.signs 8 0x61a991b8a186a143814396b186b1b681)) = box26277_6_gram19_run32 := by decide +kernel

private theorem box26277_6_gram19_run : box26277_6_gram17_right.bind (run row26277Orientation.signs 40 0x61a991b8a186a143814396b186b1b681987184b0b640a486a38697b5a1659165846386438043b681b54187b084b065406340b140614086106310b17565748073715360725041b4705470764071407320) = box26277_6_gram19_run32 :=
  run_from_eq row26277Orientation.signs 32 8 0x61a991b8a186a143814396b186b1b681987184b0b640a486a38697b5a1659165846386438043b681b54187b084b065406340b140614086106310b17565748073715360725041b4705470764071407320 box26277_6_gram19_run0_eq (box26277_6_gram19_run32_eq)

def box26277_6_gram19 : Tree 12 := .close 40 0x61a991b8a186a143814396b186b1b681987184b0b640a486a38697b5a1659165846386438043b681b54187b084b065406340b140614086106310b17565748073715360725041b4705470764071407320
private theorem box26277_6_gram19_checked : box26277_6_gram19.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram17_right = true :=
  Tree.checkToFrom_close_eq box26277_6_gram19_run (by decide +kernel)

def box26277_6_gram17 : Tree 12 := .split 4 0x80b3b541b340b140 0 7 (107025170440231) box26277_6_gram18 box26277_6_gram19
private theorem box26277_6_gram17_checked : box26277_6_gram17.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box26277_6_gram17_run box26277_6_gram17_left_eq box26277_6_gram17_right_eq box26277_6_gram18_checked box26277_6_gram19_checked

def box26277_6_gram15 : Tree 12 := .split 6 0x714070323250504154703270 0 11 (103566768894042) box26277_6_gram16 box26277_6_gram17
private theorem box26277_6_gram15_checked : box26277_6_gram15.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box26277_6_gram15_run box26277_6_gram15_left_eq box26277_6_gram15_right_eq box26277_6_gram16_checked box26277_6_gram17_checked

def box26277_6_gram7 : Tree 12 := .split 2 0xb130b340 0 7 (79199230906519) box26277_6_gram8 box26277_6_gram15
private theorem box26277_6_gram7_checked : box26277_6_gram7.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram6_left = true :=
  Tree.checkToFrom_split_eq box26277_6_gram7_run box26277_6_gram7_left_eq box26277_6_gram7_right_eq box26277_6_gram8_checked box26277_6_gram15_checked

private theorem box26277_6_gram20_run : box26277_6_gram6_right.bind (run row26277Orientation.signs 0 0x0) = box26277_6_gram6_right :=
  run_from_zero row26277Orientation.signs 0 box26277_6_gram6_right

private def box26277_6_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram6_right 0 0 0 7 (79199230906519) false).map Grid.toRows)
private def box26277_6_gram20_left : Option (Grid 12) := box26277_6_gram20_leftRows.map Grid.ofRows
private theorem box26277_6_gram20_left_eq : splitChild? row26277Orientation.signs box26277_6_gram6_right 0 0 0 7 (79199230906519) false = box26277_6_gram20_left := by decide +kernel

private def box26277_6_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram6_right 0 0 0 7 (79199230906519) true).map Grid.toRows)
private def box26277_6_gram20_right : Option (Grid 12) := box26277_6_gram20_rightRows.map Grid.ofRows
private theorem box26277_6_gram20_right_eq : splitChild? row26277Orientation.signs box26277_6_gram6_right 0 0 0 7 (79199230906519) true = box26277_6_gram20_right := by decide +kernel

private theorem box26277_6_gram21_run : box26277_6_gram20_left.bind (run row26277Orientation.signs 0 0x0) = box26277_6_gram20_left :=
  run_from_zero row26277Orientation.signs 0 box26277_6_gram20_left

private def box26277_6_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram20_left 0 0 0 11 (172104879289376) false).map Grid.toRows)
private def box26277_6_gram21_left : Option (Grid 12) := box26277_6_gram21_leftRows.map Grid.ofRows
private theorem box26277_6_gram21_left_eq : splitChild? row26277Orientation.signs box26277_6_gram20_left 0 0 0 11 (172104879289376) false = box26277_6_gram21_left := by decide +kernel

private def box26277_6_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram20_left 0 0 0 11 (172104879289376) true).map Grid.toRows)
private def box26277_6_gram21_right : Option (Grid 12) := box26277_6_gram21_rightRows.map Grid.ofRows
private theorem box26277_6_gram21_right_eq : splitChild? row26277Orientation.signs box26277_6_gram20_left 0 0 0 11 (172104879289376) true = box26277_6_gram21_right := by decide +kernel

private def box26277_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram21_left.bind (run row26277Orientation.signs 9 0x80b787b073b880b787b380b3b340b370b130))).map Grid.toRows)
private def box26277_6_gram22_run0 : Option (Grid 12) := box26277_6_gram22_run0Rows.map Grid.ofRows
private theorem box26277_6_gram22_run0_eq : (box26277_6_gram21_left.bind (run row26277Orientation.signs 9 0x80b787b073b880b787b380b3b340b370b130)) = box26277_6_gram22_run0 := by decide +kernel

private theorem box26277_6_gram22_run : box26277_6_gram21_left.bind (run row26277Orientation.signs 9 0x80b787b073b880b787b380b3b340b370b130) = box26277_6_gram22_run0 :=
  box26277_6_gram22_run0_eq

private def box26277_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram22_run0 0 0 0 7 (49631669496248) false).map Grid.toRows)
private def box26277_6_gram22_left : Option (Grid 12) := box26277_6_gram22_leftRows.map Grid.ofRows
private theorem box26277_6_gram22_left_eq : splitChild? row26277Orientation.signs box26277_6_gram22_run0 0 0 0 7 (49631669496248) false = box26277_6_gram22_left := by decide +kernel

private def box26277_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram22_run0 0 0 0 7 (49631669496248) true).map Grid.toRows)
private def box26277_6_gram22_right : Option (Grid 12) := box26277_6_gram22_rightRows.map Grid.ofRows
private theorem box26277_6_gram22_right_eq : splitChild? row26277Orientation.signs box26277_6_gram22_run0 0 0 0 7 (49631669496248) true = box26277_6_gram22_right := by decide +kernel

private def box26277_6_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram22_left.bind (run row26277Orientation.signs 4 0x70b8873080b787b0))).map Grid.toRows)
private def box26277_6_gram23_run0 : Option (Grid 12) := box26277_6_gram23_run0Rows.map Grid.ofRows
private theorem box26277_6_gram23_run0_eq : (box26277_6_gram22_left.bind (run row26277Orientation.signs 4 0x70b8873080b787b0)) = box26277_6_gram23_run0 := by decide +kernel

private theorem box26277_6_gram23_run : box26277_6_gram22_left.bind (run row26277Orientation.signs 4 0x70b8873080b787b0) = box26277_6_gram23_run0 :=
  box26277_6_gram23_run0_eq

def box26277_6_gram23 : Tree 12 := .close 4 0x70b8873080b787b0
private theorem box26277_6_gram23_checked : box26277_6_gram23.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram22_left = true :=
  Tree.checkToFrom_close_eq box26277_6_gram23_run (by decide +kernel)

private def box26277_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram22_right.bind (run row26277Orientation.signs 26 0x30b880b7804387b084b08740843080b7804387b084b080b7804387b084b080b7804384b187b0b340b14080b7847387b0b4707340))).map Grid.toRows)
private def box26277_6_gram24_run0 : Option (Grid 12) := box26277_6_gram24_run0Rows.map Grid.ofRows
private theorem box26277_6_gram24_run0_eq : (box26277_6_gram22_right.bind (run row26277Orientation.signs 26 0x30b880b7804387b084b08740843080b7804387b084b080b7804387b084b080b7804384b187b0b340b14080b7847387b0b4707340)) = box26277_6_gram24_run0 := by decide +kernel

private theorem box26277_6_gram24_run : box26277_6_gram22_right.bind (run row26277Orientation.signs 26 0x30b880b7804387b084b08740843080b7804387b084b080b7804387b084b080b7804384b187b0b340b14080b7847387b0b4707340) = box26277_6_gram24_run0 :=
  box26277_6_gram24_run0_eq

def box26277_6_gram24 : Tree 12 := .close 26 0x30b880b7804387b084b08740843080b7804387b084b080b7804387b084b080b7804384b187b0b340b14080b7847387b0b4707340
private theorem box26277_6_gram24_checked : box26277_6_gram24.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram22_right = true :=
  Tree.checkToFrom_close_eq box26277_6_gram24_run (by decide +kernel)

def box26277_6_gram22 : Tree 12 := .split 9 0x80b787b073b880b787b380b3b340b370b130 0 7 (49631669496248) box26277_6_gram23 box26277_6_gram24
private theorem box26277_6_gram22_checked : box26277_6_gram22.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram21_left = true :=
  Tree.checkToFrom_split_eq box26277_6_gram22_run box26277_6_gram22_left_eq box26277_6_gram22_right_eq box26277_6_gram23_checked box26277_6_gram24_checked

private theorem box26277_6_gram25_run : box26277_6_gram21_right.bind (run row26277Orientation.signs 0 0x0) = box26277_6_gram21_right :=
  run_from_zero row26277Orientation.signs 0 box26277_6_gram21_right

private def box26277_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram21_right 0 0 0 7 (49631669496248) false).map Grid.toRows)
private def box26277_6_gram25_left : Option (Grid 12) := box26277_6_gram25_leftRows.map Grid.ofRows
private theorem box26277_6_gram25_left_eq : splitChild? row26277Orientation.signs box26277_6_gram21_right 0 0 0 7 (49631669496248) false = box26277_6_gram25_left := by decide +kernel

private def box26277_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram21_right 0 0 0 7 (49631669496248) true).map Grid.toRows)
private def box26277_6_gram25_right : Option (Grid 12) := box26277_6_gram25_rightRows.map Grid.ofRows
private theorem box26277_6_gram25_right_eq : splitChild? row26277Orientation.signs box26277_6_gram21_right 0 0 0 7 (49631669496248) true = box26277_6_gram25_right := by decide +kernel

private def box26277_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram25_left.bind (run row26277Orientation.signs 14 0x70b880b7807387b282b1b140b13082b7b370b2702170734071407130))).map Grid.toRows)
private def box26277_6_gram26_run0 : Option (Grid 12) := box26277_6_gram26_run0Rows.map Grid.ofRows
private theorem box26277_6_gram26_run0_eq : (box26277_6_gram25_left.bind (run row26277Orientation.signs 14 0x70b880b7807387b282b1b140b13082b7b370b2702170734071407130)) = box26277_6_gram26_run0 := by decide +kernel

private theorem box26277_6_gram26_run : box26277_6_gram25_left.bind (run row26277Orientation.signs 14 0x70b880b7807387b282b1b140b13082b7b370b2702170734071407130) = box26277_6_gram26_run0 :=
  box26277_6_gram26_run0_eq

def box26277_6_gram26 : Tree 12 := .close 14 0x70b880b7807387b282b1b140b13082b7b370b2702170734071407130
private theorem box26277_6_gram26_checked : box26277_6_gram26.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram25_left = true :=
  Tree.checkToFrom_close_eq box26277_6_gram26_run (by decide +kernel)

private def box26277_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram25_right.bind (run row26277Orientation.signs 7 0x80b773b8b340b370217071407130))).map Grid.toRows)
private def box26277_6_gram27_run0 : Option (Grid 12) := box26277_6_gram27_run0Rows.map Grid.ofRows
private theorem box26277_6_gram27_run0_eq : (box26277_6_gram25_right.bind (run row26277Orientation.signs 7 0x80b773b8b340b370217071407130)) = box26277_6_gram27_run0 := by decide +kernel

private theorem box26277_6_gram27_run : box26277_6_gram25_right.bind (run row26277Orientation.signs 7 0x80b773b8b340b370217071407130) = box26277_6_gram27_run0 :=
  box26277_6_gram27_run0_eq

private def box26277_6_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram27_run0 0 0 0 11 (189239406888209) false).map Grid.toRows)
private def box26277_6_gram27_left : Option (Grid 12) := box26277_6_gram27_leftRows.map Grid.ofRows
private theorem box26277_6_gram27_left_eq : splitChild? row26277Orientation.signs box26277_6_gram27_run0 0 0 0 11 (189239406888209) false = box26277_6_gram27_left := by decide +kernel

private def box26277_6_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram27_run0 0 0 0 11 (189239406888209) true).map Grid.toRows)
private def box26277_6_gram27_right : Option (Grid 12) := box26277_6_gram27_rightRows.map Grid.ofRows
private theorem box26277_6_gram27_right_eq : splitChild? row26277Orientation.signs box26277_6_gram27_run0 0 0 0 11 (189239406888209) true = box26277_6_gram27_right := by decide +kernel

private def box26277_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram27_left.bind (run row26277Orientation.signs 11 0x30b7b387704387b0b370873073b880b787b380b3b340))).map Grid.toRows)
private def box26277_6_gram28_run0 : Option (Grid 12) := box26277_6_gram28_run0Rows.map Grid.ofRows
private theorem box26277_6_gram28_run0_eq : (box26277_6_gram27_left.bind (run row26277Orientation.signs 11 0x30b7b387704387b0b370873073b880b787b380b3b340)) = box26277_6_gram28_run0 := by decide +kernel

private theorem box26277_6_gram28_run : box26277_6_gram27_left.bind (run row26277Orientation.signs 11 0x30b7b387704387b0b370873073b880b787b380b3b340) = box26277_6_gram28_run0 :=
  box26277_6_gram28_run0_eq

def box26277_6_gram28 : Tree 12 := .close 11 0x30b7b387704387b0b370873073b880b787b380b3b340
private theorem box26277_6_gram28_checked : box26277_6_gram28.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram27_left = true :=
  Tree.checkToFrom_close_eq box26277_6_gram28_run (by decide +kernel)

private def box26277_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram27_right.bind (run row26277Orientation.signs 12 0xb28787b382b18730b13073b882b780b787b382b0b270b340))).map Grid.toRows)
private def box26277_6_gram29_run0 : Option (Grid 12) := box26277_6_gram29_run0Rows.map Grid.ofRows
private theorem box26277_6_gram29_run0_eq : (box26277_6_gram27_right.bind (run row26277Orientation.signs 12 0xb28787b382b18730b13073b882b780b787b382b0b270b340)) = box26277_6_gram29_run0 := by decide +kernel

private theorem box26277_6_gram29_run : box26277_6_gram27_right.bind (run row26277Orientation.signs 12 0xb28787b382b18730b13073b882b780b787b382b0b270b340) = box26277_6_gram29_run0 :=
  box26277_6_gram29_run0_eq

def box26277_6_gram29 : Tree 12 := .close 12 0xb28787b382b18730b13073b882b780b787b382b0b270b340
private theorem box26277_6_gram29_checked : box26277_6_gram29.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram27_right = true :=
  Tree.checkToFrom_close_eq box26277_6_gram29_run (by decide +kernel)

def box26277_6_gram27 : Tree 12 := .split 7 0x80b773b8b340b370217071407130 0 11 (189239406888209) box26277_6_gram28 box26277_6_gram29
private theorem box26277_6_gram27_checked : box26277_6_gram27.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram25_right = true :=
  Tree.checkToFrom_split_eq box26277_6_gram27_run box26277_6_gram27_left_eq box26277_6_gram27_right_eq box26277_6_gram28_checked box26277_6_gram29_checked

def box26277_6_gram25 : Tree 12 := .split 0 0x0 0 7 (49631669496248) box26277_6_gram26 box26277_6_gram27
private theorem box26277_6_gram25_checked : box26277_6_gram25.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram21_right = true :=
  Tree.checkToFrom_split_eq box26277_6_gram25_run box26277_6_gram25_left_eq box26277_6_gram25_right_eq box26277_6_gram26_checked box26277_6_gram27_checked

def box26277_6_gram21 : Tree 12 := .split 0 0x0 0 11 (172104879289376) box26277_6_gram22 box26277_6_gram25
private theorem box26277_6_gram21_checked : box26277_6_gram21.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram20_left = true :=
  Tree.checkToFrom_split_eq box26277_6_gram21_run box26277_6_gram21_left_eq box26277_6_gram21_right_eq box26277_6_gram22_checked box26277_6_gram25_checked

private def box26277_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram20_right.bind (run row26277Orientation.signs 3 0x703254707640))).map Grid.toRows)
private def box26277_6_gram30_run0 : Option (Grid 12) := box26277_6_gram30_run0Rows.map Grid.ofRows
private theorem box26277_6_gram30_run0_eq : (box26277_6_gram20_right.bind (run row26277Orientation.signs 3 0x703254707640)) = box26277_6_gram30_run0 := by decide +kernel

private theorem box26277_6_gram30_run : box26277_6_gram20_right.bind (run row26277Orientation.signs 3 0x703254707640) = box26277_6_gram30_run0 :=
  box26277_6_gram30_run0_eq

private def box26277_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram30_run0 0 0 0 11 (172104879289376) false).map Grid.toRows)
private def box26277_6_gram30_left : Option (Grid 12) := box26277_6_gram30_leftRows.map Grid.ofRows
private theorem box26277_6_gram30_left_eq : splitChild? row26277Orientation.signs box26277_6_gram30_run0 0 0 0 11 (172104879289376) false = box26277_6_gram30_left := by decide +kernel

private def box26277_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram30_run0 0 0 0 11 (172104879289376) true).map Grid.toRows)
private def box26277_6_gram30_right : Option (Grid 12) := box26277_6_gram30_rightRows.map Grid.ofRows
private theorem box26277_6_gram30_right_eq : splitChild? row26277Orientation.signs box26277_6_gram30_run0 0 0 0 11 (172104879289376) true = box26277_6_gram30_right := by decide +kernel

private def box26277_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram30_left.bind (run row26277Orientation.signs 13 0x70323270b6727032327073b880b3b273b340b541b341b140b130))).map Grid.toRows)
private def box26277_6_gram31_run0 : Option (Grid 12) := box26277_6_gram31_run0Rows.map Grid.ofRows
private theorem box26277_6_gram31_run0_eq : (box26277_6_gram30_left.bind (run row26277Orientation.signs 13 0x70323270b6727032327073b880b3b273b340b541b341b140b130)) = box26277_6_gram31_run0 := by decide +kernel

private theorem box26277_6_gram31_run : box26277_6_gram30_left.bind (run row26277Orientation.signs 13 0x70323270b6727032327073b880b3b273b340b541b341b140b130) = box26277_6_gram31_run0 :=
  box26277_6_gram31_run0_eq

private def box26277_6_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram31_run0 0 0 0 7 (106881364447790) false).map Grid.toRows)
private def box26277_6_gram31_left : Option (Grid 12) := box26277_6_gram31_leftRows.map Grid.ofRows
private theorem box26277_6_gram31_left_eq : splitChild? row26277Orientation.signs box26277_6_gram31_run0 0 0 0 7 (106881364447790) false = box26277_6_gram31_left := by decide +kernel

private def box26277_6_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram31_run0 0 0 0 7 (106881364447790) true).map Grid.toRows)
private def box26277_6_gram31_right : Option (Grid 12) := box26277_6_gram31_rightRows.map Grid.ofRows
private theorem box26277_6_gram31_right_eq : splitChild? row26277Orientation.signs box26277_6_gram31_run0 0 0 0 7 (106881364447790) true = box26277_6_gram31_right := by decide +kernel

private def box26277_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram31_left.bind (run row26277Orientation.signs 15 0x80b7b387807387b186b153415041b640b17584736072547187b073407140))).map Grid.toRows)
private def box26277_6_gram32_run0 : Option (Grid 12) := box26277_6_gram32_run0Rows.map Grid.ofRows
private theorem box26277_6_gram32_run0_eq : (box26277_6_gram31_left.bind (run row26277Orientation.signs 15 0x80b7b387807387b186b153415041b640b17584736072547187b073407140)) = box26277_6_gram32_run0 := by decide +kernel

private theorem box26277_6_gram32_run : box26277_6_gram31_left.bind (run row26277Orientation.signs 15 0x80b7b387807387b186b153415041b640b17584736072547187b073407140) = box26277_6_gram32_run0 :=
  box26277_6_gram32_run0_eq

private def box26277_6_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram32_run0 0 0 0 11 (154970351690542) false).map Grid.toRows)
private def box26277_6_gram32_left : Option (Grid 12) := box26277_6_gram32_leftRows.map Grid.ofRows
private theorem box26277_6_gram32_left_eq : splitChild? row26277Orientation.signs box26277_6_gram32_run0 0 0 0 11 (154970351690542) false = box26277_6_gram32_left := by decide +kernel

private def box26277_6_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram32_run0 0 0 0 11 (154970351690542) true).map Grid.toRows)
private def box26277_6_gram32_right : Option (Grid 12) := box26277_6_gram32_rightRows.map Grid.ofRows
private theorem box26277_6_gram32_right_eq : splitChild? row26277Orientation.signs box26277_6_gram32_run0 0 0 0 11 (154970351690542) true = box26277_6_gram32_right := by decide +kernel

private def box26277_6_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram32_left.bind (run row26277Orientation.signs 32 0x86a996a898b5b573857387b186b1985096509840b640654085b794b790b7b387908790a697b5a0846574a083b57385738143804387b184b08430b13073b880b7b387a4868143804387b186b194b1b681b54184b0b470b640b3408430b130))).map Grid.toRows)
private def box26277_6_gram33_run0 : Option (Grid 12) := box26277_6_gram33_run0Rows.map Grid.ofRows
private theorem box26277_6_gram33_run0_eq : (box26277_6_gram32_left.bind (run row26277Orientation.signs 32 0x86a996a898b5b573857387b186b1985096509840b640654085b794b790b7b387908790a697b5a0846574a083b57385738143804387b184b08430b13073b880b7b387a4868143804387b186b194b1b681b54184b0b470b640b3408430b130)) = box26277_6_gram33_run0 := by decide +kernel

private def box26277_6_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram33_run0.bind (run row26277Orientation.signs 15 0x86a996a898b5b573857387b186b1985096509840b640654085b794b790b7))).map Grid.toRows)
private def box26277_6_gram33_run32 : Option (Grid 12) := box26277_6_gram33_run32Rows.map Grid.ofRows
private theorem box26277_6_gram33_run32_eq : (box26277_6_gram33_run0.bind (run row26277Orientation.signs 15 0x86a996a898b5b573857387b186b1985096509840b640654085b794b790b7)) = box26277_6_gram33_run32 := by decide +kernel

private theorem box26277_6_gram33_run : box26277_6_gram32_left.bind (run row26277Orientation.signs 47 0x86a996a898b5b573857387b186b1985096509840b640654085b794b790b7b387908790a697b5a0846574a083b57385738143804387b184b08430b13073b880b7b387a4868143804387b186b194b1b681b54184b0b470b640b3408430b130) = box26277_6_gram33_run32 :=
  run_from_eq row26277Orientation.signs 32 15 0x86a996a898b5b573857387b186b1985096509840b640654085b794b790b7b387908790a697b5a0846574a083b57385738143804387b184b08430b13073b880b7b387a4868143804387b186b194b1b681b54184b0b470b640b3408430b130 box26277_6_gram33_run0_eq (box26277_6_gram33_run32_eq)

def box26277_6_gram33 : Tree 12 := .close 47 0x86a996a898b5b573857387b186b1985096509840b640654085b794b790b7b387908790a697b5a0846574a083b57385738143804387b184b08430b13073b880b7b387a4868143804387b186b194b1b681b54184b0b470b640b3408430b130
private theorem box26277_6_gram33_checked : box26277_6_gram33.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram32_left = true :=
  Tree.checkToFrom_close_eq box26277_6_gram33_run (by decide +kernel)

private def box26277_6_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram32_right.bind (run row26277Orientation.signs 9 0x80b78740843080b780b387b1b340b140b130))).map Grid.toRows)
private def box26277_6_gram34_run0 : Option (Grid 12) := box26277_6_gram34_run0Rows.map Grid.ofRows
private theorem box26277_6_gram34_run0_eq : (box26277_6_gram32_right.bind (run row26277Orientation.signs 9 0x80b78740843080b780b387b1b340b140b130)) = box26277_6_gram34_run0 := by decide +kernel

private theorem box26277_6_gram34_run : box26277_6_gram32_right.bind (run row26277Orientation.signs 9 0x80b78740843080b780b387b1b340b140b130) = box26277_6_gram34_run0 :=
  box26277_6_gram34_run0_eq

def box26277_6_gram34 : Tree 12 := .close 9 0x80b78740843080b780b387b1b340b140b130
private theorem box26277_6_gram34_checked : box26277_6_gram34.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram32_right = true :=
  Tree.checkToFrom_close_eq box26277_6_gram34_run (by decide +kernel)

def box26277_6_gram32 : Tree 12 := .split 15 0x80b7b387807387b186b153415041b640b17584736072547187b073407140 0 11 (154970351690542) box26277_6_gram33 box26277_6_gram34
private theorem box26277_6_gram32_checked : box26277_6_gram32.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram31_left = true :=
  Tree.checkToFrom_split_eq box26277_6_gram32_run box26277_6_gram32_left_eq box26277_6_gram32_right_eq box26277_6_gram33_checked box26277_6_gram34_checked

private def box26277_6_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram31_right.bind (run row26277Orientation.signs 32 0x90a6a09590b49053a5629371a06194609650714093b891b8b3879087a285b1759075a165916590b4736480b385738273527381739753703287b198713250764065406140b13093b885b793b7b38797b591657364b5738173607287b1987176406540634071406140b130a5b9b38797b591657364527381736072703287b13250764065407340634071406140b530b1306310b38765745273817371536072703287b15341504187b054703270764071407320))).map Grid.toRows)
private def box26277_6_gram35_run0 : Option (Grid 12) := box26277_6_gram35_run0Rows.map Grid.ofRows
private theorem box26277_6_gram35_run0_eq : (box26277_6_gram31_right.bind (run row26277Orientation.signs 32 0x90a6a09590b49053a5629371a06194609650714093b891b8b3879087a285b1759075a165916590b4736480b385738273527381739753703287b198713250764065406140b13093b885b793b7b38797b591657364b5738173607287b1987176406540634071406140b130a5b9b38797b591657364527381736072703287b13250764065407340634071406140b530b1306310b38765745273817371536072703287b15341504187b054703270764071407320)) = box26277_6_gram35_run0 := by decide +kernel

private def box26277_6_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram35_run0.bind (run row26277Orientation.signs 32 0x90a6a09590b49053a5629371a06194609650714093b891b8b3879087a285b1759075a165916590b4736480b385738273527381739753703287b198713250764065406140b13093b885b793b7b38797b591657364b5738173607287b1987176406540634071406140b130a5b9b38797b59165))).map Grid.toRows)
private def box26277_6_gram35_run32 : Option (Grid 12) := box26277_6_gram35_run32Rows.map Grid.ofRows
private theorem box26277_6_gram35_run32_eq : (box26277_6_gram35_run0.bind (run row26277Orientation.signs 32 0x90a6a09590b49053a5629371a06194609650714093b891b8b3879087a285b1759075a165916590b4736480b385738273527381739753703287b198713250764065406140b13093b885b793b7b38797b591657364b5738173607287b1987176406540634071406140b130a5b9b38797b59165)) = box26277_6_gram35_run32 := by decide +kernel

private def box26277_6_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram35_run32.bind (run row26277Orientation.signs 25 0x90a6a09590b49053a5629371a06194609650714093b891b8b3879087a285b1759075a165916590b4736480b3857382735273))).map Grid.toRows)
private def box26277_6_gram35_run64 : Option (Grid 12) := box26277_6_gram35_run64Rows.map Grid.ofRows
private theorem box26277_6_gram35_run64_eq : (box26277_6_gram35_run32.bind (run row26277Orientation.signs 25 0x90a6a09590b49053a5629371a06194609650714093b891b8b3879087a285b1759075a165916590b4736480b3857382735273)) = box26277_6_gram35_run64 := by decide +kernel

private theorem box26277_6_gram35_run : box26277_6_gram31_right.bind (run row26277Orientation.signs 89 0x90a6a09590b49053a5629371a06194609650714093b891b8b3879087a285b1759075a165916590b4736480b385738273527381739753703287b198713250764065406140b13093b885b793b7b38797b591657364b5738173607287b1987176406540634071406140b130a5b9b38797b591657364527381736072703287b13250764065407340634071406140b530b1306310b38765745273817371536072703287b15341504187b054703270764071407320) = box26277_6_gram35_run64 :=
  run_from_eq row26277Orientation.signs 32 57 0x90a6a09590b49053a5629371a06194609650714093b891b8b3879087a285b1759075a165916590b4736480b385738273527381739753703287b198713250764065406140b13093b885b793b7b38797b591657364b5738173607287b1987176406540634071406140b130a5b9b38797b591657364527381736072703287b13250764065407340634071406140b530b1306310b38765745273817371536072703287b15341504187b054703270764071407320 box26277_6_gram35_run0_eq (run_from_eq row26277Orientation.signs 32 25 0x90a6a09590b49053a5629371a06194609650714093b891b8b3879087a285b1759075a165916590b4736480b385738273527381739753703287b198713250764065406140b13093b885b793b7b38797b591657364b5738173607287b1987176406540634071406140b130a5b9b38797b59165 box26277_6_gram35_run32_eq (box26277_6_gram35_run64_eq))

def box26277_6_gram35 : Tree 12 := .close 89 0x90a6a09590b49053a5629371a06194609650714093b891b8b3879087a285b1759075a165916590b4736480b385738273527381739753703287b198713250764065406140b13093b885b793b7b38797b591657364b5738173607287b1987176406540634071406140b130a5b9b38797b591657364527381736072703287b13250764065407340634071406140b530b1306310b38765745273817371536072703287b15341504187b054703270764071407320
private theorem box26277_6_gram35_checked : box26277_6_gram35.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram31_right = true :=
  Tree.checkToFrom_close_eq box26277_6_gram35_run (by decide +kernel)

def box26277_6_gram31 : Tree 12 := .split 13 0x70323270b6727032327073b880b3b273b340b541b341b140b130 0 7 (106881364447790) box26277_6_gram32 box26277_6_gram35
private theorem box26277_6_gram31_checked : box26277_6_gram31.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram30_left = true :=
  Tree.checkToFrom_split_eq box26277_6_gram31_run box26277_6_gram31_left_eq box26277_6_gram31_right_eq box26277_6_gram32_checked box26277_6_gram35_checked

private theorem box26277_6_gram36_run : box26277_6_gram30_right.bind (run row26277Orientation.signs 0 0x0) = box26277_6_gram30_right :=
  run_from_zero row26277Orientation.signs 0 box26277_6_gram30_right

private def box26277_6_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram30_right 0 0 0 7 (107025170440231) false).map Grid.toRows)
private def box26277_6_gram36_left : Option (Grid 12) := box26277_6_gram36_leftRows.map Grid.ofRows
private theorem box26277_6_gram36_left_eq : splitChild? row26277Orientation.signs box26277_6_gram30_right 0 0 0 7 (107025170440231) false = box26277_6_gram36_left := by decide +kernel

private def box26277_6_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram30_right 0 0 0 7 (107025170440231) true).map Grid.toRows)
private def box26277_6_gram36_right : Option (Grid 12) := box26277_6_gram36_rightRows.map Grid.ofRows
private theorem box26277_6_gram36_right_eq : splitChild? row26277Orientation.signs box26277_6_gram30_right 0 0 0 7 (107025170440231) true = box26277_6_gram36_right := by decide +kernel

private def box26277_6_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram36_left.bind (run row26277Orientation.signs 8 0x80b787b3b3402130b370327073407140))).map Grid.toRows)
private def box26277_6_gram37_run0 : Option (Grid 12) := box26277_6_gram37_run0Rows.map Grid.ofRows
private theorem box26277_6_gram37_run0_eq : (box26277_6_gram36_left.bind (run row26277Orientation.signs 8 0x80b787b3b3402130b370327073407140)) = box26277_6_gram37_run0 := by decide +kernel

private theorem box26277_6_gram37_run : box26277_6_gram36_left.bind (run row26277Orientation.signs 8 0x80b787b3b3402130b370327073407140) = box26277_6_gram37_run0 :=
  box26277_6_gram37_run0_eq

private def box26277_6_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram37_run0 0 0 0 11 (189239406888209) false).map Grid.toRows)
private def box26277_6_gram37_left : Option (Grid 12) := box26277_6_gram37_leftRows.map Grid.ofRows
private theorem box26277_6_gram37_left_eq : splitChild? row26277Orientation.signs box26277_6_gram37_run0 0 0 0 11 (189239406888209) false = box26277_6_gram37_left := by decide +kernel

private def box26277_6_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26277Orientation.signs box26277_6_gram37_run0 0 0 0 11 (189239406888209) true).map Grid.toRows)
private def box26277_6_gram37_right : Option (Grid 12) := box26277_6_gram37_rightRows.map Grid.ofRows
private theorem box26277_6_gram37_right_eq : splitChild? row26277Orientation.signs box26277_6_gram37_run0 0 0 0 11 (189239406888209) true = box26277_6_gram37_right := by decide +kernel

private def box26277_6_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram37_left.bind (run row26277Orientation.signs 13 0xb38787b1b340b140873073b880b787b187b0b470b340b140b130))).map Grid.toRows)
private def box26277_6_gram38_run0 : Option (Grid 12) := box26277_6_gram38_run0Rows.map Grid.ofRows
private theorem box26277_6_gram38_run0_eq : (box26277_6_gram37_left.bind (run row26277Orientation.signs 13 0xb38787b1b340b140873073b880b787b187b0b470b340b140b130)) = box26277_6_gram38_run0 := by decide +kernel

private theorem box26277_6_gram38_run : box26277_6_gram37_left.bind (run row26277Orientation.signs 13 0xb38787b1b340b140873073b880b787b187b0b470b340b140b130) = box26277_6_gram38_run0 :=
  box26277_6_gram38_run0_eq

def box26277_6_gram38 : Tree 12 := .close 13 0xb38787b1b340b140873073b880b787b187b0b470b340b140b130
private theorem box26277_6_gram38_checked : box26277_6_gram38.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram37_left = true :=
  Tree.checkToFrom_close_eq box26277_6_gram38_run (by decide +kernel)

private def box26277_6_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram37_right.bind (run row26277Orientation.signs 17 0x70b880b787b380b3873282b182b0b3703270b14073b882b780b7b470b270b340b130))).map Grid.toRows)
private def box26277_6_gram39_run0 : Option (Grid 12) := box26277_6_gram39_run0Rows.map Grid.ofRows
private theorem box26277_6_gram39_run0_eq : (box26277_6_gram37_right.bind (run row26277Orientation.signs 17 0x70b880b787b380b3873282b182b0b3703270b14073b882b780b7b470b270b340b130)) = box26277_6_gram39_run0 := by decide +kernel

private theorem box26277_6_gram39_run : box26277_6_gram37_right.bind (run row26277Orientation.signs 17 0x70b880b787b380b3873282b182b0b3703270b14073b882b780b7b470b270b340b130) = box26277_6_gram39_run0 :=
  box26277_6_gram39_run0_eq

def box26277_6_gram39 : Tree 12 := .close 17 0x70b880b787b380b3873282b182b0b3703270b14073b882b780b7b470b270b340b130
private theorem box26277_6_gram39_checked : box26277_6_gram39.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram37_right = true :=
  Tree.checkToFrom_close_eq box26277_6_gram39_run (by decide +kernel)

def box26277_6_gram37 : Tree 12 := .split 8 0x80b787b3b3402130b370327073407140 0 11 (189239406888209) box26277_6_gram38 box26277_6_gram39
private theorem box26277_6_gram37_checked : box26277_6_gram37.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram36_left = true :=
  Tree.checkToFrom_split_eq box26277_6_gram37_run box26277_6_gram37_left_eq box26277_6_gram37_right_eq box26277_6_gram38_checked box26277_6_gram39_checked

private def box26277_6_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram36_right.bind (run row26277Orientation.signs 32 0x90a6a095907590b497539653a5629371a06193b891b894b7b38797b5a285a265a16591657364b573827352738173853287b19871325076406540634071406140b130a5b985b793b782b7b38797b591657364b573527381736072b532703287b1325076406540634071406140b230b130b387b28773648273527381736072703287b1325076406340b130b387736452738173607287b1764063407140b130b3876072703287b132507640736452736072873282b18261b270764063407140614021306072703286b1b6813250b6407640b340b140b130b320631065747153b67260727032534150415470b270327076407320))).map Grid.toRows)
private def box26277_6_gram40_run0 : Option (Grid 12) := box26277_6_gram40_run0Rows.map Grid.ofRows
private theorem box26277_6_gram40_run0_eq : (box26277_6_gram36_right.bind (run row26277Orientation.signs 32 0x90a6a095907590b497539653a5629371a06193b891b894b7b38797b5a285a265a16591657364b573827352738173853287b19871325076406540634071406140b130a5b985b793b782b7b38797b591657364b573527381736072b532703287b1325076406540634071406140b230b130b387b28773648273527381736072703287b1325076406340b130b387736452738173607287b1764063407140b130b3876072703287b132507640736452736072873282b18261b270764063407140614021306072703286b1b6813250b6407640b340b140b130b320631065747153b67260727032534150415470b270327076407320)) = box26277_6_gram40_run0 := by decide +kernel

private def box26277_6_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram40_run0.bind (run row26277Orientation.signs 32 0x90a6a095907590b497539653a5629371a06193b891b894b7b38797b5a285a265a16591657364b573827352738173853287b19871325076406540634071406140b130a5b985b793b782b7b38797b591657364b573527381736072b532703287b1325076406540634071406140b230b130b387b28773648273527381736072703287b1325076406340b130b387736452738173607287b1764063407140b130b3876072703287b1325076407364527360728732))).map Grid.toRows)
private def box26277_6_gram40_run32 : Option (Grid 12) := box26277_6_gram40_run32Rows.map Grid.ofRows
private theorem box26277_6_gram40_run32_eq : (box26277_6_gram40_run0.bind (run row26277Orientation.signs 32 0x90a6a095907590b497539653a5629371a06193b891b894b7b38797b5a285a265a16591657364b573827352738173853287b19871325076406540634071406140b130a5b985b793b782b7b38797b591657364b573527381736072b532703287b1325076406540634071406140b230b130b387b28773648273527381736072703287b1325076406340b130b387736452738173607287b1764063407140b130b3876072703287b1325076407364527360728732)) = box26277_6_gram40_run32 := by decide +kernel

private def box26277_6_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram40_run32.bind (run row26277Orientation.signs 32 0x90a6a095907590b497539653a5629371a06193b891b894b7b38797b5a285a265a16591657364b573827352738173853287b19871325076406540634071406140b130a5b985b793b782b7b38797b591657364b573527381736072b532703287b1325076406540634071406140b230b130b387))).map Grid.toRows)
private def box26277_6_gram40_run64 : Option (Grid 12) := box26277_6_gram40_run64Rows.map Grid.ofRows
private theorem box26277_6_gram40_run64_eq : (box26277_6_gram40_run32.bind (run row26277Orientation.signs 32 0x90a6a095907590b497539653a5629371a06193b891b894b7b38797b5a285a265a16591657364b573827352738173853287b19871325076406540634071406140b130a5b985b793b782b7b38797b591657364b573527381736072b532703287b1325076406540634071406140b230b130b387)) = box26277_6_gram40_run64 := by decide +kernel

private def box26277_6_gram40_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26277_6_gram40_run64.bind (run row26277Orientation.signs 25 0x90a6a095907590b497539653a5629371a06193b891b894b7b38797b5a285a265a16591657364b573827352738173853287b1))).map Grid.toRows)
private def box26277_6_gram40_run96 : Option (Grid 12) := box26277_6_gram40_run96Rows.map Grid.ofRows
private theorem box26277_6_gram40_run96_eq : (box26277_6_gram40_run64.bind (run row26277Orientation.signs 25 0x90a6a095907590b497539653a5629371a06193b891b894b7b38797b5a285a265a16591657364b573827352738173853287b1)) = box26277_6_gram40_run96 := by decide +kernel

private theorem box26277_6_gram40_run : box26277_6_gram36_right.bind (run row26277Orientation.signs 121 0x90a6a095907590b497539653a5629371a06193b891b894b7b38797b5a285a265a16591657364b573827352738173853287b19871325076406540634071406140b130a5b985b793b782b7b38797b591657364b573527381736072b532703287b1325076406540634071406140b230b130b387b28773648273527381736072703287b1325076406340b130b387736452738173607287b1764063407140b130b3876072703287b132507640736452736072873282b18261b270764063407140614021306072703286b1b6813250b6407640b340b140b130b320631065747153b67260727032534150415470b270327076407320) = box26277_6_gram40_run96 :=
  run_from_eq row26277Orientation.signs 32 89 0x90a6a095907590b497539653a5629371a06193b891b894b7b38797b5a285a265a16591657364b573827352738173853287b19871325076406540634071406140b130a5b985b793b782b7b38797b591657364b573527381736072b532703287b1325076406540634071406140b230b130b387b28773648273527381736072703287b1325076406340b130b387736452738173607287b1764063407140b130b3876072703287b132507640736452736072873282b18261b270764063407140614021306072703286b1b6813250b6407640b340b140b130b320631065747153b67260727032534150415470b270327076407320 box26277_6_gram40_run0_eq (run_from_eq row26277Orientation.signs 32 57 0x90a6a095907590b497539653a5629371a06193b891b894b7b38797b5a285a265a16591657364b573827352738173853287b19871325076406540634071406140b130a5b985b793b782b7b38797b591657364b573527381736072b532703287b1325076406540634071406140b230b130b387b28773648273527381736072703287b1325076406340b130b387736452738173607287b1764063407140b130b3876072703287b1325076407364527360728732 box26277_6_gram40_run32_eq (run_from_eq row26277Orientation.signs 32 25 0x90a6a095907590b497539653a5629371a06193b891b894b7b38797b5a285a265a16591657364b573827352738173853287b19871325076406540634071406140b130a5b985b793b782b7b38797b591657364b573527381736072b532703287b1325076406540634071406140b230b130b387 box26277_6_gram40_run64_eq (box26277_6_gram40_run96_eq)))

def box26277_6_gram40 : Tree 12 := .close 121 0x90a6a095907590b497539653a5629371a06193b891b894b7b38797b5a285a265a16591657364b573827352738173853287b19871325076406540634071406140b130a5b985b793b782b7b38797b591657364b573527381736072b532703287b1325076406540634071406140b230b130b387b28773648273527381736072703287b1325076406340b130b387736452738173607287b1764063407140b130b3876072703287b132507640736452736072873282b18261b270764063407140614021306072703286b1b6813250b6407640b340b140b130b320631065747153b67260727032534150415470b270327076407320
private theorem box26277_6_gram40_checked : box26277_6_gram40.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram36_right = true :=
  Tree.checkToFrom_close_eq box26277_6_gram40_run (by decide +kernel)

def box26277_6_gram36 : Tree 12 := .split 0 0x0 0 7 (107025170440231) box26277_6_gram37 box26277_6_gram40
private theorem box26277_6_gram36_checked : box26277_6_gram36.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram30_right = true :=
  Tree.checkToFrom_split_eq box26277_6_gram36_run box26277_6_gram36_left_eq box26277_6_gram36_right_eq box26277_6_gram37_checked box26277_6_gram40_checked

def box26277_6_gram30 : Tree 12 := .split 3 0x703254707640 0 11 (172104879289376) box26277_6_gram31 box26277_6_gram36
private theorem box26277_6_gram30_checked : box26277_6_gram30.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram20_right = true :=
  Tree.checkToFrom_split_eq box26277_6_gram30_run box26277_6_gram30_left_eq box26277_6_gram30_right_eq box26277_6_gram31_checked box26277_6_gram36_checked

def box26277_6_gram20 : Tree 12 := .split 0 0x0 0 7 (79199230906519) box26277_6_gram21 box26277_6_gram30
private theorem box26277_6_gram20_checked : box26277_6_gram20.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box26277_6_gram20_run box26277_6_gram20_left_eq box26277_6_gram20_right_eq box26277_6_gram21_checked box26277_6_gram30_checked

def box26277_6_gram6 : Tree 12 := .split 0 0x0 0 11 (137835824091709) box26277_6_gram7 box26277_6_gram20
private theorem box26277_6_gram6_checked : box26277_6_gram6.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box26277_6_gram6_run box26277_6_gram6_left_eq box26277_6_gram6_right_eq box26277_6_gram7_checked box26277_6_gram20_checked

def box26277_6_gram0 : Tree 12 := .split 4 0x7153853150212150 0 11 (69297713696376) box26277_6_gram1 box26277_6_gram6
private theorem box26277_6_gram0_checked : box26277_6_gram0.checkToFrom row26277Orientation.signs (fun _ => false) box26277_6_start = true :=
  Tree.checkToFrom_split_eq box26277_6_gram0_run box26277_6_gram0_left_eq box26277_6_gram0_right_eq box26277_6_gram1_checked box26277_6_gram6_checked

def box26277_6 : CoherenceTree 12 := .box box26277_6_gram0

theorem box26277_6_checked : box26277_6.withAngles row26277Pattern row26277Orientation.signs row26277Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26277Pattern) (s := row26277Orientation.signs) (cuts := row26277Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box26277_6_gram0)
    box26277_6_start_eq box26277_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
