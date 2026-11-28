module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30308Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30308 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30308_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30308Pattern row30308Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box30308_15_start : Option (Grid 12) := box30308_15_startRows.map Grid.ofRows
private theorem box30308_15_start_eq : (some (angleStart row30308Pattern row30308Cuts (209329421742506, 209698857649439))) = box30308_15_start := by decide +kernel

private def box30308_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_start.bind (run row30308Orientation.signs 6 0xba76a27691a48753657254a1))).map Grid.toRows)
private def box30308_15_gram0_run0 : Option (Grid 12) := box30308_15_gram0_run0Rows.map Grid.ofRows
private theorem box30308_15_gram0_run0_eq : (box30308_15_start.bind (run row30308Orientation.signs 6 0xba76a27691a48753657254a1)) = box30308_15_gram0_run0 := by decide +kernel

private theorem box30308_15_gram0_run : box30308_15_start.bind (run row30308Orientation.signs 6 0xba76a27691a48753657254a1) = box30308_15_gram0_run0 :=
  box30308_15_gram0_run0_eq

private def box30308_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram0_run0 0 0 7 11 (113967486704656) false).map Grid.toRows)
private def box30308_15_gram0_left : Option (Grid 12) := box30308_15_gram0_leftRows.map Grid.ofRows
private theorem box30308_15_gram0_left_eq : splitChild? row30308Orientation.signs box30308_15_gram0_run0 0 0 7 11 (113967486704656) false = box30308_15_gram0_left := by decide +kernel

private def box30308_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram0_run0 0 0 7 11 (113967486704656) true).map Grid.toRows)
private def box30308_15_gram0_right : Option (Grid 12) := box30308_15_gram0_rightRows.map Grid.ofRows
private theorem box30308_15_gram0_right_eq : splitChild? row30308Orientation.signs box30308_15_gram0_run0 0 0 7 11 (113967486704656) true = box30308_15_gram0_right := by decide +kernel

private theorem box30308_15_gram1_run : box30308_15_gram0_left.bind (run row30308Orientation.signs 0 0x0) = box30308_15_gram0_left :=
  run_from_zero row30308Orientation.signs 0 box30308_15_gram0_left

private def box30308_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram0_left 0 0 10 11 (117282897398217) false).map Grid.toRows)
private def box30308_15_gram1_left : Option (Grid 12) := box30308_15_gram1_leftRows.map Grid.ofRows
private theorem box30308_15_gram1_left_eq : splitChild? row30308Orientation.signs box30308_15_gram0_left 0 0 10 11 (117282897398217) false = box30308_15_gram1_left := by decide +kernel

private def box30308_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram0_left 0 0 10 11 (117282897398217) true).map Grid.toRows)
private def box30308_15_gram1_right : Option (Grid 12) := box30308_15_gram1_rightRows.map Grid.ofRows
private theorem box30308_15_gram1_right_eq : splitChild? row30308Orientation.signs box30308_15_gram0_left 0 0 10 11 (117282897398217) true = box30308_15_gram1_right := by decide +kernel

private def box30308_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram1_left.bind (run row30308Orientation.signs 3 0xb194b4a8b1a8))).map Grid.toRows)
private def box30308_15_gram2_run0 : Option (Grid 12) := box30308_15_gram2_run0Rows.map Grid.ofRows
private theorem box30308_15_gram2_run0_eq : (box30308_15_gram1_left.bind (run row30308Orientation.signs 3 0xb194b4a8b1a8)) = box30308_15_gram2_run0 := by decide +kernel

private theorem box30308_15_gram2_run : box30308_15_gram1_left.bind (run row30308Orientation.signs 3 0xb194b4a8b1a8) = box30308_15_gram2_run0 :=
  box30308_15_gram2_run0_eq

private def box30308_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram2_run0 0 0 7 11 (71921929329129) false).map Grid.toRows)
private def box30308_15_gram2_left : Option (Grid 12) := box30308_15_gram2_leftRows.map Grid.ofRows
private theorem box30308_15_gram2_left_eq : splitChild? row30308Orientation.signs box30308_15_gram2_run0 0 0 7 11 (71921929329129) false = box30308_15_gram2_left := by decide +kernel

private def box30308_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram2_run0 0 0 7 11 (71921929329129) true).map Grid.toRows)
private def box30308_15_gram2_right : Option (Grid 12) := box30308_15_gram2_rightRows.map Grid.ofRows
private theorem box30308_15_gram2_right_eq : splitChild? row30308Orientation.signs box30308_15_gram2_run0 0 0 7 11 (71921929329129) true = box30308_15_gram2_right := by decide +kernel

private theorem box30308_15_gram3_run : box30308_15_gram2_left.bind (run row30308Orientation.signs 0 0x0) = box30308_15_gram2_left :=
  run_from_zero row30308Orientation.signs 0 box30308_15_gram2_left

private def box30308_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram2_left 0 0 10 11 (75518390487554) false).map Grid.toRows)
private def box30308_15_gram3_left : Option (Grid 12) := box30308_15_gram3_leftRows.map Grid.ofRows
private theorem box30308_15_gram3_left_eq : splitChild? row30308Orientation.signs box30308_15_gram2_left 0 0 10 11 (75518390487554) false = box30308_15_gram3_left := by decide +kernel

private def box30308_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram2_left 0 0 10 11 (75518390487554) true).map Grid.toRows)
private def box30308_15_gram3_right : Option (Grid 12) := box30308_15_gram3_rightRows.map Grid.ofRows
private theorem box30308_15_gram3_right_eq : splitChild? row30308Orientation.signs box30308_15_gram2_left 0 0 10 11 (75518390487554) true = box30308_15_gram3_right := by decide +kernel

private def box30308_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram3_left.bind (run row30308Orientation.signs 5 0x43ba43b9b4a9b3a8a3b7))).map Grid.toRows)
private def box30308_15_gram4_run0 : Option (Grid 12) := box30308_15_gram4_run0Rows.map Grid.ofRows
private theorem box30308_15_gram4_run0_eq : (box30308_15_gram3_left.bind (run row30308Orientation.signs 5 0x43ba43b9b4a9b3a8a3b7)) = box30308_15_gram4_run0 := by decide +kernel

private theorem box30308_15_gram4_run : box30308_15_gram3_left.bind (run row30308Orientation.signs 5 0x43ba43b9b4a9b3a8a3b7) = box30308_15_gram4_run0 :=
  box30308_15_gram4_run0_eq

def box30308_15_gram4 : Tree 12 := .close 5 0x43ba43b9b4a9b3a8a3b7
private theorem box30308_15_gram4_checked : box30308_15_gram4.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box30308_15_gram4_run (by decide +kernel)

private def box30308_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram3_right.bind (run row30308Orientation.signs 1 0xb5a6))).map Grid.toRows)
private def box30308_15_gram5_run0 : Option (Grid 12) := box30308_15_gram5_run0Rows.map Grid.ofRows
private theorem box30308_15_gram5_run0_eq : (box30308_15_gram3_right.bind (run row30308Orientation.signs 1 0xb5a6)) = box30308_15_gram5_run0 := by decide +kernel

private theorem box30308_15_gram5_run : box30308_15_gram3_right.bind (run row30308Orientation.signs 1 0xb5a6) = box30308_15_gram5_run0 :=
  box30308_15_gram5_run0_eq

private def box30308_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram5_run0 0 0 7 11 (50899150641365) false).map Grid.toRows)
private def box30308_15_gram5_left : Option (Grid 12) := box30308_15_gram5_leftRows.map Grid.ofRows
private theorem box30308_15_gram5_left_eq : splitChild? row30308Orientation.signs box30308_15_gram5_run0 0 0 7 11 (50899150641365) false = box30308_15_gram5_left := by decide +kernel

private def box30308_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram5_run0 0 0 7 11 (50899150641365) true).map Grid.toRows)
private def box30308_15_gram5_right : Option (Grid 12) := box30308_15_gram5_rightRows.map Grid.ofRows
private theorem box30308_15_gram5_right_eq : splitChild? row30308Orientation.signs box30308_15_gram5_run0 0 0 7 11 (50899150641365) true = box30308_15_gram5_right := by decide +kernel

private def box30308_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram5_left.bind (run row30308Orientation.signs 32 0xb17371636372b1726172b3a163a1b3713120321071ba31ba61b721b7b1a771b5b1a5b194b49361726152312043ba21ba65b7a3b763b7a2b732b7b5a7b597b276))).map Grid.toRows)
private def box30308_15_gram6_run0 : Option (Grid 12) := box30308_15_gram6_run0Rows.map Grid.ofRows
private theorem box30308_15_gram6_run0_eq : (box30308_15_gram5_left.bind (run row30308Orientation.signs 32 0xb17371636372b1726172b3a163a1b3713120321071ba31ba61b721b7b1a771b5b1a5b194b49361726152312043ba21ba65b7a3b763b7a2b732b7b5a7b597b276)) = box30308_15_gram6_run0 := by decide +kernel

private theorem box30308_15_gram6_run : box30308_15_gram5_left.bind (run row30308Orientation.signs 32 0xb17371636372b1726172b3a163a1b3713120321071ba31ba61b721b7b1a771b5b1a5b194b49361726152312043ba21ba65b7a3b763b7a2b732b7b5a7b597b276) = box30308_15_gram6_run0 :=
  box30308_15_gram6_run0_eq

def box30308_15_gram6 : Tree 12 := .close 32 0xb17371636372b1726172b3a163a1b3713120321071ba31ba61b721b7b1a771b5b1a5b194b49361726152312043ba21ba65b7a3b763b7a2b732b7b5a7b597b276
private theorem box30308_15_gram6_checked : box30308_15_gram6.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box30308_15_gram6_run (by decide +kernel)

private def box30308_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram5_right.bind (run row30308Orientation.signs 3 0xb597957393b7))).map Grid.toRows)
private def box30308_15_gram7_run0 : Option (Grid 12) := box30308_15_gram7_run0Rows.map Grid.ofRows
private theorem box30308_15_gram7_run0_eq : (box30308_15_gram5_right.bind (run row30308Orientation.signs 3 0xb597957393b7)) = box30308_15_gram7_run0 := by decide +kernel

private theorem box30308_15_gram7_run : box30308_15_gram5_right.bind (run row30308Orientation.signs 3 0xb597957393b7) = box30308_15_gram7_run0 :=
  box30308_15_gram7_run0_eq

private def box30308_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram7_run0 0 0 10 11 (96400643942885) false).map Grid.toRows)
private def box30308_15_gram7_left : Option (Grid 12) := box30308_15_gram7_leftRows.map Grid.ofRows
private theorem box30308_15_gram7_left_eq : splitChild? row30308Orientation.signs box30308_15_gram7_run0 0 0 10 11 (96400643942885) false = box30308_15_gram7_left := by decide +kernel

private def box30308_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram7_run0 0 0 10 11 (96400643942885) true).map Grid.toRows)
private def box30308_15_gram7_right : Option (Grid 12) := box30308_15_gram7_rightRows.map Grid.ofRows
private theorem box30308_15_gram7_right_eq : splitChild? row30308Orientation.signs box30308_15_gram7_run0 0 0 10 11 (96400643942885) true = box30308_15_gram7_right := by decide +kernel

private def box30308_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram7_left.bind (run row30308Orientation.signs 2 0x75bab5a7))).map Grid.toRows)
private def box30308_15_gram8_run0 : Option (Grid 12) := box30308_15_gram8_run0Rows.map Grid.ofRows
private theorem box30308_15_gram8_run0_eq : (box30308_15_gram7_left.bind (run row30308Orientation.signs 2 0x75bab5a7)) = box30308_15_gram8_run0 := by decide +kernel

private theorem box30308_15_gram8_run : box30308_15_gram7_left.bind (run row30308Orientation.signs 2 0x75bab5a7) = box30308_15_gram8_run0 :=
  box30308_15_gram8_run0_eq

def box30308_15_gram8 : Tree 12 := .close 2 0x75bab5a7
private theorem box30308_15_gram8_checked : box30308_15_gram8.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box30308_15_gram8_run (by decide +kernel)

private def box30308_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram7_right.bind (run row30308Orientation.signs 5 0x927696b7b27686ba76ba))).map Grid.toRows)
private def box30308_15_gram9_run0 : Option (Grid 12) := box30308_15_gram9_run0Rows.map Grid.ofRows
private theorem box30308_15_gram9_run0_eq : (box30308_15_gram7_right.bind (run row30308Orientation.signs 5 0x927696b7b27686ba76ba)) = box30308_15_gram9_run0 := by decide +kernel

private theorem box30308_15_gram9_run : box30308_15_gram7_right.bind (run row30308Orientation.signs 5 0x927696b7b27686ba76ba) = box30308_15_gram9_run0 :=
  box30308_15_gram9_run0_eq

private def box30308_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram9_run0 0 0 7 11 (61410539985247) false).map Grid.toRows)
private def box30308_15_gram9_left : Option (Grid 12) := box30308_15_gram9_leftRows.map Grid.ofRows
private theorem box30308_15_gram9_left_eq : splitChild? row30308Orientation.signs box30308_15_gram9_run0 0 0 7 11 (61410539985247) false = box30308_15_gram9_left := by decide +kernel

private def box30308_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram9_run0 0 0 7 11 (61410539985247) true).map Grid.toRows)
private def box30308_15_gram9_right : Option (Grid 12) := box30308_15_gram9_rightRows.map Grid.ofRows
private theorem box30308_15_gram9_right_eq : splitChild? row30308Orientation.signs box30308_15_gram9_run0 0 0 7 11 (61410539985247) true = box30308_15_gram9_right := by decide +kernel

private def box30308_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram9_left.bind (run row30308Orientation.signs 16 0x3120321032b721b731a7a397b2a6a2b572b571b5b1a5ba75a2b7b5a7b597b276))).map Grid.toRows)
private def box30308_15_gram10_run0 : Option (Grid 12) := box30308_15_gram10_run0Rows.map Grid.ofRows
private theorem box30308_15_gram10_run0_eq : (box30308_15_gram9_left.bind (run row30308Orientation.signs 16 0x3120321032b721b731a7a397b2a6a2b572b571b5b1a5ba75a2b7b5a7b597b276)) = box30308_15_gram10_run0 := by decide +kernel

private theorem box30308_15_gram10_run : box30308_15_gram9_left.bind (run row30308Orientation.signs 16 0x3120321032b721b731a7a397b2a6a2b572b571b5b1a5ba75a2b7b5a7b597b276) = box30308_15_gram10_run0 :=
  box30308_15_gram10_run0_eq

def box30308_15_gram10 : Tree 12 := .close 16 0x3120321032b721b731a7a397b2a6a2b572b571b5b1a5ba75a2b7b5a7b597b276
private theorem box30308_15_gram10_checked : box30308_15_gram10.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box30308_15_gram10_run (by decide +kernel)

private def box30308_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram9_right.bind (run row30308Orientation.signs 21 0x7642427176ba74b964b842b721b7b487b27687b572b571b5b1a5ba7574b942b992b7b5a7b597b487b573))).map Grid.toRows)
private def box30308_15_gram11_run0 : Option (Grid 12) := box30308_15_gram11_run0Rows.map Grid.ofRows
private theorem box30308_15_gram11_run0_eq : (box30308_15_gram9_right.bind (run row30308Orientation.signs 21 0x7642427176ba74b964b842b721b7b487b27687b572b571b5b1a5ba7574b942b992b7b5a7b597b487b573)) = box30308_15_gram11_run0 := by decide +kernel

private theorem box30308_15_gram11_run : box30308_15_gram9_right.bind (run row30308Orientation.signs 21 0x7642427176ba74b964b842b721b7b487b27687b572b571b5b1a5ba7574b942b992b7b5a7b597b487b573) = box30308_15_gram11_run0 :=
  box30308_15_gram11_run0_eq

def box30308_15_gram11 : Tree 12 := .close 21 0x7642427176ba74b964b842b721b7b487b27687b572b571b5b1a5ba7574b942b992b7b5a7b597b487b573
private theorem box30308_15_gram11_checked : box30308_15_gram11.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box30308_15_gram11_run (by decide +kernel)

def box30308_15_gram9 : Tree 12 := .split 5 0x927696b7b27686ba76ba 7 11 (61410539985247) box30308_15_gram10 box30308_15_gram11
private theorem box30308_15_gram9_checked : box30308_15_gram9.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box30308_15_gram9_run box30308_15_gram9_left_eq box30308_15_gram9_right_eq box30308_15_gram10_checked box30308_15_gram11_checked

def box30308_15_gram7 : Tree 12 := .split 3 0xb597957393b7 10 11 (96400643942885) box30308_15_gram8 box30308_15_gram9
private theorem box30308_15_gram7_checked : box30308_15_gram7.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box30308_15_gram7_run box30308_15_gram7_left_eq box30308_15_gram7_right_eq box30308_15_gram8_checked box30308_15_gram9_checked

def box30308_15_gram5 : Tree 12 := .split 1 0xb5a6 7 11 (50899150641365) box30308_15_gram6 box30308_15_gram7
private theorem box30308_15_gram5_checked : box30308_15_gram5.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box30308_15_gram5_run box30308_15_gram5_left_eq box30308_15_gram5_right_eq box30308_15_gram6_checked box30308_15_gram7_checked

def box30308_15_gram3 : Tree 12 := .split 0 0x0 10 11 (75518390487554) box30308_15_gram4 box30308_15_gram5
private theorem box30308_15_gram3_checked : box30308_15_gram3.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box30308_15_gram3_run box30308_15_gram3_left_eq box30308_15_gram3_right_eq box30308_15_gram4_checked box30308_15_gram5_checked

private def box30308_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram2_right.bind (run row30308Orientation.signs 4 0xb597957393b7b573))).map Grid.toRows)
private def box30308_15_gram12_run0 : Option (Grid 12) := box30308_15_gram12_run0Rows.map Grid.ofRows
private theorem box30308_15_gram12_run0_eq : (box30308_15_gram2_right.bind (run row30308Orientation.signs 4 0xb597957393b7b573)) = box30308_15_gram12_run0 := by decide +kernel

private theorem box30308_15_gram12_run : box30308_15_gram2_right.bind (run row30308Orientation.signs 4 0xb597957393b7b573) = box30308_15_gram12_run0 :=
  box30308_15_gram12_run0_eq

private def box30308_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram12_run0 0 0 10 11 (75518390487554) false).map Grid.toRows)
private def box30308_15_gram12_left : Option (Grid 12) := box30308_15_gram12_leftRows.map Grid.ofRows
private theorem box30308_15_gram12_left_eq : splitChild? row30308Orientation.signs box30308_15_gram12_run0 0 0 10 11 (75518390487554) false = box30308_15_gram12_left := by decide +kernel

private def box30308_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram12_run0 0 0 10 11 (75518390487554) true).map Grid.toRows)
private def box30308_15_gram12_right : Option (Grid 12) := box30308_15_gram12_rightRows.map Grid.ofRows
private theorem box30308_15_gram12_right_eq : splitChild? row30308Orientation.signs box30308_15_gram12_run0 0 0 10 11 (75518390487554) true = box30308_15_gram12_right := by decide +kernel

private def box30308_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram12_left.bind (run row30308Orientation.signs 15 0x43baa4b9a3b943b9b4a9b4a8b3a4a4b3ba4343baa4b943b9b4a9a3b8b4a8))).map Grid.toRows)
private def box30308_15_gram13_run0 : Option (Grid 12) := box30308_15_gram13_run0Rows.map Grid.ofRows
private theorem box30308_15_gram13_run0_eq : (box30308_15_gram12_left.bind (run row30308Orientation.signs 15 0x43baa4b9a3b943b9b4a9b4a8b3a4a4b3ba4343baa4b943b9b4a9a3b8b4a8)) = box30308_15_gram13_run0 := by decide +kernel

private theorem box30308_15_gram13_run : box30308_15_gram12_left.bind (run row30308Orientation.signs 15 0x43baa4b9a3b943b9b4a9b4a8b3a4a4b3ba4343baa4b943b9b4a9a3b8b4a8) = box30308_15_gram13_run0 :=
  box30308_15_gram13_run0_eq

def box30308_15_gram13 : Tree 12 := .close 15 0x43baa4b9a3b943b9b4a9b4a8b3a4a4b3ba4343baa4b943b9b4a9a3b8b4a8
private theorem box30308_15_gram13_checked : box30308_15_gram13.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box30308_15_gram13_run (by decide +kernel)

private def box30308_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram12_right.bind (run row30308Orientation.signs 3 0x63a886baa3b7))).map Grid.toRows)
private def box30308_15_gram14_run0 : Option (Grid 12) := box30308_15_gram14_run0Rows.map Grid.ofRows
private theorem box30308_15_gram14_run0_eq : (box30308_15_gram12_right.bind (run row30308Orientation.signs 3 0x63a886baa3b7)) = box30308_15_gram14_run0 := by decide +kernel

private theorem box30308_15_gram14_run : box30308_15_gram12_right.bind (run row30308Orientation.signs 3 0x63a886baa3b7) = box30308_15_gram14_run0 :=
  box30308_15_gram14_run0_eq

private def box30308_15_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram14_run0 0 0 7 11 (92944708016892) false).map Grid.toRows)
private def box30308_15_gram14_left : Option (Grid 12) := box30308_15_gram14_leftRows.map Grid.ofRows
private theorem box30308_15_gram14_left_eq : splitChild? row30308Orientation.signs box30308_15_gram14_run0 0 0 7 11 (92944708016892) false = box30308_15_gram14_left := by decide +kernel

private def box30308_15_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram14_run0 0 0 7 11 (92944708016892) true).map Grid.toRows)
private def box30308_15_gram14_right : Option (Grid 12) := box30308_15_gram14_rightRows.map Grid.ofRows
private theorem box30308_15_gram14_right_eq : splitChild? row30308Orientation.signs box30308_15_gram14_run0 0 0 7 11 (92944708016892) true = box30308_15_gram14_right := by decide +kernel

private def box30308_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram14_left.bind (run row30308Orientation.signs 13 0xb19474b94297b487875353b792b7b5979276957396b793b7b276))).map Grid.toRows)
private def box30308_15_gram15_run0 : Option (Grid 12) := box30308_15_gram15_run0Rows.map Grid.ofRows
private theorem box30308_15_gram15_run0_eq : (box30308_15_gram14_left.bind (run row30308Orientation.signs 13 0xb19474b94297b487875353b792b7b5979276957396b793b7b276)) = box30308_15_gram15_run0 := by decide +kernel

private theorem box30308_15_gram15_run : box30308_15_gram14_left.bind (run row30308Orientation.signs 13 0xb19474b94297b487875353b792b7b5979276957396b793b7b276) = box30308_15_gram15_run0 :=
  box30308_15_gram15_run0_eq

private def box30308_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram15_run0 0 0 10 11 (96400643942885) false).map Grid.toRows)
private def box30308_15_gram15_left : Option (Grid 12) := box30308_15_gram15_leftRows.map Grid.ofRows
private theorem box30308_15_gram15_left_eq : splitChild? row30308Orientation.signs box30308_15_gram15_run0 0 0 10 11 (96400643942885) false = box30308_15_gram15_left := by decide +kernel

private def box30308_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram15_run0 0 0 10 11 (96400643942885) true).map Grid.toRows)
private def box30308_15_gram15_right : Option (Grid 12) := box30308_15_gram15_rightRows.map Grid.ofRows
private theorem box30308_15_gram15_right_eq : splitChild? row30308Orientation.signs box30308_15_gram15_run0 0 0 10 11 (96400643942885) true = box30308_15_gram15_right := by decide +kernel

private def box30308_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram15_left.bind (run row30308Orientation.signs 3 0x75b995b7b5a7))).map Grid.toRows)
private def box30308_15_gram16_run0 : Option (Grid 12) := box30308_15_gram16_run0Rows.map Grid.ofRows
private theorem box30308_15_gram16_run0_eq : (box30308_15_gram15_left.bind (run row30308Orientation.signs 3 0x75b995b7b5a7)) = box30308_15_gram16_run0 := by decide +kernel

private theorem box30308_15_gram16_run : box30308_15_gram15_left.bind (run row30308Orientation.signs 3 0x75b995b7b5a7) = box30308_15_gram16_run0 :=
  box30308_15_gram16_run0_eq

def box30308_15_gram16 : Tree 12 := .close 3 0x75b995b7b5a7
private theorem box30308_15_gram16_checked : box30308_15_gram16.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box30308_15_gram16_run (by decide +kernel)

private def box30308_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram15_right.bind (run row30308Orientation.signs 10 0x719595b74276957364b893b7b57386bab3a8a3b7))).map Grid.toRows)
private def box30308_15_gram17_run0 : Option (Grid 12) := box30308_15_gram17_run0Rows.map Grid.ofRows
private theorem box30308_15_gram17_run0_eq : (box30308_15_gram15_right.bind (run row30308Orientation.signs 10 0x719595b74276957364b893b7b57386bab3a8a3b7)) = box30308_15_gram17_run0 := by decide +kernel

private theorem box30308_15_gram17_run : box30308_15_gram15_right.bind (run row30308Orientation.signs 10 0x719595b74276957364b893b7b57386bab3a8a3b7) = box30308_15_gram17_run0 :=
  box30308_15_gram17_run0_eq

private def box30308_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram17_run0 0 0 7 11 (82433318673010) false).map Grid.toRows)
private def box30308_15_gram17_left : Option (Grid 12) := box30308_15_gram17_leftRows.map Grid.ofRows
private theorem box30308_15_gram17_left_eq : splitChild? row30308Orientation.signs box30308_15_gram17_run0 0 0 7 11 (82433318673010) false = box30308_15_gram17_left := by decide +kernel

private def box30308_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram17_run0 0 0 7 11 (82433318673010) true).map Grid.toRows)
private def box30308_15_gram17_right : Option (Grid 12) := box30308_15_gram17_rightRows.map Grid.ofRows
private theorem box30308_15_gram17_right_eq : splitChild? row30308Orientation.signs box30308_15_gram17_run0 0 0 7 11 (82433318673010) true = box30308_15_gram17_right := by decide +kernel

private def box30308_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram17_left.bind (run row30308Orientation.signs 32 0xb197b1a6a196719671b5b194b17461749164b47264724271425174b954b72174b472617261524251427671b5b1a5b1942174b573425174b9b3a854b721b76197b48771b5b1a57195a3759175875396b795b753b7b597b276))).map Grid.toRows)
private def box30308_15_gram18_run0 : Option (Grid 12) := box30308_15_gram18_run0Rows.map Grid.ofRows
private theorem box30308_15_gram18_run0_eq : (box30308_15_gram17_left.bind (run row30308Orientation.signs 32 0xb197b1a6a196719671b5b194b17461749164b47264724271425174b954b72174b472617261524251427671b5b1a5b1942174b573425174b9b3a854b721b76197b48771b5b1a57195a3759175875396b795b753b7b597b276)) = box30308_15_gram18_run0 := by decide +kernel

private def box30308_15_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram18_run0.bind (run row30308Orientation.signs 12 0xb197b1a6a196719671b5b194b17461749164b47264724271))).map Grid.toRows)
private def box30308_15_gram18_run32 : Option (Grid 12) := box30308_15_gram18_run32Rows.map Grid.ofRows
private theorem box30308_15_gram18_run32_eq : (box30308_15_gram18_run0.bind (run row30308Orientation.signs 12 0xb197b1a6a196719671b5b194b17461749164b47264724271)) = box30308_15_gram18_run32 := by decide +kernel

private theorem box30308_15_gram18_run : box30308_15_gram17_left.bind (run row30308Orientation.signs 44 0xb197b1a6a196719671b5b194b17461749164b47264724271425174b954b72174b472617261524251427671b5b1a5b1942174b573425174b9b3a854b721b76197b48771b5b1a57195a3759175875396b795b753b7b597b276) = box30308_15_gram18_run32 :=
  run_from_eq row30308Orientation.signs 32 12 0xb197b1a6a196719671b5b194b17461749164b47264724271425174b954b72174b472617261524251427671b5b1a5b1942174b573425174b9b3a854b721b76197b48771b5b1a57195a3759175875396b795b753b7b597b276 box30308_15_gram18_run0_eq (box30308_15_gram18_run32_eq)

def box30308_15_gram18 : Tree 12 := .close 44 0xb197b1a6a196719671b5b194b17461749164b47264724271425174b954b72174b472617261524251427671b5b1a5b1942174b573425174b9b3a854b721b76197b48771b5b1a57195a3759175875396b795b753b7b597b276
private theorem box30308_15_gram18_checked : box30308_15_gram18.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram17_left = true :=
  Tree.checkToFrom_close_eq box30308_15_gram18_run (by decide +kernel)

private def box30308_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram17_right.bind (run row30308Orientation.signs 29 0xa295a27592a4a294a2749274a964726496b392b36472746276424271425174b964b8b3a895b754b7a3b793b763b721b7b397b48771b5b1a5b573))).map Grid.toRows)
private def box30308_15_gram19_run0 : Option (Grid 12) := box30308_15_gram19_run0Rows.map Grid.ofRows
private theorem box30308_15_gram19_run0_eq : (box30308_15_gram17_right.bind (run row30308Orientation.signs 29 0xa295a27592a4a294a2749274a964726496b392b36472746276424271425174b964b8b3a895b754b7a3b793b763b721b7b397b48771b5b1a5b573)) = box30308_15_gram19_run0 := by decide +kernel

private theorem box30308_15_gram19_run : box30308_15_gram17_right.bind (run row30308Orientation.signs 29 0xa295a27592a4a294a2749274a964726496b392b36472746276424271425174b964b8b3a895b754b7a3b793b763b721b7b397b48771b5b1a5b573) = box30308_15_gram19_run0 :=
  box30308_15_gram19_run0_eq

def box30308_15_gram19 : Tree 12 := .close 29 0xa295a27592a4a294a2749274a964726496b392b36472746276424271425174b964b8b3a895b754b7a3b793b763b721b7b397b48771b5b1a5b573
private theorem box30308_15_gram19_checked : box30308_15_gram19.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box30308_15_gram19_run (by decide +kernel)

def box30308_15_gram17 : Tree 12 := .split 10 0x719595b74276957364b893b7b57386bab3a8a3b7 7 11 (82433318673010) box30308_15_gram18 box30308_15_gram19
private theorem box30308_15_gram17_checked : box30308_15_gram17.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box30308_15_gram17_run box30308_15_gram17_left_eq box30308_15_gram17_right_eq box30308_15_gram18_checked box30308_15_gram19_checked

def box30308_15_gram15 : Tree 12 := .split 13 0xb19474b94297b487875353b792b7b5979276957396b793b7b276 10 11 (96400643942885) box30308_15_gram16 box30308_15_gram17
private theorem box30308_15_gram15_checked : box30308_15_gram15.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram14_left = true :=
  Tree.checkToFrom_split_eq box30308_15_gram15_run box30308_15_gram15_left_eq box30308_15_gram15_right_eq box30308_15_gram16_checked box30308_15_gram17_checked

private def box30308_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram14_right.bind (run row30308Orientation.signs 32 0x7164647261727162615276424271425174b961a964b821b754a742976197b487b276927671b5b1a5b1947194917496b3b573875376b974b993b763b753b7b597b397b48795b3b573))).map Grid.toRows)
private def box30308_15_gram20_run0 : Option (Grid 12) := box30308_15_gram20_run0Rows.map Grid.ofRows
private theorem box30308_15_gram20_run0_eq : (box30308_15_gram14_right.bind (run row30308Orientation.signs 32 0x7164647261727162615276424271425174b961a964b821b754a742976197b487b276927671b5b1a5b1947194917496b3b573875376b974b993b763b753b7b597b397b48795b3b573)) = box30308_15_gram20_run0 := by decide +kernel

private def box30308_15_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram20_run0.bind (run row30308Orientation.signs 4 0x7164647261727162))).map Grid.toRows)
private def box30308_15_gram20_run32 : Option (Grid 12) := box30308_15_gram20_run32Rows.map Grid.ofRows
private theorem box30308_15_gram20_run32_eq : (box30308_15_gram20_run0.bind (run row30308Orientation.signs 4 0x7164647261727162)) = box30308_15_gram20_run32 := by decide +kernel

private theorem box30308_15_gram20_run : box30308_15_gram14_right.bind (run row30308Orientation.signs 36 0x7164647261727162615276424271425174b961a964b821b754a742976197b487b276927671b5b1a5b1947194917496b3b573875376b974b993b763b753b7b597b397b48795b3b573) = box30308_15_gram20_run32 :=
  run_from_eq row30308Orientation.signs 32 4 0x7164647261727162615276424271425174b961a964b821b754a742976197b487b276927671b5b1a5b1947194917496b3b573875376b974b993b763b753b7b597b397b48795b3b573 box30308_15_gram20_run0_eq (box30308_15_gram20_run32_eq)

def box30308_15_gram20 : Tree 12 := .close 36 0x7164647261727162615276424271425174b961a964b821b754a742976197b487b276927671b5b1a5b1947194917496b3b573875376b974b993b763b753b7b597b397b48795b3b573
private theorem box30308_15_gram20_checked : box30308_15_gram20.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram14_right = true :=
  Tree.checkToFrom_close_eq box30308_15_gram20_run (by decide +kernel)

def box30308_15_gram14 : Tree 12 := .split 3 0x63a886baa3b7 7 11 (92944708016892) box30308_15_gram15 box30308_15_gram20
private theorem box30308_15_gram14_checked : box30308_15_gram14.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram12_right = true :=
  Tree.checkToFrom_split_eq box30308_15_gram14_run box30308_15_gram14_left_eq box30308_15_gram14_right_eq box30308_15_gram15_checked box30308_15_gram20_checked

def box30308_15_gram12 : Tree 12 := .split 4 0xb597957393b7b573 10 11 (75518390487554) box30308_15_gram13 box30308_15_gram14
private theorem box30308_15_gram12_checked : box30308_15_gram12.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box30308_15_gram12_run box30308_15_gram12_left_eq box30308_15_gram12_right_eq box30308_15_gram13_checked box30308_15_gram14_checked

def box30308_15_gram2 : Tree 12 := .split 3 0xb194b4a8b1a8 7 11 (71921929329129) box30308_15_gram3 box30308_15_gram12
private theorem box30308_15_gram2_checked : box30308_15_gram2.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box30308_15_gram2_run box30308_15_gram2_left_eq box30308_15_gram2_right_eq box30308_15_gram3_checked box30308_15_gram12_checked

private def box30308_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram1_right.bind (run row30308Orientation.signs 2 0xb4a9a2b6))).map Grid.toRows)
private def box30308_15_gram21_run0 : Option (Grid 12) := box30308_15_gram21_run0Rows.map Grid.ofRows
private theorem box30308_15_gram21_run0_eq : (box30308_15_gram1_right.bind (run row30308Orientation.signs 2 0xb4a9a2b6)) = box30308_15_gram21_run0 := by decide +kernel

private theorem box30308_15_gram21_run : box30308_15_gram1_right.bind (run row30308Orientation.signs 2 0xb4a9a2b6) = box30308_15_gram21_run0 :=
  box30308_15_gram21_run0_eq

private def box30308_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram21_run0 0 0 7 11 (71921929329129) false).map Grid.toRows)
private def box30308_15_gram21_left : Option (Grid 12) := box30308_15_gram21_leftRows.map Grid.ofRows
private theorem box30308_15_gram21_left_eq : splitChild? row30308Orientation.signs box30308_15_gram21_run0 0 0 7 11 (71921929329129) false = box30308_15_gram21_left := by decide +kernel

private def box30308_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram21_run0 0 0 7 11 (71921929329129) true).map Grid.toRows)
private def box30308_15_gram21_right : Option (Grid 12) := box30308_15_gram21_rightRows.map Grid.ofRows
private theorem box30308_15_gram21_right_eq : splitChild? row30308Orientation.signs box30308_15_gram21_run0 0 0 7 11 (71921929329129) true = box30308_15_gram21_right := by decide +kernel

private def box30308_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram21_left.bind (run row30308Orientation.signs 2 0x82b6b276))).map Grid.toRows)
private def box30308_15_gram22_run0 : Option (Grid 12) := box30308_15_gram22_run0Rows.map Grid.ofRows
private theorem box30308_15_gram22_run0_eq : (box30308_15_gram21_left.bind (run row30308Orientation.signs 2 0x82b6b276)) = box30308_15_gram22_run0 := by decide +kernel

private theorem box30308_15_gram22_run : box30308_15_gram21_left.bind (run row30308Orientation.signs 2 0x82b6b276) = box30308_15_gram22_run0 :=
  box30308_15_gram22_run0_eq

private def box30308_15_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram22_run0 0 0 10 11 (159047404308879) false).map Grid.toRows)
private def box30308_15_gram22_left : Option (Grid 12) := box30308_15_gram22_leftRows.map Grid.ofRows
private theorem box30308_15_gram22_left_eq : splitChild? row30308Orientation.signs box30308_15_gram22_run0 0 0 10 11 (159047404308879) false = box30308_15_gram22_left := by decide +kernel

private def box30308_15_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram22_run0 0 0 10 11 (159047404308879) true).map Grid.toRows)
private def box30308_15_gram22_right : Option (Grid 12) := box30308_15_gram22_rightRows.map Grid.ofRows
private theorem box30308_15_gram22_right_eq : splitChild? row30308Orientation.signs box30308_15_gram22_run0 0 0 10 11 (159047404308879) true = box30308_15_gram22_right := by decide +kernel

private def box30308_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram22_left.bind (run row30308Orientation.signs 3 0xb19491a4a4b8))).map Grid.toRows)
private def box30308_15_gram23_run0 : Option (Grid 12) := box30308_15_gram23_run0Rows.map Grid.ofRows
private theorem box30308_15_gram23_run0_eq : (box30308_15_gram22_left.bind (run row30308Orientation.signs 3 0xb19491a4a4b8)) = box30308_15_gram23_run0 := by decide +kernel

private theorem box30308_15_gram23_run : box30308_15_gram22_left.bind (run row30308Orientation.signs 3 0xb19491a4a4b8) = box30308_15_gram23_run0 :=
  box30308_15_gram23_run0_eq

private def box30308_15_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram23_run0 0 0 7 11 (50899150641365) false).map Grid.toRows)
private def box30308_15_gram23_left : Option (Grid 12) := box30308_15_gram23_leftRows.map Grid.ofRows
private theorem box30308_15_gram23_left_eq : splitChild? row30308Orientation.signs box30308_15_gram23_run0 0 0 7 11 (50899150641365) false = box30308_15_gram23_left := by decide +kernel

private def box30308_15_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram23_run0 0 0 7 11 (50899150641365) true).map Grid.toRows)
private def box30308_15_gram23_right : Option (Grid 12) := box30308_15_gram23_rightRows.map Grid.ofRows
private theorem box30308_15_gram23_right_eq : splitChild? row30308Orientation.signs box30308_15_gram23_run0 0 0 7 11 (50899150641365) true = box30308_15_gram23_right := by decide +kernel

private def box30308_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram23_left.bind (run row30308Orientation.signs 6 0x3270706363b7b3a8a3b7b276))).map Grid.toRows)
private def box30308_15_gram24_run0 : Option (Grid 12) := box30308_15_gram24_run0Rows.map Grid.ofRows
private theorem box30308_15_gram24_run0_eq : (box30308_15_gram23_left.bind (run row30308Orientation.signs 6 0x3270706363b7b3a8a3b7b276)) = box30308_15_gram24_run0 := by decide +kernel

private theorem box30308_15_gram24_run : box30308_15_gram23_left.bind (run row30308Orientation.signs 6 0x3270706363b7b3a8a3b7b276) = box30308_15_gram24_run0 :=
  box30308_15_gram24_run0_eq

private def box30308_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram24_run0 0 0 10 11 (138165150853548) false).map Grid.toRows)
private def box30308_15_gram24_left : Option (Grid 12) := box30308_15_gram24_leftRows.map Grid.ofRows
private theorem box30308_15_gram24_left_eq : splitChild? row30308Orientation.signs box30308_15_gram24_run0 0 0 10 11 (138165150853548) false = box30308_15_gram24_left := by decide +kernel

private def box30308_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram24_run0 0 0 10 11 (138165150853548) true).map Grid.toRows)
private def box30308_15_gram24_right : Option (Grid 12) := box30308_15_gram24_rightRows.map Grid.ofRows
private theorem box30308_15_gram24_right_eq : splitChild? row30308Orientation.signs box30308_15_gram24_run0 0 0 10 11 (138165150853548) true = box30308_15_gram24_right := by decide +kernel

private def box30308_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram24_left.bind (run row30308Orientation.signs 3 0x53a7b1a8a3b7))).map Grid.toRows)
private def box30308_15_gram25_run0 : Option (Grid 12) := box30308_15_gram25_run0Rows.map Grid.ofRows
private theorem box30308_15_gram25_run0_eq : (box30308_15_gram24_left.bind (run row30308Orientation.signs 3 0x53a7b1a8a3b7)) = box30308_15_gram25_run0 := by decide +kernel

private theorem box30308_15_gram25_run : box30308_15_gram24_left.bind (run row30308Orientation.signs 3 0x53a7b1a8a3b7) = box30308_15_gram25_run0 :=
  box30308_15_gram25_run0_eq

private def box30308_15_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram25_run0 0 0 7 11 (40387761297483) false).map Grid.toRows)
private def box30308_15_gram25_left : Option (Grid 12) := box30308_15_gram25_leftRows.map Grid.ofRows
private theorem box30308_15_gram25_left_eq : splitChild? row30308Orientation.signs box30308_15_gram25_run0 0 0 7 11 (40387761297483) false = box30308_15_gram25_left := by decide +kernel

private def box30308_15_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram25_run0 0 0 7 11 (40387761297483) true).map Grid.toRows)
private def box30308_15_gram25_right : Option (Grid 12) := box30308_15_gram25_rightRows.map Grid.ofRows
private theorem box30308_15_gram25_right_eq : splitChild? row30308Orientation.signs box30308_15_gram25_run0 0 0 7 11 (40387761297483) true = box30308_15_gram25_right := by decide +kernel

private def box30308_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram25_left.bind (run row30308Orientation.signs 13 0x715371b231b2b13221303120321031ba21baa3b7a2b732b7b276))).map Grid.toRows)
private def box30308_15_gram26_run0 : Option (Grid 12) := box30308_15_gram26_run0Rows.map Grid.ofRows
private theorem box30308_15_gram26_run0_eq : (box30308_15_gram25_left.bind (run row30308Orientation.signs 13 0x715371b231b2b13221303120321031ba21baa3b7a2b732b7b276)) = box30308_15_gram26_run0 := by decide +kernel

private theorem box30308_15_gram26_run : box30308_15_gram25_left.bind (run row30308Orientation.signs 13 0x715371b231b2b13221303120321031ba21baa3b7a2b732b7b276) = box30308_15_gram26_run0 :=
  box30308_15_gram26_run0_eq

def box30308_15_gram26 : Tree 12 := .close 13 0x715371b231b2b13221303120321031ba21baa3b7a2b732b7b276
private theorem box30308_15_gram26_checked : box30308_15_gram26.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram25_left = true :=
  Tree.checkToFrom_close_eq box30308_15_gram26_run (by decide +kernel)

private def box30308_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram25_right.bind (run row30308Orientation.signs 14 0x3120321032b721b731a7b27671b5b1a5312076ba21ba32b7b5a7b573))).map Grid.toRows)
private def box30308_15_gram27_run0 : Option (Grid 12) := box30308_15_gram27_run0Rows.map Grid.ofRows
private theorem box30308_15_gram27_run0_eq : (box30308_15_gram25_right.bind (run row30308Orientation.signs 14 0x3120321032b721b731a7b27671b5b1a5312076ba21ba32b7b5a7b573)) = box30308_15_gram27_run0 := by decide +kernel

private theorem box30308_15_gram27_run : box30308_15_gram25_right.bind (run row30308Orientation.signs 14 0x3120321032b721b731a7b27671b5b1a5312076ba21ba32b7b5a7b573) = box30308_15_gram27_run0 :=
  box30308_15_gram27_run0_eq

def box30308_15_gram27 : Tree 12 := .close 14 0x3120321032b721b731a7b27671b5b1a5312076ba21ba32b7b5a7b573
private theorem box30308_15_gram27_checked : box30308_15_gram27.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram25_right = true :=
  Tree.checkToFrom_close_eq box30308_15_gram27_run (by decide +kernel)

def box30308_15_gram25 : Tree 12 := .split 3 0x53a7b1a8a3b7 7 11 (40387761297483) box30308_15_gram26 box30308_15_gram27
private theorem box30308_15_gram25_checked : box30308_15_gram25.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram24_left = true :=
  Tree.checkToFrom_split_eq box30308_15_gram25_run box30308_15_gram25_left_eq box30308_15_gram25_right_eq box30308_15_gram26_checked box30308_15_gram27_checked

private def box30308_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram24_right.bind (run row30308Orientation.signs 32 0xb183b153815331b23120b1a5b1a4b19421b332703120b5a6b1a591a4b19465b321b37063312021baa4b863b732b7b5a6b1a491a4b19465b3b4a9a4b8b3a8a3b7b5a7a2b6b5a6))).map Grid.toRows)
private def box30308_15_gram28_run0 : Option (Grid 12) := box30308_15_gram28_run0Rows.map Grid.ofRows
private theorem box30308_15_gram28_run0_eq : (box30308_15_gram24_right.bind (run row30308Orientation.signs 32 0xb183b153815331b23120b1a5b1a4b19421b332703120b5a6b1a591a4b19465b321b37063312021baa4b863b732b7b5a6b1a491a4b19465b3b4a9a4b8b3a8a3b7b5a7a2b6b5a6)) = box30308_15_gram28_run0 := by decide +kernel

private def box30308_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram28_run0.bind (run row30308Orientation.signs 3 0xb183b1538153))).map Grid.toRows)
private def box30308_15_gram28_run32 : Option (Grid 12) := box30308_15_gram28_run32Rows.map Grid.ofRows
private theorem box30308_15_gram28_run32_eq : (box30308_15_gram28_run0.bind (run row30308Orientation.signs 3 0xb183b1538153)) = box30308_15_gram28_run32 := by decide +kernel

private theorem box30308_15_gram28_run : box30308_15_gram24_right.bind (run row30308Orientation.signs 35 0xb183b153815331b23120b1a5b1a4b19421b332703120b5a6b1a591a4b19465b321b37063312021baa4b863b732b7b5a6b1a491a4b19465b3b4a9a4b8b3a8a3b7b5a7a2b6b5a6) = box30308_15_gram28_run32 :=
  run_from_eq row30308Orientation.signs 32 3 0xb183b153815331b23120b1a5b1a4b19421b332703120b5a6b1a591a4b19465b321b37063312021baa4b863b732b7b5a6b1a491a4b19465b3b4a9a4b8b3a8a3b7b5a7a2b6b5a6 box30308_15_gram28_run0_eq (box30308_15_gram28_run32_eq)

def box30308_15_gram28 : Tree 12 := .close 35 0xb183b153815331b23120b1a5b1a4b19421b332703120b5a6b1a591a4b19465b321b37063312021baa4b863b732b7b5a6b1a491a4b19465b3b4a9a4b8b3a8a3b7b5a7a2b6b5a6
private theorem box30308_15_gram28_checked : box30308_15_gram28.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram24_right = true :=
  Tree.checkToFrom_close_eq box30308_15_gram28_run (by decide +kernel)

def box30308_15_gram24 : Tree 12 := .split 6 0x3270706363b7b3a8a3b7b276 10 11 (138165150853548) box30308_15_gram25 box30308_15_gram28
private theorem box30308_15_gram24_checked : box30308_15_gram24.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram23_left = true :=
  Tree.checkToFrom_split_eq box30308_15_gram24_run box30308_15_gram24_left_eq box30308_15_gram24_right_eq box30308_15_gram25_checked box30308_15_gram28_checked

private def box30308_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram23_right.bind (run row30308Orientation.signs 6 0x9276b3a896b7a3b763b792b7))).map Grid.toRows)
private def box30308_15_gram29_run0 : Option (Grid 12) := box30308_15_gram29_run0Rows.map Grid.ofRows
private theorem box30308_15_gram29_run0_eq : (box30308_15_gram23_right.bind (run row30308Orientation.signs 6 0x9276b3a896b7a3b763b792b7)) = box30308_15_gram29_run0 := by decide +kernel

private theorem box30308_15_gram29_run : box30308_15_gram23_right.bind (run row30308Orientation.signs 6 0x9276b3a896b7a3b763b792b7) = box30308_15_gram29_run0 :=
  box30308_15_gram29_run0_eq

private def box30308_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram29_run0 0 0 10 11 (138165150853548) false).map Grid.toRows)
private def box30308_15_gram29_left : Option (Grid 12) := box30308_15_gram29_leftRows.map Grid.ofRows
private theorem box30308_15_gram29_left_eq : splitChild? row30308Orientation.signs box30308_15_gram29_run0 0 0 10 11 (138165150853548) false = box30308_15_gram29_left := by decide +kernel

private def box30308_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram29_run0 0 0 10 11 (138165150853548) true).map Grid.toRows)
private def box30308_15_gram29_right : Option (Grid 12) := box30308_15_gram29_rightRows.map Grid.ofRows
private theorem box30308_15_gram29_right_eq : splitChild? row30308Orientation.signs box30308_15_gram29_run0 0 0 10 11 (138165150853548) true = box30308_15_gram29_right := by decide +kernel

private def box30308_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram29_left.bind (run row30308Orientation.signs 2 0x64b886ba))).map Grid.toRows)
private def box30308_15_gram30_run0 : Option (Grid 12) := box30308_15_gram30_run0Rows.map Grid.ofRows
private theorem box30308_15_gram30_run0_eq : (box30308_15_gram29_left.bind (run row30308Orientation.signs 2 0x64b886ba)) = box30308_15_gram30_run0 := by decide +kernel

private theorem box30308_15_gram30_run : box30308_15_gram29_left.bind (run row30308Orientation.signs 2 0x64b886ba) = box30308_15_gram30_run0 :=
  box30308_15_gram30_run0_eq

private def box30308_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram30_run0 0 0 7 11 (61410539985247) false).map Grid.toRows)
private def box30308_15_gram30_left : Option (Grid 12) := box30308_15_gram30_leftRows.map Grid.ofRows
private theorem box30308_15_gram30_left_eq : splitChild? row30308Orientation.signs box30308_15_gram30_run0 0 0 7 11 (61410539985247) false = box30308_15_gram30_left := by decide +kernel

private def box30308_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram30_run0 0 0 7 11 (61410539985247) true).map Grid.toRows)
private def box30308_15_gram30_right : Option (Grid 12) := box30308_15_gram30_rightRows.map Grid.ofRows
private theorem box30308_15_gram30_right_eq : splitChild? row30308Orientation.signs box30308_15_gram30_run0 0 0 7 11 (61410539985247) true = box30308_15_gram30_right := by decide +kernel

private def box30308_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram30_left.bind (run row30308Orientation.signs 11 0xb1a542b963b732b7b597b5a69276957396b793b7b276))).map Grid.toRows)
private def box30308_15_gram31_run0 : Option (Grid 12) := box30308_15_gram31_run0Rows.map Grid.ofRows
private theorem box30308_15_gram31_run0_eq : (box30308_15_gram30_left.bind (run row30308Orientation.signs 11 0xb1a542b963b732b7b597b5a69276957396b793b7b276)) = box30308_15_gram31_run0 := by decide +kernel

private theorem box30308_15_gram31_run : box30308_15_gram30_left.bind (run row30308Orientation.signs 11 0xb1a542b963b732b7b597b5a69276957396b793b7b276) = box30308_15_gram31_run0 :=
  box30308_15_gram31_run0_eq

private def box30308_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram31_run0 0 0 10 11 (127724024125882) false).map Grid.toRows)
private def box30308_15_gram31_left : Option (Grid 12) := box30308_15_gram31_leftRows.map Grid.ofRows
private theorem box30308_15_gram31_left_eq : splitChild? row30308Orientation.signs box30308_15_gram31_run0 0 0 10 11 (127724024125882) false = box30308_15_gram31_left := by decide +kernel

private def box30308_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram31_run0 0 0 10 11 (127724024125882) true).map Grid.toRows)
private def box30308_15_gram31_right : Option (Grid 12) := box30308_15_gram31_rightRows.map Grid.ofRows
private theorem box30308_15_gram31_right_eq : splitChild? row30308Orientation.signs box30308_15_gram31_run0 0 0 10 11 (127724024125882) true = box30308_15_gram31_right := by decide +kernel

private def box30308_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram31_left.bind (run row30308Orientation.signs 11 0x21b5b1a5b19491636152312065ba21ba65b7b5a7b5a6))).map Grid.toRows)
private def box30308_15_gram32_run0 : Option (Grid 12) := box30308_15_gram32_run0Rows.map Grid.ofRows
private theorem box30308_15_gram32_run0_eq : (box30308_15_gram31_left.bind (run row30308Orientation.signs 11 0x21b5b1a5b19491636152312065ba21ba65b7b5a7b5a6)) = box30308_15_gram32_run0 := by decide +kernel

private theorem box30308_15_gram32_run : box30308_15_gram31_left.bind (run row30308Orientation.signs 11 0x21b5b1a5b19491636152312065ba21ba65b7b5a7b5a6) = box30308_15_gram32_run0 :=
  box30308_15_gram32_run0_eq

def box30308_15_gram32 : Tree 12 := .close 11 0x21b5b1a5b19491636152312065ba21ba65b7b5a7b5a6
private theorem box30308_15_gram32_checked : box30308_15_gram32.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box30308_15_gram32_run (by decide +kernel)

private def box30308_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram31_right.bind (run row30308Orientation.signs 26 0x916461939163647261524251312021a964b863a854b792b742b732b7b5a691a465b392b386ba74b9b4a9a4b8b3a8a3b7b5a7a2b6))).map Grid.toRows)
private def box30308_15_gram33_run0 : Option (Grid 12) := box30308_15_gram33_run0Rows.map Grid.ofRows
private theorem box30308_15_gram33_run0_eq : (box30308_15_gram31_right.bind (run row30308Orientation.signs 26 0x916461939163647261524251312021a964b863a854b792b742b732b7b5a691a465b392b386ba74b9b4a9a4b8b3a8a3b7b5a7a2b6)) = box30308_15_gram33_run0 := by decide +kernel

private theorem box30308_15_gram33_run : box30308_15_gram31_right.bind (run row30308Orientation.signs 26 0x916461939163647261524251312021a964b863a854b792b742b732b7b5a691a465b392b386ba74b9b4a9a4b8b3a8a3b7b5a7a2b6) = box30308_15_gram33_run0 :=
  box30308_15_gram33_run0_eq

def box30308_15_gram33 : Tree 12 := .close 26 0x916461939163647261524251312021a964b863a854b792b742b732b7b5a691a465b392b386ba74b9b4a9a4b8b3a8a3b7b5a7a2b6
private theorem box30308_15_gram33_checked : box30308_15_gram33.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram31_right = true :=
  Tree.checkToFrom_close_eq box30308_15_gram33_run (by decide +kernel)

def box30308_15_gram31 : Tree 12 := .split 11 0xb1a542b963b732b7b597b5a69276957396b793b7b276 10 11 (127724024125882) box30308_15_gram32 box30308_15_gram33
private theorem box30308_15_gram31_checked : box30308_15_gram31.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box30308_15_gram31_run box30308_15_gram31_left_eq box30308_15_gram31_right_eq box30308_15_gram32_checked box30308_15_gram33_checked

private def box30308_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram30_right.bind (run row30308Orientation.signs 21 0xa29142b7429732b5b1a5719565b321a995b793b792b7b5979276b573957374b9b3a896b7a3b793b763b7))).map Grid.toRows)
private def box30308_15_gram34_run0 : Option (Grid 12) := box30308_15_gram34_run0Rows.map Grid.ofRows
private theorem box30308_15_gram34_run0_eq : (box30308_15_gram30_right.bind (run row30308Orientation.signs 21 0xa29142b7429732b5b1a5719565b321a995b793b792b7b5979276b573957374b9b3a896b7a3b793b763b7)) = box30308_15_gram34_run0 := by decide +kernel

private theorem box30308_15_gram34_run : box30308_15_gram30_right.bind (run row30308Orientation.signs 21 0xa29142b7429732b5b1a5719565b321a995b793b792b7b5979276b573957374b9b3a896b7a3b793b763b7) = box30308_15_gram34_run0 :=
  box30308_15_gram34_run0_eq

private def box30308_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram34_run0 0 0 10 11 (127724024125882) false).map Grid.toRows)
private def box30308_15_gram34_left : Option (Grid 12) := box30308_15_gram34_leftRows.map Grid.ofRows
private theorem box30308_15_gram34_left_eq : splitChild? row30308Orientation.signs box30308_15_gram34_run0 0 0 10 11 (127724024125882) false = box30308_15_gram34_left := by decide +kernel

private def box30308_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram34_run0 0 0 10 11 (127724024125882) true).map Grid.toRows)
private def box30308_15_gram34_right : Option (Grid 12) := box30308_15_gram34_rightRows.map Grid.ofRows
private theorem box30308_15_gram34_right_eq : splitChild? row30308Orientation.signs box30308_15_gram34_run0 0 0 10 11 (127724024125882) true = box30308_15_gram34_right := by decide +kernel

private def box30308_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram34_left.bind (run row30308Orientation.signs 21 0x91646193916361726471312074b964b863a821b76197b4a671b5b1a564726152425186ba21ba54b7b5a6))).map Grid.toRows)
private def box30308_15_gram35_run0 : Option (Grid 12) := box30308_15_gram35_run0Rows.map Grid.ofRows
private theorem box30308_15_gram35_run0_eq : (box30308_15_gram34_left.bind (run row30308Orientation.signs 21 0x91646193916361726471312074b964b863a821b76197b4a671b5b1a564726152425186ba21ba54b7b5a6)) = box30308_15_gram35_run0 := by decide +kernel

private theorem box30308_15_gram35_run : box30308_15_gram34_left.bind (run row30308Orientation.signs 21 0x91646193916361726471312074b964b863a821b76197b4a671b5b1a564726152425186ba21ba54b7b5a6) = box30308_15_gram35_run0 :=
  box30308_15_gram35_run0_eq

def box30308_15_gram35 : Tree 12 := .close 21 0x91646193916361726471312074b964b863a821b76197b4a671b5b1a564726152425186ba21ba54b7b5a6
private theorem box30308_15_gram35_checked : box30308_15_gram35.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram34_left = true :=
  Tree.checkToFrom_close_eq box30308_15_gram35_run (by decide +kernel)

private def box30308_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram34_right.bind (run row30308Orientation.signs 16 0xb1a6b1946194617461939163647261524251312063ba54b7a3b721b771b5b1a5))).map Grid.toRows)
private def box30308_15_gram36_run0 : Option (Grid 12) := box30308_15_gram36_run0Rows.map Grid.ofRows
private theorem box30308_15_gram36_run0_eq : (box30308_15_gram34_right.bind (run row30308Orientation.signs 16 0xb1a6b1946194617461939163647261524251312063ba54b7a3b721b771b5b1a5)) = box30308_15_gram36_run0 := by decide +kernel

private theorem box30308_15_gram36_run : box30308_15_gram34_right.bind (run row30308Orientation.signs 16 0xb1a6b1946194617461939163647261524251312063ba54b7a3b721b771b5b1a5) = box30308_15_gram36_run0 :=
  box30308_15_gram36_run0_eq

def box30308_15_gram36 : Tree 12 := .close 16 0xb1a6b1946194617461939163647261524251312063ba54b7a3b721b771b5b1a5
private theorem box30308_15_gram36_checked : box30308_15_gram36.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram34_right = true :=
  Tree.checkToFrom_close_eq box30308_15_gram36_run (by decide +kernel)

def box30308_15_gram34 : Tree 12 := .split 21 0xa29142b7429732b5b1a5719565b321a995b793b792b7b5979276b573957374b9b3a896b7a3b793b763b7 10 11 (127724024125882) box30308_15_gram35 box30308_15_gram36
private theorem box30308_15_gram34_checked : box30308_15_gram34.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box30308_15_gram34_run box30308_15_gram34_left_eq box30308_15_gram34_right_eq box30308_15_gram35_checked box30308_15_gram36_checked

def box30308_15_gram30 : Tree 12 := .split 2 0x64b886ba 7 11 (61410539985247) box30308_15_gram31 box30308_15_gram34
private theorem box30308_15_gram30_checked : box30308_15_gram30.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram29_left = true :=
  Tree.checkToFrom_split_eq box30308_15_gram30_run box30308_15_gram30_left_eq box30308_15_gram30_right_eq box30308_15_gram31_checked box30308_15_gram34_checked

private def box30308_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram29_right.bind (run row30308Orientation.signs 23 0xb1a6b19461b3b193619391636152312021a963a893b732b5b1a591a465b3b57386bab4a9a4b8b3a8a3b7b5a7a2b6))).map Grid.toRows)
private def box30308_15_gram37_run0 : Option (Grid 12) := box30308_15_gram37_run0Rows.map Grid.ofRows
private theorem box30308_15_gram37_run0_eq : (box30308_15_gram29_right.bind (run row30308Orientation.signs 23 0xb1a6b19461b3b193619391636152312021a963a893b732b5b1a591a465b3b57386bab4a9a4b8b3a8a3b7b5a7a2b6)) = box30308_15_gram37_run0 := by decide +kernel

private theorem box30308_15_gram37_run : box30308_15_gram29_right.bind (run row30308Orientation.signs 23 0xb1a6b19461b3b193619391636152312021a963a893b732b5b1a591a465b3b57386bab4a9a4b8b3a8a3b7b5a7a2b6) = box30308_15_gram37_run0 :=
  box30308_15_gram37_run0_eq

def box30308_15_gram37 : Tree 12 := .close 23 0xb1a6b19461b3b193619391636152312021a963a893b732b5b1a591a465b3b57386bab4a9a4b8b3a8a3b7b5a7a2b6
private theorem box30308_15_gram37_checked : box30308_15_gram37.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box30308_15_gram37_run (by decide +kernel)

def box30308_15_gram29 : Tree 12 := .split 6 0x9276b3a896b7a3b763b792b7 10 11 (138165150853548) box30308_15_gram30 box30308_15_gram37
private theorem box30308_15_gram29_checked : box30308_15_gram29.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram23_right = true :=
  Tree.checkToFrom_split_eq box30308_15_gram29_run box30308_15_gram29_left_eq box30308_15_gram29_right_eq box30308_15_gram30_checked box30308_15_gram37_checked

def box30308_15_gram23 : Tree 12 := .split 3 0xb19491a4a4b8 7 11 (50899150641365) box30308_15_gram24 box30308_15_gram29
private theorem box30308_15_gram23_checked : box30308_15_gram23.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram22_left = true :=
  Tree.checkToFrom_split_eq box30308_15_gram23_run box30308_15_gram23_left_eq box30308_15_gram23_right_eq box30308_15_gram24_checked box30308_15_gram29_checked

private def box30308_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram22_right.bind (run row30308Orientation.signs 19 0x827632b5b1943270b1a964b886b7b2a691a4a4b8b57387ba86bab4a9b3a8a9b7a3b7b5a7a2b6))).map Grid.toRows)
private def box30308_15_gram38_run0 : Option (Grid 12) := box30308_15_gram38_run0Rows.map Grid.ofRows
private theorem box30308_15_gram38_run0_eq : (box30308_15_gram22_right.bind (run row30308Orientation.signs 19 0x827632b5b1943270b1a964b886b7b2a691a4a4b8b57387ba86bab4a9b3a8a9b7a3b7b5a7a2b6)) = box30308_15_gram38_run0 := by decide +kernel

private theorem box30308_15_gram38_run : box30308_15_gram22_right.bind (run row30308Orientation.signs 19 0x827632b5b1943270b1a964b886b7b2a691a4a4b8b57387ba86bab4a9b3a8a9b7a3b7b5a7a2b6) = box30308_15_gram38_run0 :=
  box30308_15_gram38_run0_eq

private def box30308_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram38_run0 0 0 7 11 (50899150641365) false).map Grid.toRows)
private def box30308_15_gram38_left : Option (Grid 12) := box30308_15_gram38_leftRows.map Grid.ofRows
private theorem box30308_15_gram38_left_eq : splitChild? row30308Orientation.signs box30308_15_gram38_run0 0 0 7 11 (50899150641365) false = box30308_15_gram38_left := by decide +kernel

private def box30308_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram38_run0 0 0 7 11 (50899150641365) true).map Grid.toRows)
private def box30308_15_gram38_right : Option (Grid 12) := box30308_15_gram38_rightRows.map Grid.ofRows
private theorem box30308_15_gram38_right_eq : splitChild? row30308Orientation.signs box30308_15_gram38_run0 0 0 7 11 (50899150641365) true = box30308_15_gram38_right := by decide +kernel

private def box30308_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram38_left.bind (run row30308Orientation.signs 32 0xb251b531312031a921b7b197b1a632b5a17591b471b461a471b374b2615274514251b531312074b954b865b764b742b7b4a6b1a632b5a17565b371b321b371b2615264a17451b5313120b1a661a461b321b371b26472b1526152425132703120b19421b3706360323270312064b742b721b732b5428591a465b3706371b2b152603274b954b8a9b793b763b721b7b5a7b27671b3))).map Grid.toRows)
private def box30308_15_gram39_run0 : Option (Grid 12) := box30308_15_gram39_run0Rows.map Grid.ofRows
private theorem box30308_15_gram39_run0_eq : (box30308_15_gram38_left.bind (run row30308Orientation.signs 32 0xb251b531312031a921b7b197b1a632b5a17591b471b461a471b374b2615274514251b531312074b954b865b764b742b7b4a6b1a632b5a17565b371b321b371b2615264a17451b5313120b1a661a461b321b371b26472b1526152425132703120b19421b3706360323270312064b742b721b732b5428591a465b3706371b2b152603274b954b8a9b793b763b721b7b5a7b27671b3)) = box30308_15_gram39_run0 := by decide +kernel

private def box30308_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram39_run0.bind (run row30308Orientation.signs 32 0xb251b531312031a921b7b197b1a632b5a17591b471b461a471b374b2615274514251b531312074b954b865b764b742b7b4a6b1a632b5a17565b371b321b371b2615264a17451b5313120b1a661a461b321b371b2))).map Grid.toRows)
private def box30308_15_gram39_run32 : Option (Grid 12) := box30308_15_gram39_run32Rows.map Grid.ofRows
private theorem box30308_15_gram39_run32_eq : (box30308_15_gram39_run0.bind (run row30308Orientation.signs 32 0xb251b531312031a921b7b197b1a632b5a17591b471b461a471b374b2615274514251b531312074b954b865b764b742b7b4a6b1a632b5a17565b371b321b371b2615264a17451b5313120b1a661a461b321b371b2)) = box30308_15_gram39_run32 := by decide +kernel

private def box30308_15_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram39_run32.bind (run row30308Orientation.signs 10 0xb251b531312031a921b7b197b1a632b5a17591b4))).map Grid.toRows)
private def box30308_15_gram39_run64 : Option (Grid 12) := box30308_15_gram39_run64Rows.map Grid.ofRows
private theorem box30308_15_gram39_run64_eq : (box30308_15_gram39_run32.bind (run row30308Orientation.signs 10 0xb251b531312031a921b7b197b1a632b5a17591b4)) = box30308_15_gram39_run64 := by decide +kernel

private theorem box30308_15_gram39_run : box30308_15_gram38_left.bind (run row30308Orientation.signs 74 0xb251b531312031a921b7b197b1a632b5a17591b471b461a471b374b2615274514251b531312074b954b865b764b742b7b4a6b1a632b5a17565b371b321b371b2615264a17451b5313120b1a661a461b321b371b26472b1526152425132703120b19421b3706360323270312064b742b721b732b5428591a465b3706371b2b152603274b954b8a9b793b763b721b7b5a7b27671b3) = box30308_15_gram39_run64 :=
  run_from_eq row30308Orientation.signs 32 42 0xb251b531312031a921b7b197b1a632b5a17591b471b461a471b374b2615274514251b531312074b954b865b764b742b7b4a6b1a632b5a17565b371b321b371b2615264a17451b5313120b1a661a461b321b371b26472b1526152425132703120b19421b3706360323270312064b742b721b732b5428591a465b3706371b2b152603274b954b8a9b793b763b721b7b5a7b27671b3 box30308_15_gram39_run0_eq (run_from_eq row30308Orientation.signs 32 10 0xb251b531312031a921b7b197b1a632b5a17591b471b461a471b374b2615274514251b531312074b954b865b764b742b7b4a6b1a632b5a17565b371b321b371b2615264a17451b5313120b1a661a461b321b371b2 box30308_15_gram39_run32_eq (box30308_15_gram39_run64_eq))

def box30308_15_gram39 : Tree 12 := .close 74 0xb251b531312031a921b7b197b1a632b5a17591b471b461a471b374b2615274514251b531312074b954b865b764b742b7b4a6b1a632b5a17565b371b321b371b2615264a17451b5313120b1a661a461b321b371b26472b1526152425132703120b19421b3706360323270312064b742b721b732b5428591a465b3706371b2b152603274b954b8a9b793b763b721b7b5a7b27671b3
private theorem box30308_15_gram39_checked : box30308_15_gram39.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box30308_15_gram39_run (by decide +kernel)

private def box30308_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram38_right.bind (run row30308Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30308_15_gram40_run0 : Option (Grid 12) := box30308_15_gram40_run0Rows.map Grid.ofRows
private theorem box30308_15_gram40_run0_eq : (box30308_15_gram38_right.bind (run row30308Orientation.signs 1 0xb0a7)) = box30308_15_gram40_run0 := by decide +kernel

private theorem box30308_15_gram40_run : box30308_15_gram38_right.bind (run row30308Orientation.signs 1 0xb0a7) = box30308_15_gram40_run0 :=
  box30308_15_gram40_run0_eq

def box30308_15_gram40 : Tree 12 := .close 1 0xb0a7
private theorem box30308_15_gram40_checked : box30308_15_gram40.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box30308_15_gram40_run (by decide +kernel)

def box30308_15_gram38 : Tree 12 := .split 19 0x827632b5b1943270b1a964b886b7b2a691a4a4b8b57387ba86bab4a9b3a8a9b7a3b7b5a7a2b6 7 11 (50899150641365) box30308_15_gram39 box30308_15_gram40
private theorem box30308_15_gram38_checked : box30308_15_gram38.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram22_right = true :=
  Tree.checkToFrom_split_eq box30308_15_gram38_run box30308_15_gram38_left_eq box30308_15_gram38_right_eq box30308_15_gram39_checked box30308_15_gram40_checked

def box30308_15_gram22 : Tree 12 := .split 2 0x82b6b276 10 11 (159047404308879) box30308_15_gram23 box30308_15_gram38
private theorem box30308_15_gram22_checked : box30308_15_gram22.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram21_left = true :=
  Tree.checkToFrom_split_eq box30308_15_gram22_run box30308_15_gram22_left_eq box30308_15_gram22_right_eq box30308_15_gram23_checked box30308_15_gram38_checked

private def box30308_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram21_right.bind (run row30308Orientation.signs 17 0xb3a8b194ba7386bab3a893b791a4ba73a4b8b3a886b7b487875353a7a3b7b5a7ba76))).map Grid.toRows)
private def box30308_15_gram41_run0 : Option (Grid 12) := box30308_15_gram41_run0Rows.map Grid.ofRows
private theorem box30308_15_gram41_run0_eq : (box30308_15_gram21_right.bind (run row30308Orientation.signs 17 0xb3a8b194ba7386bab3a893b791a4ba73a4b8b3a886b7b487875353a7a3b7b5a7ba76)) = box30308_15_gram41_run0 := by decide +kernel

private theorem box30308_15_gram41_run : box30308_15_gram21_right.bind (run row30308Orientation.signs 17 0xb3a8b194ba7386bab3a893b791a4ba73a4b8b3a886b7b487875353a7a3b7b5a7ba76) = box30308_15_gram41_run0 :=
  box30308_15_gram41_run0_eq

private def box30308_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram41_run0 0 0 7 11 (92944708016892) false).map Grid.toRows)
private def box30308_15_gram41_left : Option (Grid 12) := box30308_15_gram41_leftRows.map Grid.ofRows
private theorem box30308_15_gram41_left_eq : splitChild? row30308Orientation.signs box30308_15_gram41_run0 0 0 7 11 (92944708016892) false = box30308_15_gram41_left := by decide +kernel

private def box30308_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30308Orientation.signs box30308_15_gram41_run0 0 0 7 11 (92944708016892) true).map Grid.toRows)
private def box30308_15_gram41_right : Option (Grid 12) := box30308_15_gram41_rightRows.map Grid.ofRows
private theorem box30308_15_gram41_right_eq : splitChild? row30308Orientation.signs box30308_15_gram41_run0 0 0 7 11 (92944708016892) true = box30308_15_gram41_right := by decide +kernel

private def box30308_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram41_left.bind (run row30308Orientation.signs 30 0x41b991b7b1a67196917696b36172615261a9b3a863a893b721b7619771b5b1a5719596b3ba7386bab3a863a895b793b763b7b597b27695b3ba73b573))).map Grid.toRows)
private def box30308_15_gram42_run0 : Option (Grid 12) := box30308_15_gram42_run0Rows.map Grid.ofRows
private theorem box30308_15_gram42_run0_eq : (box30308_15_gram41_left.bind (run row30308Orientation.signs 30 0x41b991b7b1a67196917696b36172615261a9b3a863a893b721b7619771b5b1a5719596b3ba7386bab3a863a895b793b763b7b597b27695b3ba73b573)) = box30308_15_gram42_run0 := by decide +kernel

private theorem box30308_15_gram42_run : box30308_15_gram41_left.bind (run row30308Orientation.signs 30 0x41b991b7b1a67196917696b36172615261a9b3a863a893b721b7619771b5b1a5719596b3ba7386bab3a863a895b793b763b7b597b27695b3ba73b573) = box30308_15_gram42_run0 :=
  box30308_15_gram42_run0_eq

def box30308_15_gram42 : Tree 12 := .close 30 0x41b991b7b1a67196917696b36172615261a9b3a863a893b721b7619771b5b1a5719596b3ba7386bab3a863a895b793b763b7b597b27695b3ba73b573
private theorem box30308_15_gram42_checked : box30308_15_gram42.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box30308_15_gram42_run (by decide +kernel)

private def box30308_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram41_right.bind (run row30308Orientation.signs 1 0xb0a7))).map Grid.toRows)
private def box30308_15_gram43_run0 : Option (Grid 12) := box30308_15_gram43_run0Rows.map Grid.ofRows
private theorem box30308_15_gram43_run0_eq : (box30308_15_gram41_right.bind (run row30308Orientation.signs 1 0xb0a7)) = box30308_15_gram43_run0 := by decide +kernel

private theorem box30308_15_gram43_run : box30308_15_gram41_right.bind (run row30308Orientation.signs 1 0xb0a7) = box30308_15_gram43_run0 :=
  box30308_15_gram43_run0_eq

def box30308_15_gram43 : Tree 12 := .close 1 0xb0a7
private theorem box30308_15_gram43_checked : box30308_15_gram43.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box30308_15_gram43_run (by decide +kernel)

def box30308_15_gram41 : Tree 12 := .split 17 0xb3a8b194ba7386bab3a893b791a4ba73a4b8b3a886b7b487875353a7a3b7b5a7ba76 7 11 (92944708016892) box30308_15_gram42 box30308_15_gram43
private theorem box30308_15_gram41_checked : box30308_15_gram41.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram21_right = true :=
  Tree.checkToFrom_split_eq box30308_15_gram41_run box30308_15_gram41_left_eq box30308_15_gram41_right_eq box30308_15_gram42_checked box30308_15_gram43_checked

def box30308_15_gram21 : Tree 12 := .split 2 0xb4a9a2b6 7 11 (71921929329129) box30308_15_gram22 box30308_15_gram41
private theorem box30308_15_gram21_checked : box30308_15_gram21.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box30308_15_gram21_run box30308_15_gram21_left_eq box30308_15_gram21_right_eq box30308_15_gram22_checked box30308_15_gram41_checked

def box30308_15_gram1 : Tree 12 := .split 0 0x0 10 11 (117282897398217) box30308_15_gram2 box30308_15_gram21
private theorem box30308_15_gram1_checked : box30308_15_gram1.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box30308_15_gram1_run box30308_15_gram1_left_eq box30308_15_gram1_right_eq box30308_15_gram2_checked box30308_15_gram21_checked

private def box30308_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30308_15_gram0_right.bind (run row30308Orientation.signs 1 0xb397))).map Grid.toRows)
private def box30308_15_gram44_run0 : Option (Grid 12) := box30308_15_gram44_run0Rows.map Grid.ofRows
private theorem box30308_15_gram44_run0_eq : (box30308_15_gram0_right.bind (run row30308Orientation.signs 1 0xb397)) = box30308_15_gram44_run0 := by decide +kernel

private theorem box30308_15_gram44_run : box30308_15_gram0_right.bind (run row30308Orientation.signs 1 0xb397) = box30308_15_gram44_run0 :=
  box30308_15_gram44_run0_eq

def box30308_15_gram44 : Tree 12 := .close 1 0xb397
private theorem box30308_15_gram44_checked : box30308_15_gram44.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_gram0_right = true :=
  Tree.checkToFrom_close_eq box30308_15_gram44_run (by decide +kernel)

def box30308_15_gram0 : Tree 12 := .split 6 0xba76a27691a48753657254a1 7 11 (113967486704656) box30308_15_gram1 box30308_15_gram44
private theorem box30308_15_gram0_checked : box30308_15_gram0.checkToFrom row30308Orientation.signs (fun _ => false) box30308_15_start = true :=
  Tree.checkToFrom_split_eq box30308_15_gram0_run box30308_15_gram0_left_eq box30308_15_gram0_right_eq box30308_15_gram1_checked box30308_15_gram44_checked

def box30308_15 : CoherenceTree 12 := .box box30308_15_gram0

theorem box30308_15_checked : box30308_15.withAngles row30308Pattern row30308Orientation.signs row30308Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30308Pattern) (s := row30308Orientation.signs) (cuts := row30308Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30308_15_gram0)
    box30308_15_start_eq box30308_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
