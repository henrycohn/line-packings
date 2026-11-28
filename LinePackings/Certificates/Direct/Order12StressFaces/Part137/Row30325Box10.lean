module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30325 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30325_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30325Pattern row30325Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box30325_10_start : Option (Grid 12) := box30325_10_startRows.map Grid.ofRows
private theorem box30325_10_start_eq : (some (angleStart row30325Pattern row30325Cuts (207482242207841, 207851678114774))) = box30325_10_start := by decide +kernel

private def box30325_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_10_start.bind (run row30325Orientation.signs 7 0x7063603295b1b37691b46582a862))).map Grid.toRows)
private def box30325_10_gram0_run0 : Option (Grid 12) := box30325_10_gram0_run0Rows.map Grid.ofRows
private theorem box30325_10_gram0_run0_eq : (box30325_10_start.bind (run row30325Orientation.signs 7 0x7063603295b1b37691b46582a862)) = box30325_10_gram0_run0 := by decide +kernel

private theorem box30325_10_gram0_run : box30325_10_start.bind (run row30325Orientation.signs 7 0x7063603295b1b37691b46582a862) = box30325_10_gram0_run0 :=
  box30325_10_gram0_run0_eq

private def box30325_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_10_gram0_run0 0 0 10 11 (118224929257558) false).map Grid.toRows)
private def box30325_10_gram0_left : Option (Grid 12) := box30325_10_gram0_leftRows.map Grid.ofRows
private theorem box30325_10_gram0_left_eq : splitChild? row30325Orientation.signs box30325_10_gram0_run0 0 0 10 11 (118224929257558) false = box30325_10_gram0_left := by decide +kernel

private def box30325_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_10_gram0_run0 0 0 10 11 (118224929257558) true).map Grid.toRows)
private def box30325_10_gram0_right : Option (Grid 12) := box30325_10_gram0_rightRows.map Grid.ofRows
private theorem box30325_10_gram0_right_eq : splitChild? row30325Orientation.signs box30325_10_gram0_run0 0 0 10 11 (118224929257558) true = box30325_10_gram0_right := by decide +kernel

private def box30325_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_10_gram0_left.bind (run row30325Orientation.signs 1 0xa1b5))).map Grid.toRows)
private def box30325_10_gram1_run0 : Option (Grid 12) := box30325_10_gram1_run0Rows.map Grid.ofRows
private theorem box30325_10_gram1_run0_eq : (box30325_10_gram0_left.bind (run row30325Orientation.signs 1 0xa1b5)) = box30325_10_gram1_run0 := by decide +kernel

private theorem box30325_10_gram1_run : box30325_10_gram0_left.bind (run row30325Orientation.signs 1 0xa1b5) = box30325_10_gram1_run0 :=
  box30325_10_gram1_run0_eq

private def box30325_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_10_gram1_run0 0 0 6 10 (-107135452543290) false).map Grid.toRows)
private def box30325_10_gram1_left : Option (Grid 12) := box30325_10_gram1_leftRows.map Grid.ofRows
private theorem box30325_10_gram1_left_eq : splitChild? row30325Orientation.signs box30325_10_gram1_run0 0 0 6 10 (-107135452543290) false = box30325_10_gram1_left := by decide +kernel

private def box30325_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_10_gram1_run0 0 0 6 10 (-107135452543290) true).map Grid.toRows)
private def box30325_10_gram1_right : Option (Grid 12) := box30325_10_gram1_rightRows.map Grid.ofRows
private theorem box30325_10_gram1_right_eq : splitChild? row30325Orientation.signs box30325_10_gram1_run0 0 0 6 10 (-107135452543290) true = box30325_10_gram1_right := by decide +kernel

private def box30325_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_10_gram1_left.bind (run row30325Orientation.signs 1 0xa296))).map Grid.toRows)
private def box30325_10_gram2_run0 : Option (Grid 12) := box30325_10_gram2_run0Rows.map Grid.ofRows
private theorem box30325_10_gram2_run0_eq : (box30325_10_gram1_left.bind (run row30325Orientation.signs 1 0xa296)) = box30325_10_gram2_run0 := by decide +kernel

private theorem box30325_10_gram2_run : box30325_10_gram1_left.bind (run row30325Orientation.signs 1 0xa296) = box30325_10_gram2_run0 :=
  box30325_10_gram2_run0_eq

def box30325_10_gram2 : Tree 12 := .close 1 0xa296
private theorem box30325_10_gram2_checked : box30325_10_gram2.checkToFrom row30325Orientation.signs (fun _ => false) box30325_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box30325_10_gram2_run (by decide +kernel)

private theorem box30325_10_gram3_run : box30325_10_gram1_right.bind (run row30325Orientation.signs 0 0x0) = box30325_10_gram1_right :=
  run_from_zero row30325Orientation.signs 0 box30325_10_gram1_right

private def box30325_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_10_gram1_right 0 0 10 11 (73411554828950) false).map Grid.toRows)
private def box30325_10_gram3_left : Option (Grid 12) := box30325_10_gram3_leftRows.map Grid.ofRows
private theorem box30325_10_gram3_left_eq : splitChild? row30325Orientation.signs box30325_10_gram1_right 0 0 10 11 (73411554828950) false = box30325_10_gram3_left := by decide +kernel

private def box30325_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_10_gram1_right 0 0 10 11 (73411554828950) true).map Grid.toRows)
private def box30325_10_gram3_right : Option (Grid 12) := box30325_10_gram3_rightRows.map Grid.ofRows
private theorem box30325_10_gram3_right_eq : splitChild? row30325Orientation.signs box30325_10_gram1_right 0 0 10 11 (73411554828950) true = box30325_10_gram3_right := by decide +kernel

private def box30325_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_10_gram3_left.bind (run row30325Orientation.signs 3 0xa941a4b9a1b9))).map Grid.toRows)
private def box30325_10_gram4_run0 : Option (Grid 12) := box30325_10_gram4_run0Rows.map Grid.ofRows
private theorem box30325_10_gram4_run0_eq : (box30325_10_gram3_left.bind (run row30325Orientation.signs 3 0xa941a4b9a1b9)) = box30325_10_gram4_run0 := by decide +kernel

private theorem box30325_10_gram4_run : box30325_10_gram3_left.bind (run row30325Orientation.signs 3 0xa941a4b9a1b9) = box30325_10_gram4_run0 :=
  box30325_10_gram4_run0_eq

def box30325_10_gram4 : Tree 12 := .close 3 0xa941a4b9a1b9
private theorem box30325_10_gram4_checked : box30325_10_gram4.checkToFrom row30325Orientation.signs (fun _ => false) box30325_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box30325_10_gram4_run (by decide +kernel)

private theorem box30325_10_gram5_run : box30325_10_gram3_right.bind (run row30325Orientation.signs 0 0x0) = box30325_10_gram3_right :=
  run_from_zero row30325Orientation.signs 0 box30325_10_gram3_right

private def box30325_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_10_gram3_right 0 0 6 10 (-65770585703770) false).map Grid.toRows)
private def box30325_10_gram5_left : Option (Grid 12) := box30325_10_gram5_leftRows.map Grid.ofRows
private theorem box30325_10_gram5_left_eq : splitChild? row30325Orientation.signs box30325_10_gram3_right 0 0 6 10 (-65770585703770) false = box30325_10_gram5_left := by decide +kernel

private def box30325_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_10_gram3_right 0 0 6 10 (-65770585703770) true).map Grid.toRows)
private def box30325_10_gram5_right : Option (Grid 12) := box30325_10_gram5_rightRows.map Grid.ofRows
private theorem box30325_10_gram5_right_eq : splitChild? row30325Orientation.signs box30325_10_gram3_right 0 0 6 10 (-65770585703770) true = box30325_10_gram5_right := by decide +kernel

private def box30325_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_10_gram5_left.bind (run row30325Orientation.signs 5 0xb296937697a692a672a6))).map Grid.toRows)
private def box30325_10_gram6_run0 : Option (Grid 12) := box30325_10_gram6_run0Rows.map Grid.ofRows
private theorem box30325_10_gram6_run0_eq : (box30325_10_gram5_left.bind (run row30325Orientation.signs 5 0xb296937697a692a672a6)) = box30325_10_gram6_run0 := by decide +kernel

private theorem box30325_10_gram6_run : box30325_10_gram5_left.bind (run row30325Orientation.signs 5 0xb296937697a692a672a6) = box30325_10_gram6_run0 :=
  box30325_10_gram6_run0_eq

private def box30325_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_10_gram6_run0 0 0 10 11 (95818242043254) false).map Grid.toRows)
private def box30325_10_gram6_left : Option (Grid 12) := box30325_10_gram6_leftRows.map Grid.ofRows
private theorem box30325_10_gram6_left_eq : splitChild? row30325Orientation.signs box30325_10_gram6_run0 0 0 10 11 (95818242043254) false = box30325_10_gram6_left := by decide +kernel

private def box30325_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_10_gram6_run0 0 0 10 11 (95818242043254) true).map Grid.toRows)
private def box30325_10_gram6_right : Option (Grid 12) := box30325_10_gram6_rightRows.map Grid.ofRows
private theorem box30325_10_gram6_right_eq : splitChild? row30325Orientation.signs box30325_10_gram6_run0 0 0 10 11 (95818242043254) true = box30325_10_gram6_right := by decide +kernel

private def box30325_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_10_gram6_left.bind (run row30325Orientation.signs 5 0xa2b9b2a992a6a29692ba))).map Grid.toRows)
private def box30325_10_gram7_run0 : Option (Grid 12) := box30325_10_gram7_run0Rows.map Grid.ofRows
private theorem box30325_10_gram7_run0_eq : (box30325_10_gram6_left.bind (run row30325Orientation.signs 5 0xa2b9b2a992a6a29692ba)) = box30325_10_gram7_run0 := by decide +kernel

private theorem box30325_10_gram7_run : box30325_10_gram6_left.bind (run row30325Orientation.signs 5 0xa2b9b2a992a6a29692ba) = box30325_10_gram7_run0 :=
  box30325_10_gram7_run0_eq

def box30325_10_gram7 : Tree 12 := .close 5 0xa2b9b2a992a6a29692ba
private theorem box30325_10_gram7_checked : box30325_10_gram7.checkToFrom row30325Orientation.signs (fun _ => false) box30325_10_gram6_left = true :=
  Tree.checkToFrom_close_eq box30325_10_gram7_run (by decide +kernel)

private def box30325_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_10_gram6_right.bind (run row30325Orientation.signs 32 0x312031b932a8a3b7b3a793a7219793a6a8967285716393a2a3829872a3726172b362873297b172913210a89631767163a86298626152312071b921b961a992a6a2b572b571a575ba65baa1b9b2a6))).map Grid.toRows)
private def box30325_10_gram8_run0 : Option (Grid 12) := box30325_10_gram8_run0Rows.map Grid.ofRows
private theorem box30325_10_gram8_run0_eq : (box30325_10_gram6_right.bind (run row30325Orientation.signs 32 0x312031b932a8a3b7b3a793a7219793a6a8967285716393a2a3829872a3726172b362873297b172913210a89631767163a86298626152312071b921b961a992a6a2b572b571a575ba65baa1b9b2a6)) = box30325_10_gram8_run0 := by decide +kernel

private def box30325_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_10_gram8_run0.bind (run row30325Orientation.signs 7 0x312031b932a8a3b7b3a793a72197))).map Grid.toRows)
private def box30325_10_gram8_run32 : Option (Grid 12) := box30325_10_gram8_run32Rows.map Grid.ofRows
private theorem box30325_10_gram8_run32_eq : (box30325_10_gram8_run0.bind (run row30325Orientation.signs 7 0x312031b932a8a3b7b3a793a72197)) = box30325_10_gram8_run32 := by decide +kernel

private theorem box30325_10_gram8_run : box30325_10_gram6_right.bind (run row30325Orientation.signs 39 0x312031b932a8a3b7b3a793a7219793a6a8967285716393a2a3829872a3726172b362873297b172913210a89631767163a86298626152312071b921b961a992a6a2b572b571a575ba65baa1b9b2a6) = box30325_10_gram8_run32 :=
  run_from_eq row30325Orientation.signs 32 7 0x312031b932a8a3b7b3a793a7219793a6a8967285716393a2a3829872a3726172b362873297b172913210a89631767163a86298626152312071b921b961a992a6a2b572b571a575ba65baa1b9b2a6 box30325_10_gram8_run0_eq (box30325_10_gram8_run32_eq)

def box30325_10_gram8 : Tree 12 := .close 39 0x312031b932a8a3b7b3a793a7219793a6a8967285716393a2a3829872a3726172b362873297b172913210a89631767163a86298626152312071b921b961a992a6a2b572b571a575ba65baa1b9b2a6
private theorem box30325_10_gram8_checked : box30325_10_gram8.checkToFrom row30325Orientation.signs (fun _ => false) box30325_10_gram6_right = true :=
  Tree.checkToFrom_close_eq box30325_10_gram8_run (by decide +kernel)

def box30325_10_gram6 : Tree 12 := .split 5 0xb296937697a692a672a6 10 11 (95818242043254) box30325_10_gram7 box30325_10_gram8
private theorem box30325_10_gram6_checked : box30325_10_gram6.checkToFrom row30325Orientation.signs (fun _ => false) box30325_10_gram5_left = true :=
  Tree.checkToFrom_split_eq box30325_10_gram6_run box30325_10_gram6_left_eq box30325_10_gram6_right_eq box30325_10_gram7_checked box30325_10_gram8_checked

private def box30325_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_10_gram5_right.bind (run row30325Orientation.signs 2 0x92a6a376))).map Grid.toRows)
private def box30325_10_gram9_run0 : Option (Grid 12) := box30325_10_gram9_run0Rows.map Grid.ofRows
private theorem box30325_10_gram9_run0_eq : (box30325_10_gram5_right.bind (run row30325Orientation.signs 2 0x92a6a376)) = box30325_10_gram9_run0 := by decide +kernel

private theorem box30325_10_gram9_run : box30325_10_gram5_right.bind (run row30325Orientation.signs 2 0x92a6a376) = box30325_10_gram9_run0 :=
  box30325_10_gram9_run0_eq

private def box30325_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_10_gram9_run0 0 0 10 11 (95818242043254) false).map Grid.toRows)
private def box30325_10_gram9_left : Option (Grid 12) := box30325_10_gram9_leftRows.map Grid.ofRows
private theorem box30325_10_gram9_left_eq : splitChild? row30325Orientation.signs box30325_10_gram9_run0 0 0 10 11 (95818242043254) false = box30325_10_gram9_left := by decide +kernel

private def box30325_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_10_gram9_run0 0 0 10 11 (95818242043254) true).map Grid.toRows)
private def box30325_10_gram9_right : Option (Grid 12) := box30325_10_gram9_rightRows.map Grid.ofRows
private theorem box30325_10_gram9_right_eq : splitChild? row30325Orientation.signs box30325_10_gram9_run0 0 0 10 11 (95818242043254) true = box30325_10_gram9_right := by decide +kernel

private def box30325_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_10_gram9_left.bind (run row30325Orientation.signs 6 0x94baa4b9b4a9a4b1a491a1b9))).map Grid.toRows)
private def box30325_10_gram10_run0 : Option (Grid 12) := box30325_10_gram10_run0Rows.map Grid.ofRows
private theorem box30325_10_gram10_run0_eq : (box30325_10_gram9_left.bind (run row30325Orientation.signs 6 0x94baa4b9b4a9a4b1a491a1b9)) = box30325_10_gram10_run0 := by decide +kernel

private theorem box30325_10_gram10_run : box30325_10_gram9_left.bind (run row30325Orientation.signs 6 0x94baa4b9b4a9a4b1a491a1b9) = box30325_10_gram10_run0 :=
  box30325_10_gram10_run0_eq

def box30325_10_gram10 : Tree 12 := .close 6 0x94baa4b9b4a9a4b1a491a1b9
private theorem box30325_10_gram10_checked : box30325_10_gram10.checkToFrom row30325Orientation.signs (fun _ => false) box30325_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box30325_10_gram10_run (by decide +kernel)

private def box30325_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_10_gram9_right.bind (run row30325Orientation.signs 21 0x97b17163312032a631766152a3b7b3a665a361a9a3b753b7b3a672b571a575baa1b921b9a3b7b3a6b2a6))).map Grid.toRows)
private def box30325_10_gram11_run0 : Option (Grid 12) := box30325_10_gram11_run0Rows.map Grid.ofRows
private theorem box30325_10_gram11_run0_eq : (box30325_10_gram9_right.bind (run row30325Orientation.signs 21 0x97b17163312032a631766152a3b7b3a665a361a9a3b753b7b3a672b571a575baa1b921b9a3b7b3a6b2a6)) = box30325_10_gram11_run0 := by decide +kernel

private theorem box30325_10_gram11_run : box30325_10_gram9_right.bind (run row30325Orientation.signs 21 0x97b17163312032a631766152a3b7b3a665a361a9a3b753b7b3a672b571a575baa1b921b9a3b7b3a6b2a6) = box30325_10_gram11_run0 :=
  box30325_10_gram11_run0_eq

private def box30325_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_10_gram11_run0 0 0 6 10 (-45088152284010) false).map Grid.toRows)
private def box30325_10_gram11_left : Option (Grid 12) := box30325_10_gram11_leftRows.map Grid.ofRows
private theorem box30325_10_gram11_left_eq : splitChild? row30325Orientation.signs box30325_10_gram11_run0 0 0 6 10 (-45088152284010) false = box30325_10_gram11_left := by decide +kernel

private def box30325_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_10_gram11_run0 0 0 6 10 (-45088152284010) true).map Grid.toRows)
private def box30325_10_gram11_right : Option (Grid 12) := box30325_10_gram11_rightRows.map Grid.ofRows
private theorem box30325_10_gram11_right_eq : splitChild? row30325Orientation.signs box30325_10_gram11_run0 0 0 6 10 (-45088152284010) true = box30325_10_gram11_right := by decide +kernel

private def box30325_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_10_gram11_left.bind (run row30325Orientation.signs 9 0x7631312071b96197219797a692a672a632a6))).map Grid.toRows)
private def box30325_10_gram12_run0 : Option (Grid 12) := box30325_10_gram12_run0Rows.map Grid.ofRows
private theorem box30325_10_gram12_run0_eq : (box30325_10_gram11_left.bind (run row30325Orientation.signs 9 0x7631312071b96197219797a692a672a632a6)) = box30325_10_gram12_run0 := by decide +kernel

private theorem box30325_10_gram12_run : box30325_10_gram11_left.bind (run row30325Orientation.signs 9 0x7631312071b96197219797a692a672a632a6) = box30325_10_gram12_run0 :=
  box30325_10_gram12_run0_eq

def box30325_10_gram12 : Tree 12 := .close 9 0x7631312071b96197219797a692a672a632a6
private theorem box30325_10_gram12_checked : box30325_10_gram12.checkToFrom row30325Orientation.signs (fun _ => false) box30325_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box30325_10_gram12_run (by decide +kernel)

private def box30325_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_10_gram11_right.bind (run row30325Orientation.signs 14 0x71636152637176312130312065ba61ba21b961a965a7b2a632a6a376))).map Grid.toRows)
private def box30325_10_gram13_run0 : Option (Grid 12) := box30325_10_gram13_run0Rows.map Grid.ofRows
private theorem box30325_10_gram13_run0_eq : (box30325_10_gram11_right.bind (run row30325Orientation.signs 14 0x71636152637176312130312065ba61ba21b961a965a7b2a632a6a376)) = box30325_10_gram13_run0 := by decide +kernel

private theorem box30325_10_gram13_run : box30325_10_gram11_right.bind (run row30325Orientation.signs 14 0x71636152637176312130312065ba61ba21b961a965a7b2a632a6a376) = box30325_10_gram13_run0 :=
  box30325_10_gram13_run0_eq

def box30325_10_gram13 : Tree 12 := .close 14 0x71636152637176312130312065ba61ba21b961a965a7b2a632a6a376
private theorem box30325_10_gram13_checked : box30325_10_gram13.checkToFrom row30325Orientation.signs (fun _ => false) box30325_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box30325_10_gram13_run (by decide +kernel)

def box30325_10_gram11 : Tree 12 := .split 21 0x97b17163312032a631766152a3b7b3a665a361a9a3b753b7b3a672b571a575baa1b921b9a3b7b3a6b2a6 6 10 (-45088152284010) box30325_10_gram12 box30325_10_gram13
private theorem box30325_10_gram11_checked : box30325_10_gram11.checkToFrom row30325Orientation.signs (fun _ => false) box30325_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box30325_10_gram11_run box30325_10_gram11_left_eq box30325_10_gram11_right_eq box30325_10_gram12_checked box30325_10_gram13_checked

def box30325_10_gram9 : Tree 12 := .split 2 0x92a6a376 10 11 (95818242043254) box30325_10_gram10 box30325_10_gram11
private theorem box30325_10_gram9_checked : box30325_10_gram9.checkToFrom row30325Orientation.signs (fun _ => false) box30325_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box30325_10_gram9_run box30325_10_gram9_left_eq box30325_10_gram9_right_eq box30325_10_gram10_checked box30325_10_gram11_checked

def box30325_10_gram5 : Tree 12 := .split 0 0x0 6 10 (-65770585703770) box30325_10_gram6 box30325_10_gram9
private theorem box30325_10_gram5_checked : box30325_10_gram5.checkToFrom row30325Orientation.signs (fun _ => false) box30325_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box30325_10_gram5_run box30325_10_gram5_left_eq box30325_10_gram5_right_eq box30325_10_gram6_checked box30325_10_gram9_checked

def box30325_10_gram3 : Tree 12 := .split 0 0x0 10 11 (73411554828950) box30325_10_gram4 box30325_10_gram5
private theorem box30325_10_gram3_checked : box30325_10_gram3.checkToFrom row30325Orientation.signs (fun _ => false) box30325_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box30325_10_gram3_run box30325_10_gram3_left_eq box30325_10_gram3_right_eq box30325_10_gram4_checked box30325_10_gram5_checked

def box30325_10_gram1 : Tree 12 := .split 1 0xa1b5 6 10 (-107135452543290) box30325_10_gram2 box30325_10_gram3
private theorem box30325_10_gram1_checked : box30325_10_gram1.checkToFrom row30325Orientation.signs (fun _ => false) box30325_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box30325_10_gram1_run box30325_10_gram1_left_eq box30325_10_gram1_right_eq box30325_10_gram2_checked box30325_10_gram3_checked

private def box30325_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_10_gram0_right.bind (run row30325Orientation.signs 2 0xa6b9b3a7))).map Grid.toRows)
private def box30325_10_gram14_run0 : Option (Grid 12) := box30325_10_gram14_run0Rows.map Grid.ofRows
private theorem box30325_10_gram14_run0_eq : (box30325_10_gram0_right.bind (run row30325Orientation.signs 2 0xa6b9b3a7)) = box30325_10_gram14_run0 := by decide +kernel

private theorem box30325_10_gram14_run : box30325_10_gram0_right.bind (run row30325Orientation.signs 2 0xa6b9b3a7) = box30325_10_gram14_run0 :=
  box30325_10_gram14_run0_eq

private def box30325_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_10_gram14_run0 0 0 6 10 (-77117521004556) false).map Grid.toRows)
private def box30325_10_gram14_left : Option (Grid 12) := box30325_10_gram14_leftRows.map Grid.ofRows
private theorem box30325_10_gram14_left_eq : splitChild? row30325Orientation.signs box30325_10_gram14_run0 0 0 6 10 (-77117521004556) false = box30325_10_gram14_left := by decide +kernel

private def box30325_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_10_gram14_run0 0 0 6 10 (-77117521004556) true).map Grid.toRows)
private def box30325_10_gram14_right : Option (Grid 12) := box30325_10_gram14_rightRows.map Grid.ofRows
private theorem box30325_10_gram14_right_eq : splitChild? row30325Orientation.signs box30325_10_gram14_run0 0 0 6 10 (-77117521004556) true = box30325_10_gram14_right := by decide +kernel

private def box30325_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_10_gram14_left.bind (run row30325Orientation.signs 32 0x91a6a196a1769176a6936193716397a293a2a3923192936193203120321071b931b921b961a9a3b793a692a6a2b572b571a5718397a287a293a2ba6290b1b39190513120321075ba31b921b9a3b792a69376a2b597a2b092ba62b062506281526032b39190513120321031b992a69376a2b572b5a1b597a2ba6250626152312075ba21b975a692a6a2b572b565b26582a8b682b675a6b2a672a6ba86a862))).map Grid.toRows)
private def box30325_10_gram15_run0 : Option (Grid 12) := box30325_10_gram15_run0Rows.map Grid.ofRows
private theorem box30325_10_gram15_run0_eq : (box30325_10_gram14_left.bind (run row30325Orientation.signs 32 0x91a6a196a1769176a6936193716397a293a2a3923192936193203120321071b931b921b961a9a3b793a692a6a2b572b571a5718397a287a293a2ba6290b1b39190513120321075ba31b921b9a3b792a69376a2b597a2b092ba62b062506281526032b39190513120321031b992a69376a2b572b5a1b597a2ba6250626152312075ba21b975a692a6a2b572b565b26582a8b682b675a6b2a672a6ba86a862)) = box30325_10_gram15_run0 := by decide +kernel

private def box30325_10_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_10_gram15_run0.bind (run row30325Orientation.signs 32 0x91a6a196a1769176a6936193716397a293a2a3923192936193203120321071b931b921b961a9a3b793a692a6a2b572b571a5718397a287a293a2ba6290b1b39190513120321075ba31b921b9a3b792a69376a2b597a2b092ba62b0625062))).map Grid.toRows)
private def box30325_10_gram15_run32 : Option (Grid 12) := box30325_10_gram15_run32Rows.map Grid.ofRows
private theorem box30325_10_gram15_run32_eq : (box30325_10_gram15_run0.bind (run row30325Orientation.signs 32 0x91a6a196a1769176a6936193716397a293a2a3923192936193203120321071b931b921b961a9a3b793a692a6a2b572b571a5718397a287a293a2ba6290b1b39190513120321075ba31b921b9a3b792a69376a2b597a2b092ba62b0625062)) = box30325_10_gram15_run32 := by decide +kernel

private def box30325_10_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_10_gram15_run32.bind (run row30325Orientation.signs 15 0x91a6a196a1769176a6936193716397a293a2a39231929361932031203210))).map Grid.toRows)
private def box30325_10_gram15_run64 : Option (Grid 12) := box30325_10_gram15_run64Rows.map Grid.ofRows
private theorem box30325_10_gram15_run64_eq : (box30325_10_gram15_run32.bind (run row30325Orientation.signs 15 0x91a6a196a1769176a6936193716397a293a2a39231929361932031203210)) = box30325_10_gram15_run64 := by decide +kernel

private theorem box30325_10_gram15_run : box30325_10_gram14_left.bind (run row30325Orientation.signs 79 0x91a6a196a1769176a6936193716397a293a2a3923192936193203120321071b931b921b961a9a3b793a692a6a2b572b571a5718397a287a293a2ba6290b1b39190513120321075ba31b921b9a3b792a69376a2b597a2b092ba62b062506281526032b39190513120321031b992a69376a2b572b5a1b597a2ba6250626152312075ba21b975a692a6a2b572b565b26582a8b682b675a6b2a672a6ba86a862) = box30325_10_gram15_run64 :=
  run_from_eq row30325Orientation.signs 32 47 0x91a6a196a1769176a6936193716397a293a2a3923192936193203120321071b931b921b961a9a3b793a692a6a2b572b571a5718397a287a293a2ba6290b1b39190513120321075ba31b921b9a3b792a69376a2b597a2b092ba62b062506281526032b39190513120321031b992a69376a2b572b5a1b597a2ba6250626152312075ba21b975a692a6a2b572b565b26582a8b682b675a6b2a672a6ba86a862 box30325_10_gram15_run0_eq (run_from_eq row30325Orientation.signs 32 15 0x91a6a196a1769176a6936193716397a293a2a3923192936193203120321071b931b921b961a9a3b793a692a6a2b572b571a5718397a287a293a2ba6290b1b39190513120321075ba31b921b9a3b792a69376a2b597a2b092ba62b0625062 box30325_10_gram15_run32_eq (box30325_10_gram15_run64_eq))

def box30325_10_gram15 : Tree 12 := .close 79 0x91a6a196a1769176a6936193716397a293a2a3923192936193203120321071b931b921b961a9a3b793a692a6a2b572b571a5718397a287a293a2ba6290b1b39190513120321075ba31b921b9a3b792a69376a2b597a2b092ba62b062506281526032b39190513120321031b992a69376a2b572b5a1b597a2ba6250626152312075ba21b975a692a6a2b572b565b26582a8b682b675a6b2a672a6ba86a862
private theorem box30325_10_gram15_checked : box30325_10_gram15.checkToFrom row30325Orientation.signs (fun _ => false) box30325_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box30325_10_gram15_run (by decide +kernel)

private theorem box30325_10_gram16_run : box30325_10_gram14_right.bind (run row30325Orientation.signs 0 0x0) = box30325_10_gram14_right :=
  run_from_zero row30325Orientation.signs 0 box30325_10_gram14_right

private def box30325_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_10_gram14_right 0 0 10 11 (163038303686166) false).map Grid.toRows)
private def box30325_10_gram16_left : Option (Grid 12) := box30325_10_gram16_leftRows.map Grid.ofRows
private theorem box30325_10_gram16_left_eq : splitChild? row30325Orientation.signs box30325_10_gram14_right 0 0 10 11 (163038303686166) false = box30325_10_gram16_left := by decide +kernel

private def box30325_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_10_gram14_right 0 0 10 11 (163038303686166) true).map Grid.toRows)
private def box30325_10_gram16_right : Option (Grid 12) := box30325_10_gram16_rightRows.map Grid.ofRows
private theorem box30325_10_gram16_right_eq : splitChild? row30325Orientation.signs box30325_10_gram14_right 0 0 10 11 (163038303686166) true = box30325_10_gram16_right := by decide +kernel

private def box30325_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_10_gram16_left.bind (run row30325Orientation.signs 2 0x75baa1b5))).map Grid.toRows)
private def box30325_10_gram17_run0 : Option (Grid 12) := box30325_10_gram17_run0Rows.map Grid.ofRows
private theorem box30325_10_gram17_run0_eq : (box30325_10_gram16_left.bind (run row30325Orientation.signs 2 0x75baa1b5)) = box30325_10_gram17_run0 := by decide +kernel

private theorem box30325_10_gram17_run : box30325_10_gram16_left.bind (run row30325Orientation.signs 2 0x75baa1b5) = box30325_10_gram17_run0 :=
  box30325_10_gram17_run0_eq

private def box30325_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_10_gram17_run0 0 0 6 10 (-50761619934403) false).map Grid.toRows)
private def box30325_10_gram17_left : Option (Grid 12) := box30325_10_gram17_leftRows.map Grid.ofRows
private theorem box30325_10_gram17_left_eq : splitChild? row30325Orientation.signs box30325_10_gram17_run0 0 0 6 10 (-50761619934403) false = box30325_10_gram17_left := by decide +kernel

private def box30325_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_10_gram17_run0 0 0 6 10 (-50761619934403) true).map Grid.toRows)
private def box30325_10_gram17_right : Option (Grid 12) := box30325_10_gram17_rightRows.map Grid.ofRows
private theorem box30325_10_gram17_right_eq : splitChild? row30325Orientation.signs box30325_10_gram17_run0 0 0 6 10 (-50761619934403) true = box30325_10_gram17_right := by decide +kernel

private def box30325_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_10_gram17_left.bind (run row30325Orientation.signs 32 0x632121303120321031b921b961a963b832a8a3b7a1b791b7b19793a6a89671a5a163716398a293a26152a832b39171303120321031b921b992a632a6a8969376a2b59862312021b961a965a797a693a6b2a692a6a376a862))).map Grid.toRows)
private def box30325_10_gram18_run0 : Option (Grid 12) := box30325_10_gram18_run0Rows.map Grid.ofRows
private theorem box30325_10_gram18_run0_eq : (box30325_10_gram17_left.bind (run row30325Orientation.signs 32 0x632121303120321031b921b961a963b832a8a3b7a1b791b7b19793a6a89671a5a163716398a293a26152a832b39171303120321031b921b992a632a6a8969376a2b59862312021b961a965a797a693a6b2a692a6a376a862)) = box30325_10_gram18_run0 := by decide +kernel

private def box30325_10_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_10_gram18_run0.bind (run row30325Orientation.signs 12 0x632121303120321031b921b961a963b832a8a3b7a1b791b7))).map Grid.toRows)
private def box30325_10_gram18_run32 : Option (Grid 12) := box30325_10_gram18_run32Rows.map Grid.ofRows
private theorem box30325_10_gram18_run32_eq : (box30325_10_gram18_run0.bind (run row30325Orientation.signs 12 0x632121303120321031b921b961a963b832a8a3b7a1b791b7)) = box30325_10_gram18_run32 := by decide +kernel

private theorem box30325_10_gram18_run : box30325_10_gram17_left.bind (run row30325Orientation.signs 44 0x632121303120321031b921b961a963b832a8a3b7a1b791b7b19793a6a89671a5a163716398a293a26152a832b39171303120321031b921b992a632a6a8969376a2b59862312021b961a965a797a693a6b2a692a6a376a862) = box30325_10_gram18_run32 :=
  run_from_eq row30325Orientation.signs 32 12 0x632121303120321031b921b961a963b832a8a3b7a1b791b7b19793a6a89671a5a163716398a293a26152a832b39171303120321031b921b992a632a6a8969376a2b59862312021b961a965a797a693a6b2a692a6a376a862 box30325_10_gram18_run0_eq (box30325_10_gram18_run32_eq)

def box30325_10_gram18 : Tree 12 := .close 44 0x632121303120321031b921b961a963b832a8a3b7a1b791b7b19793a6a89671a5a163716398a293a26152a832b39171303120321031b921b992a632a6a8969376a2b59862312021b961a965a797a693a6b2a692a6a376a862
private theorem box30325_10_gram18_checked : box30325_10_gram18.checkToFrom row30325Orientation.signs (fun _ => false) box30325_10_gram17_left = true :=
  Tree.checkToFrom_close_eq box30325_10_gram18_run (by decide +kernel)

private def box30325_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_10_gram17_right.bind (run row30325Orientation.signs 20 0x61a971a5a163706361526032b3913260312032a6a2b565a321b953a797a693a6b2a692a672a6a376))).map Grid.toRows)
private def box30325_10_gram19_run0 : Option (Grid 12) := box30325_10_gram19_run0Rows.map Grid.ofRows
private theorem box30325_10_gram19_run0_eq : (box30325_10_gram17_right.bind (run row30325Orientation.signs 20 0x61a971a5a163706361526032b3913260312032a6a2b565a321b953a797a693a6b2a692a672a6a376)) = box30325_10_gram19_run0 := by decide +kernel

private theorem box30325_10_gram19_run : box30325_10_gram17_right.bind (run row30325Orientation.signs 20 0x61a971a5a163706361526032b3913260312032a6a2b565a321b953a797a693a6b2a692a672a6a376) = box30325_10_gram19_run0 :=
  box30325_10_gram19_run0_eq

private def box30325_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_10_gram19_run0 0 0 10 11 (140631616471862) false).map Grid.toRows)
private def box30325_10_gram19_left : Option (Grid 12) := box30325_10_gram19_leftRows.map Grid.ofRows
private theorem box30325_10_gram19_left_eq : splitChild? row30325Orientation.signs box30325_10_gram19_run0 0 0 10 11 (140631616471862) false = box30325_10_gram19_left := by decide +kernel

private def box30325_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_10_gram19_run0 0 0 10 11 (140631616471862) true).map Grid.toRows)
private def box30325_10_gram19_right : Option (Grid 12) := box30325_10_gram19_rightRows.map Grid.ofRows
private theorem box30325_10_gram19_right_eq : splitChild? row30325Orientation.signs box30325_10_gram19_run0 0 0 10 11 (140631616471862) true = box30325_10_gram19_right := by decide +kernel

private def box30325_10_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_10_gram19_left.bind (run row30325Orientation.signs 21 0x72917261213061a9a1b731b7716361527130312021b9b1a571a565a3a163615253b765a375ba53bab3a6))).map Grid.toRows)
private def box30325_10_gram20_run0 : Option (Grid 12) := box30325_10_gram20_run0Rows.map Grid.ofRows
private theorem box30325_10_gram20_run0_eq : (box30325_10_gram19_left.bind (run row30325Orientation.signs 21 0x72917261213061a9a1b731b7716361527130312021b9b1a571a565a3a163615253b765a375ba53bab3a6)) = box30325_10_gram20_run0 := by decide +kernel

private theorem box30325_10_gram20_run : box30325_10_gram19_left.bind (run row30325Orientation.signs 21 0x72917261213061a9a1b731b7716361527130312021b9b1a571a565a3a163615253b765a375ba53bab3a6) = box30325_10_gram20_run0 :=
  box30325_10_gram20_run0_eq

def box30325_10_gram20 : Tree 12 := .close 21 0x72917261213061a9a1b731b7716361527130312021b9b1a571a565a3a163615253b765a375ba53bab3a6
private theorem box30325_10_gram20_checked : box30325_10_gram20.checkToFrom row30325Orientation.signs (fun _ => false) box30325_10_gram19_left = true :=
  Tree.checkToFrom_close_eq box30325_10_gram20_run (by decide +kernel)

private def box30325_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_10_gram19_right.bind (run row30325Orientation.signs 20 0x71a5a195917591b497a3a1637163615295b193b171302130312075ba65ba31b9b3a732a6a2b5b1a5))).map Grid.toRows)
private def box30325_10_gram21_run0 : Option (Grid 12) := box30325_10_gram21_run0Rows.map Grid.ofRows
private theorem box30325_10_gram21_run0_eq : (box30325_10_gram19_right.bind (run row30325Orientation.signs 20 0x71a5a195917591b497a3a1637163615295b193b171302130312075ba65ba31b9b3a732a6a2b5b1a5)) = box30325_10_gram21_run0 := by decide +kernel

private theorem box30325_10_gram21_run : box30325_10_gram19_right.bind (run row30325Orientation.signs 20 0x71a5a195917591b497a3a1637163615295b193b171302130312075ba65ba31b9b3a732a6a2b5b1a5) = box30325_10_gram21_run0 :=
  box30325_10_gram21_run0_eq

def box30325_10_gram21 : Tree 12 := .close 20 0x71a5a195917591b497a3a1637163615295b193b171302130312075ba65ba31b9b3a732a6a2b5b1a5
private theorem box30325_10_gram21_checked : box30325_10_gram21.checkToFrom row30325Orientation.signs (fun _ => false) box30325_10_gram19_right = true :=
  Tree.checkToFrom_close_eq box30325_10_gram21_run (by decide +kernel)

def box30325_10_gram19 : Tree 12 := .split 20 0x61a971a5a163706361526032b3913260312032a6a2b565a321b953a797a693a6b2a692a672a6a376 10 11 (140631616471862) box30325_10_gram20 box30325_10_gram21
private theorem box30325_10_gram19_checked : box30325_10_gram19.checkToFrom row30325Orientation.signs (fun _ => false) box30325_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box30325_10_gram19_run box30325_10_gram19_left_eq box30325_10_gram19_right_eq box30325_10_gram20_checked box30325_10_gram21_checked

def box30325_10_gram17 : Tree 12 := .split 2 0x75baa1b5 6 10 (-50761619934403) box30325_10_gram18 box30325_10_gram19
private theorem box30325_10_gram17_checked : box30325_10_gram17.checkToFrom row30325Orientation.signs (fun _ => false) box30325_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box30325_10_gram17_run box30325_10_gram17_left_eq box30325_10_gram17_right_eq box30325_10_gram18_checked box30325_10_gram19_checked

private def box30325_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_10_gram16_right.bind (run row30325Orientation.signs 10 0x6152312021b932a8a8b692a6a37665b2a6b7b2a6))).map Grid.toRows)
private def box30325_10_gram22_run0 : Option (Grid 12) := box30325_10_gram22_run0Rows.map Grid.ofRows
private theorem box30325_10_gram22_run0_eq : (box30325_10_gram16_right.bind (run row30325Orientation.signs 10 0x6152312021b932a8a8b692a6a37665b2a6b7b2a6)) = box30325_10_gram22_run0 := by decide +kernel

private theorem box30325_10_gram22_run : box30325_10_gram16_right.bind (run row30325Orientation.signs 10 0x6152312021b932a8a8b692a6a37665b2a6b7b2a6) = box30325_10_gram22_run0 :=
  box30325_10_gram22_run0_eq

private def box30325_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_10_gram22_run0 0 0 6 10 (-47309305787937) false).map Grid.toRows)
private def box30325_10_gram22_left : Option (Grid 12) := box30325_10_gram22_leftRows.map Grid.ofRows
private theorem box30325_10_gram22_left_eq : splitChild? row30325Orientation.signs box30325_10_gram22_run0 0 0 6 10 (-47309305787937) false = box30325_10_gram22_left := by decide +kernel

private def box30325_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_10_gram22_run0 0 0 6 10 (-47309305787937) true).map Grid.toRows)
private def box30325_10_gram22_right : Option (Grid 12) := box30325_10_gram22_rightRows.map Grid.ofRows
private theorem box30325_10_gram22_right_eq : splitChild? row30325Orientation.signs box30325_10_gram22_run0 0 0 6 10 (-47309305787937) true = box30325_10_gram22_right := by decide +kernel

private def box30325_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_10_gram22_left.bind (run row30325Orientation.signs 1 0xb0a6))).map Grid.toRows)
private def box30325_10_gram23_run0 : Option (Grid 12) := box30325_10_gram23_run0Rows.map Grid.ofRows
private theorem box30325_10_gram23_run0_eq : (box30325_10_gram22_left.bind (run row30325Orientation.signs 1 0xb0a6)) = box30325_10_gram23_run0 := by decide +kernel

private theorem box30325_10_gram23_run : box30325_10_gram22_left.bind (run row30325Orientation.signs 1 0xb0a6) = box30325_10_gram23_run0 :=
  box30325_10_gram23_run0_eq

def box30325_10_gram23 : Tree 12 := .close 1 0xb0a6
private theorem box30325_10_gram23_checked : box30325_10_gram23.checkToFrom row30325Orientation.signs (fun _ => false) box30325_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box30325_10_gram23_run (by decide +kernel)

private def box30325_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_10_gram22_right.bind (run row30325Orientation.signs 15 0xa231213031203210a1b931b921b932a8b3a7a8b6b9a693a692a6a376a163))).map Grid.toRows)
private def box30325_10_gram24_run0 : Option (Grid 12) := box30325_10_gram24_run0Rows.map Grid.ofRows
private theorem box30325_10_gram24_run0_eq : (box30325_10_gram22_right.bind (run row30325Orientation.signs 15 0xa231213031203210a1b931b921b932a8b3a7a8b6b9a693a692a6a376a163)) = box30325_10_gram24_run0 := by decide +kernel

private theorem box30325_10_gram24_run : box30325_10_gram22_right.bind (run row30325Orientation.signs 15 0xa231213031203210a1b931b921b932a8b3a7a8b6b9a693a692a6a376a163) = box30325_10_gram24_run0 :=
  box30325_10_gram24_run0_eq

def box30325_10_gram24 : Tree 12 := .close 15 0xa231213031203210a1b931b921b932a8b3a7a8b6b9a693a692a6a376a163
private theorem box30325_10_gram24_checked : box30325_10_gram24.checkToFrom row30325Orientation.signs (fun _ => false) box30325_10_gram22_right = true :=
  Tree.checkToFrom_close_eq box30325_10_gram24_run (by decide +kernel)

def box30325_10_gram22 : Tree 12 := .split 10 0x6152312021b932a8a8b692a6a37665b2a6b7b2a6 6 10 (-47309305787937) box30325_10_gram23 box30325_10_gram24
private theorem box30325_10_gram22_checked : box30325_10_gram22.checkToFrom row30325Orientation.signs (fun _ => false) box30325_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box30325_10_gram22_run box30325_10_gram22_left_eq box30325_10_gram22_right_eq box30325_10_gram23_checked box30325_10_gram24_checked

def box30325_10_gram16 : Tree 12 := .split 0 0x0 10 11 (163038303686166) box30325_10_gram17 box30325_10_gram22
private theorem box30325_10_gram16_checked : box30325_10_gram16.checkToFrom row30325Orientation.signs (fun _ => false) box30325_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box30325_10_gram16_run box30325_10_gram16_left_eq box30325_10_gram16_right_eq box30325_10_gram17_checked box30325_10_gram22_checked

def box30325_10_gram14 : Tree 12 := .split 2 0xa6b9b3a7 6 10 (-77117521004556) box30325_10_gram15 box30325_10_gram16
private theorem box30325_10_gram14_checked : box30325_10_gram14.checkToFrom row30325Orientation.signs (fun _ => false) box30325_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box30325_10_gram14_run box30325_10_gram14_left_eq box30325_10_gram14_right_eq box30325_10_gram15_checked box30325_10_gram16_checked

def box30325_10_gram0 : Tree 12 := .split 7 0x7063603295b1b37691b46582a862 10 11 (118224929257558) box30325_10_gram1 box30325_10_gram14
private theorem box30325_10_gram0_checked : box30325_10_gram0.checkToFrom row30325Orientation.signs (fun _ => false) box30325_10_start = true :=
  Tree.checkToFrom_split_eq box30325_10_gram0_run box30325_10_gram0_left_eq box30325_10_gram0_right_eq box30325_10_gram1_checked box30325_10_gram14_checked

def box30325_10 : CoherenceTree 12 := .box box30325_10_gram0

theorem box30325_10_checked : box30325_10.withAngles row30325Pattern row30325Orientation.signs row30325Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30325Pattern) (s := row30325Orientation.signs) (cuts := row30325Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box30325_10_gram0)
    box30325_10_start_eq box30325_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
