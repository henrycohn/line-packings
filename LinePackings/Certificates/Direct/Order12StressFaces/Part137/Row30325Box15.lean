module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30325 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30325_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30325Pattern row30325Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box30325_15_start : Option (Grid 12) := box30325_15_startRows.map Grid.ofRows
private theorem box30325_15_start_eq : (some (angleStart row30325Pattern row30325Cuts (209329421742506, 209698857649439))) = box30325_15_start := by decide +kernel

private def box30325_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_start.bind (run row30325Orientation.signs 2 0x64b98763))).map Grid.toRows)
private def box30325_15_gram0_run0 : Option (Grid 12) := box30325_15_gram0_run0Rows.map Grid.ofRows
private theorem box30325_15_gram0_run0_eq : (box30325_15_start.bind (run row30325Orientation.signs 2 0x64b98763)) = box30325_15_gram0_run0 := by decide +kernel

private theorem box30325_15_gram0_run : box30325_15_start.bind (run row30325Orientation.signs 2 0x64b98763) = box30325_15_gram0_run0 :=
  box30325_15_gram0_run0_eq

private def box30325_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram0_run0 0 0 10 11 (121726370613165) false).map Grid.toRows)
private def box30325_15_gram0_left : Option (Grid 12) := box30325_15_gram0_leftRows.map Grid.ofRows
private theorem box30325_15_gram0_left_eq : splitChild? row30325Orientation.signs box30325_15_gram0_run0 0 0 10 11 (121726370613165) false = box30325_15_gram0_left := by decide +kernel

private def box30325_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram0_run0 0 0 10 11 (121726370613165) true).map Grid.toRows)
private def box30325_15_gram0_right : Option (Grid 12) := box30325_15_gram0_rightRows.map Grid.ofRows
private theorem box30325_15_gram0_right_eq : splitChild? row30325Orientation.signs box30325_15_gram0_run0 0 0 10 11 (121726370613165) true = box30325_15_gram0_right := by decide +kernel

private def box30325_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram0_left.bind (run row30325Orientation.signs 1 0xa1b5))).map Grid.toRows)
private def box30325_15_gram1_run0 : Option (Grid 12) := box30325_15_gram1_run0Rows.map Grid.ofRows
private theorem box30325_15_gram1_run0_eq : (box30325_15_gram0_left.bind (run row30325Orientation.signs 1 0xa1b5)) = box30325_15_gram1_run0 := by decide +kernel

private theorem box30325_15_gram1_run : box30325_15_gram0_left.bind (run row30325Orientation.signs 1 0xa1b5) = box30325_15_gram1_run0 :=
  box30325_15_gram1_run0_eq

private def box30325_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram1_run0 0 0 6 10 (-107590306199072) false).map Grid.toRows)
private def box30325_15_gram1_left : Option (Grid 12) := box30325_15_gram1_leftRows.map Grid.ofRows
private theorem box30325_15_gram1_left_eq : splitChild? row30325Orientation.signs box30325_15_gram1_run0 0 0 6 10 (-107590306199072) false = box30325_15_gram1_left := by decide +kernel

private def box30325_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram1_run0 0 0 6 10 (-107590306199072) true).map Grid.toRows)
private def box30325_15_gram1_right : Option (Grid 12) := box30325_15_gram1_rightRows.map Grid.ofRows
private theorem box30325_15_gram1_right_eq : splitChild? row30325Orientation.signs box30325_15_gram1_run0 0 0 6 10 (-107590306199072) true = box30325_15_gram1_right := by decide +kernel

private def box30325_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram1_left.bind (run row30325Orientation.signs 1 0xa296))).map Grid.toRows)
private def box30325_15_gram2_run0 : Option (Grid 12) := box30325_15_gram2_run0Rows.map Grid.ofRows
private theorem box30325_15_gram2_run0_eq : (box30325_15_gram1_left.bind (run row30325Orientation.signs 1 0xa296)) = box30325_15_gram2_run0 := by decide +kernel

private theorem box30325_15_gram2_run : box30325_15_gram1_left.bind (run row30325Orientation.signs 1 0xa296) = box30325_15_gram2_run0 :=
  box30325_15_gram2_run0_eq

def box30325_15_gram2 : Tree 12 := .close 1 0xa296
private theorem box30325_15_gram2_checked : box30325_15_gram2.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box30325_15_gram2_run (by decide +kernel)

private theorem box30325_15_gram3_run : box30325_15_gram1_right.bind (run row30325Orientation.signs 0 0x0) = box30325_15_gram1_right :=
  run_from_zero row30325Orientation.signs 0 box30325_15_gram1_right

private def box30325_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram1_right 0 0 10 11 (77740127095028) false).map Grid.toRows)
private def box30325_15_gram3_left : Option (Grid 12) := box30325_15_gram3_leftRows.map Grid.ofRows
private theorem box30325_15_gram3_left_eq : splitChild? row30325Orientation.signs box30325_15_gram1_right 0 0 10 11 (77740127095028) false = box30325_15_gram3_left := by decide +kernel

private def box30325_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram1_right 0 0 10 11 (77740127095028) true).map Grid.toRows)
private def box30325_15_gram3_right : Option (Grid 12) := box30325_15_gram3_rightRows.map Grid.ofRows
private theorem box30325_15_gram3_right_eq : splitChild? row30325Orientation.signs box30325_15_gram1_right 0 0 10 11 (77740127095028) true = box30325_15_gram3_right := by decide +kernel

private def box30325_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram3_left.bind (run row30325Orientation.signs 8 0x92baba7575baba7575baba7575bab2a5))).map Grid.toRows)
private def box30325_15_gram4_run0 : Option (Grid 12) := box30325_15_gram4_run0Rows.map Grid.ofRows
private theorem box30325_15_gram4_run0_eq : (box30325_15_gram3_left.bind (run row30325Orientation.signs 8 0x92baba7575baba7575baba7575bab2a5)) = box30325_15_gram4_run0 := by decide +kernel

private theorem box30325_15_gram4_run : box30325_15_gram3_left.bind (run row30325Orientation.signs 8 0x92baba7575baba7575baba7575bab2a5) = box30325_15_gram4_run0 :=
  box30325_15_gram4_run0_eq

private def box30325_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram4_run0 0 0 6 10 (-68733339076337) false).map Grid.toRows)
private def box30325_15_gram4_left : Option (Grid 12) := box30325_15_gram4_leftRows.map Grid.ofRows
private theorem box30325_15_gram4_left_eq : splitChild? row30325Orientation.signs box30325_15_gram4_run0 0 0 6 10 (-68733339076337) false = box30325_15_gram4_left := by decide +kernel

private def box30325_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram4_run0 0 0 6 10 (-68733339076337) true).map Grid.toRows)
private def box30325_15_gram4_right : Option (Grid 12) := box30325_15_gram4_rightRows.map Grid.ofRows
private theorem box30325_15_gram4_right_eq : splitChild? row30325Orientation.signs box30325_15_gram4_run0 0 0 6 10 (-68733339076337) true = box30325_15_gram4_right := by decide +kernel

private def box30325_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram4_left.bind (run row30325Orientation.signs 4 0xb2a9b2a692a6a296))).map Grid.toRows)
private def box30325_15_gram5_run0 : Option (Grid 12) := box30325_15_gram5_run0Rows.map Grid.ofRows
private theorem box30325_15_gram5_run0_eq : (box30325_15_gram4_left.bind (run row30325Orientation.signs 4 0xb2a9b2a692a6a296)) = box30325_15_gram5_run0 := by decide +kernel

private theorem box30325_15_gram5_run : box30325_15_gram4_left.bind (run row30325Orientation.signs 4 0xb2a9b2a692a6a296) = box30325_15_gram5_run0 :=
  box30325_15_gram5_run0_eq

def box30325_15_gram5 : Tree 12 := .close 4 0xb2a9b2a692a6a296
private theorem box30325_15_gram5_checked : box30325_15_gram5.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram4_left = true :=
  Tree.checkToFrom_close_eq box30325_15_gram5_run (by decide +kernel)

private def box30325_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram4_right.bind (run row30325Orientation.signs 11 0x94baa4b9b4a9a49292ba42ba42b942b8a2b6b2a692a6))).map Grid.toRows)
private def box30325_15_gram6_run0 : Option (Grid 12) := box30325_15_gram6_run0Rows.map Grid.ofRows
private theorem box30325_15_gram6_run0_eq : (box30325_15_gram4_right.bind (run row30325Orientation.signs 11 0x94baa4b9b4a9a49292ba42ba42b942b8a2b6b2a692a6)) = box30325_15_gram6_run0 := by decide +kernel

private theorem box30325_15_gram6_run : box30325_15_gram4_right.bind (run row30325Orientation.signs 11 0x94baa4b9b4a9a49292ba42ba42b942b8a2b6b2a692a6) = box30325_15_gram6_run0 :=
  box30325_15_gram6_run0_eq

def box30325_15_gram6 : Tree 12 := .close 11 0x94baa4b9b4a9a49292ba42ba42b942b8a2b6b2a692a6
private theorem box30325_15_gram6_checked : box30325_15_gram6.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box30325_15_gram6_run (by decide +kernel)

def box30325_15_gram4 : Tree 12 := .split 8 0x92baba7575baba7575baba7575bab2a5 6 10 (-68733339076337) box30325_15_gram5 box30325_15_gram6
private theorem box30325_15_gram4_checked : box30325_15_gram4.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box30325_15_gram4_run box30325_15_gram4_left_eq box30325_15_gram4_right_eq box30325_15_gram5_checked box30325_15_gram6_checked

private theorem box30325_15_gram7_run : box30325_15_gram3_right.bind (run row30325Orientation.signs 0 0x0) = box30325_15_gram3_right :=
  run_from_zero row30325Orientation.signs 0 box30325_15_gram3_right

private def box30325_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram3_right 0 0 6 10 (-68733339076337) false).map Grid.toRows)
private def box30325_15_gram7_left : Option (Grid 12) := box30325_15_gram7_leftRows.map Grid.ofRows
private theorem box30325_15_gram7_left_eq : splitChild? row30325Orientation.signs box30325_15_gram3_right 0 0 6 10 (-68733339076337) false = box30325_15_gram7_left := by decide +kernel

private def box30325_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram3_right 0 0 6 10 (-68733339076337) true).map Grid.toRows)
private def box30325_15_gram7_right : Option (Grid 12) := box30325_15_gram7_rightRows.map Grid.ofRows
private theorem box30325_15_gram7_right_eq : splitChild? row30325Orientation.signs box30325_15_gram3_right 0 0 6 10 (-68733339076337) true = box30325_15_gram7_right := by decide +kernel

private def box30325_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram7_left.bind (run row30325Orientation.signs 2 0xb2a6a862))).map Grid.toRows)
private def box30325_15_gram8_run0 : Option (Grid 12) := box30325_15_gram8_run0Rows.map Grid.ofRows
private theorem box30325_15_gram8_run0_eq : (box30325_15_gram7_left.bind (run row30325Orientation.signs 2 0xb2a6a862)) = box30325_15_gram8_run0 := by decide +kernel

private theorem box30325_15_gram8_run : box30325_15_gram7_left.bind (run row30325Orientation.signs 2 0xb2a6a862) = box30325_15_gram8_run0 :=
  box30325_15_gram8_run0_eq

private def box30325_15_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram8_run0 0 0 10 11 (99733248854096) false).map Grid.toRows)
private def box30325_15_gram8_left : Option (Grid 12) := box30325_15_gram8_leftRows.map Grid.ofRows
private theorem box30325_15_gram8_left_eq : splitChild? row30325Orientation.signs box30325_15_gram8_run0 0 0 10 11 (99733248854096) false = box30325_15_gram8_left := by decide +kernel

private def box30325_15_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram8_run0 0 0 10 11 (99733248854096) true).map Grid.toRows)
private def box30325_15_gram8_right : Option (Grid 12) := box30325_15_gram8_rightRows.map Grid.ofRows
private theorem box30325_15_gram8_right_eq : splitChild? row30325Orientation.signs box30325_15_gram8_run0 0 0 10 11 (99733248854096) true = box30325_15_gram8_right := by decide +kernel

private def box30325_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram8_left.bind (run row30325Orientation.signs 4 0x72b571a575baa1b5))).map Grid.toRows)
private def box30325_15_gram9_run0 : Option (Grid 12) := box30325_15_gram9_run0Rows.map Grid.ofRows
private theorem box30325_15_gram9_run0_eq : (box30325_15_gram8_left.bind (run row30325Orientation.signs 4 0x72b571a575baa1b5)) = box30325_15_gram9_run0 := by decide +kernel

private theorem box30325_15_gram9_run : box30325_15_gram8_left.bind (run row30325Orientation.signs 4 0x72b571a575baa1b5) = box30325_15_gram9_run0 :=
  box30325_15_gram9_run0_eq

private def box30325_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram9_run0 0 0 6 10 (-88161822637705) false).map Grid.toRows)
private def box30325_15_gram9_left : Option (Grid 12) := box30325_15_gram9_leftRows.map Grid.ofRows
private theorem box30325_15_gram9_left_eq : splitChild? row30325Orientation.signs box30325_15_gram9_run0 0 0 6 10 (-88161822637705) false = box30325_15_gram9_left := by decide +kernel

private def box30325_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram9_run0 0 0 6 10 (-88161822637705) true).map Grid.toRows)
private def box30325_15_gram9_right : Option (Grid 12) := box30325_15_gram9_rightRows.map Grid.ofRows
private theorem box30325_15_gram9_right_eq : splitChild? row30325Orientation.signs box30325_15_gram9_run0 0 0 6 10 (-88161822637705) true = box30325_15_gram9_right := by decide +kernel

private def box30325_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram9_left.bind (run row30325Orientation.signs 17 0x219771b591b4b1949184b9a297a29172986297ba92baa2b9b2a997a692a672a6a296))).map Grid.toRows)
private def box30325_15_gram10_run0 : Option (Grid 12) := box30325_15_gram10_run0Rows.map Grid.ofRows
private theorem box30325_15_gram10_run0_eq : (box30325_15_gram9_left.bind (run row30325Orientation.signs 17 0x219771b591b4b1949184b9a297a29172986297ba92baa2b9b2a997a692a672a6a296)) = box30325_15_gram10_run0 := by decide +kernel

private theorem box30325_15_gram10_run : box30325_15_gram9_left.bind (run row30325Orientation.signs 17 0x219771b591b4b1949184b9a297a29172986297ba92baa2b9b2a997a692a672a6a296) = box30325_15_gram10_run0 :=
  box30325_15_gram10_run0_eq

def box30325_15_gram10 : Tree 12 := .close 17 0x219771b591b4b1949184b9a297a29172986297ba92baa2b9b2a997a692a672a6a296
private theorem box30325_15_gram10_checked : box30325_15_gram10.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box30325_15_gram10_run (by decide +kernel)

private def box30325_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram9_right.bind (run row30325Orientation.signs 6 0x86a998a6a8969862a8b692a6))).map Grid.toRows)
private def box30325_15_gram11_run0 : Option (Grid 12) := box30325_15_gram11_run0Rows.map Grid.ofRows
private theorem box30325_15_gram11_run0_eq : (box30325_15_gram9_right.bind (run row30325Orientation.signs 6 0x86a998a6a8969862a8b692a6)) = box30325_15_gram11_run0 := by decide +kernel

private theorem box30325_15_gram11_run : box30325_15_gram9_right.bind (run row30325Orientation.signs 6 0x86a998a6a8969862a8b692a6) = box30325_15_gram11_run0 :=
  box30325_15_gram11_run0_eq

def box30325_15_gram11 : Tree 12 := .close 6 0x86a998a6a8969862a8b692a6
private theorem box30325_15_gram11_checked : box30325_15_gram11.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram9_right = true :=
  Tree.checkToFrom_close_eq box30325_15_gram11_run (by decide +kernel)

def box30325_15_gram9 : Tree 12 := .split 4 0x72b571a575baa1b5 6 10 (-88161822637705) box30325_15_gram10 box30325_15_gram11
private theorem box30325_15_gram9_checked : box30325_15_gram9.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram8_left = true :=
  Tree.checkToFrom_split_eq box30325_15_gram9_run box30325_15_gram9_left_eq box30325_15_gram9_right_eq box30325_15_gram10_checked box30325_15_gram11_checked

private def box30325_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram8_right.bind (run row30325Orientation.signs 10 0xa89692a6a2b572b571a56582986275bab2a692a6))).map Grid.toRows)
private def box30325_15_gram12_run0 : Option (Grid 12) := box30325_15_gram12_run0Rows.map Grid.ofRows
private theorem box30325_15_gram12_run0_eq : (box30325_15_gram8_right.bind (run row30325Orientation.signs 10 0xa89692a6a2b572b571a56582986275bab2a692a6)) = box30325_15_gram12_run0 := by decide +kernel

private theorem box30325_15_gram12_run : box30325_15_gram8_right.bind (run row30325Orientation.signs 10 0xa89692a6a2b572b571a56582986275bab2a692a6) = box30325_15_gram12_run0 :=
  box30325_15_gram12_run0_eq

private def box30325_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram12_run0 0 0 6 10 (-88161822637705) false).map Grid.toRows)
private def box30325_15_gram12_left : Option (Grid 12) := box30325_15_gram12_leftRows.map Grid.ofRows
private theorem box30325_15_gram12_left_eq : splitChild? row30325Orientation.signs box30325_15_gram12_run0 0 0 6 10 (-88161822637705) false = box30325_15_gram12_left := by decide +kernel

private def box30325_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram12_run0 0 0 6 10 (-88161822637705) true).map Grid.toRows)
private def box30325_15_gram12_right : Option (Grid 12) := box30325_15_gram12_rightRows.map Grid.ofRows
private theorem box30325_15_gram12_right_eq : splitChild? row30325Orientation.signs box30325_15_gram12_run0 0 0 6 10 (-88161822637705) true = box30325_15_gram12_right := by decide +kernel

private def box30325_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram12_left.bind (run row30325Orientation.signs 32 0x632121303120321061a9a1b791b7b197219731769184716397a2719281526152312065ba21b961a982b698a697a6b2a692a672a632a6a29691b4918498a2a862))).map Grid.toRows)
private def box30325_15_gram13_run0 : Option (Grid 12) := box30325_15_gram13_run0Rows.map Grid.ofRows
private theorem box30325_15_gram13_run0_eq : (box30325_15_gram12_left.bind (run row30325Orientation.signs 32 0x632121303120321061a9a1b791b7b197219731769184716397a2719281526152312065ba21b961a982b698a697a6b2a692a672a632a6a29691b4918498a2a862)) = box30325_15_gram13_run0 := by decide +kernel

private theorem box30325_15_gram13_run : box30325_15_gram12_left.bind (run row30325Orientation.signs 32 0x632121303120321061a9a1b791b7b197219731769184716397a2719281526152312065ba21b961a982b698a697a6b2a692a672a632a6a29691b4918498a2a862) = box30325_15_gram13_run0 :=
  box30325_15_gram13_run0_eq

def box30325_15_gram13 : Tree 12 := .close 32 0x632121303120321061a9a1b791b7b197219731769184716397a2719281526152312065ba21b961a982b698a697a6b2a692a672a632a6a29691b4918498a2a862
private theorem box30325_15_gram13_checked : box30325_15_gram13.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box30325_15_gram13_run (by decide +kernel)

private def box30325_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram12_right.bind (run row30325Orientation.signs 28 0x93212130312031b9b3a7219793a6a3829382a37272913210317671636152312071b921b961a998a6a896937691b49184986265ba97a692a6))).map Grid.toRows)
private def box30325_15_gram14_run0 : Option (Grid 12) := box30325_15_gram14_run0Rows.map Grid.ofRows
private theorem box30325_15_gram14_run0_eq : (box30325_15_gram12_right.bind (run row30325Orientation.signs 28 0x93212130312031b9b3a7219793a6a3829382a37272913210317671636152312071b921b961a998a6a896937691b49184986265ba97a692a6)) = box30325_15_gram14_run0 := by decide +kernel

private theorem box30325_15_gram14_run : box30325_15_gram12_right.bind (run row30325Orientation.signs 28 0x93212130312031b9b3a7219793a6a3829382a37272913210317671636152312071b921b961a998a6a896937691b49184986265ba97a692a6) = box30325_15_gram14_run0 :=
  box30325_15_gram14_run0_eq

def box30325_15_gram14 : Tree 12 := .close 28 0x93212130312031b9b3a7219793a6a3829382a37272913210317671636152312071b921b961a998a6a896937691b49184986265ba97a692a6
private theorem box30325_15_gram14_checked : box30325_15_gram14.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box30325_15_gram14_run (by decide +kernel)

def box30325_15_gram12 : Tree 12 := .split 10 0xa89692a6a2b572b571a56582986275bab2a692a6 6 10 (-88161822637705) box30325_15_gram13 box30325_15_gram14
private theorem box30325_15_gram12_checked : box30325_15_gram12.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram8_right = true :=
  Tree.checkToFrom_split_eq box30325_15_gram12_run box30325_15_gram12_left_eq box30325_15_gram12_right_eq box30325_15_gram13_checked box30325_15_gram14_checked

def box30325_15_gram8 : Tree 12 := .split 2 0xb2a6a862 10 11 (99733248854096) box30325_15_gram9 box30325_15_gram12
private theorem box30325_15_gram8_checked : box30325_15_gram8.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram7_left = true :=
  Tree.checkToFrom_split_eq box30325_15_gram8_run box30325_15_gram8_left_eq box30325_15_gram8_right_eq box30325_15_gram9_checked box30325_15_gram12_checked

private def box30325_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram7_right.bind (run row30325Orientation.signs 1 0x92a6))).map Grid.toRows)
private def box30325_15_gram15_run0 : Option (Grid 12) := box30325_15_gram15_run0Rows.map Grid.ofRows
private theorem box30325_15_gram15_run0_eq : (box30325_15_gram7_right.bind (run row30325Orientation.signs 1 0x92a6)) = box30325_15_gram15_run0 := by decide +kernel

private theorem box30325_15_gram15_run : box30325_15_gram7_right.bind (run row30325Orientation.signs 1 0x92a6) = box30325_15_gram15_run0 :=
  box30325_15_gram15_run0_eq

private def box30325_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram15_run0 0 0 10 11 (99733248854096) false).map Grid.toRows)
private def box30325_15_gram15_left : Option (Grid 12) := box30325_15_gram15_leftRows.map Grid.ofRows
private theorem box30325_15_gram15_left_eq : splitChild? row30325Orientation.signs box30325_15_gram15_run0 0 0 10 11 (99733248854096) false = box30325_15_gram15_left := by decide +kernel

private def box30325_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram15_run0 0 0 10 11 (99733248854096) true).map Grid.toRows)
private def box30325_15_gram15_right : Option (Grid 12) := box30325_15_gram15_rightRows.map Grid.ofRows
private theorem box30325_15_gram15_right_eq : splitChild? row30325Orientation.signs box30325_15_gram15_run0 0 0 10 11 (99733248854096) true = box30325_15_gram15_right := by decide +kernel

private def box30325_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram15_left.bind (run row30325Orientation.signs 14 0xa491a1b998a691b4918465829862815221baa8b682b6b2a6a8b5b2a5))).map Grid.toRows)
private def box30325_15_gram16_run0 : Option (Grid 12) := box30325_15_gram16_run0Rows.map Grid.ofRows
private theorem box30325_15_gram16_run0_eq : (box30325_15_gram15_left.bind (run row30325Orientation.signs 14 0xa491a1b998a691b4918465829862815221baa8b682b6b2a6a8b5b2a5)) = box30325_15_gram16_run0 := by decide +kernel

private theorem box30325_15_gram16_run : box30325_15_gram15_left.bind (run row30325Orientation.signs 14 0xa491a1b998a691b4918465829862815221baa8b682b6b2a6a8b5b2a5) = box30325_15_gram16_run0 :=
  box30325_15_gram16_run0_eq

private def box30325_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram16_run0 0 0 6 10 (-49304855514970) false).map Grid.toRows)
private def box30325_15_gram16_left : Option (Grid 12) := box30325_15_gram16_leftRows.map Grid.ofRows
private theorem box30325_15_gram16_left_eq : splitChild? row30325Orientation.signs box30325_15_gram16_run0 0 0 6 10 (-49304855514970) false = box30325_15_gram16_left := by decide +kernel

private def box30325_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram16_run0 0 0 6 10 (-49304855514970) true).map Grid.toRows)
private def box30325_15_gram16_right : Option (Grid 12) := box30325_15_gram16_rightRows.map Grid.ofRows
private theorem box30325_15_gram16_right_eq : splitChild? row30325Orientation.signs box30325_15_gram16_run0 0 0 6 10 (-49304855514970) true = box30325_15_gram16_right := by decide +kernel

private def box30325_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram16_left.bind (run row30325Orientation.signs 2 0x86baa896))).map Grid.toRows)
private def box30325_15_gram17_run0 : Option (Grid 12) := box30325_15_gram17_run0Rows.map Grid.ofRows
private theorem box30325_15_gram17_run0_eq : (box30325_15_gram16_left.bind (run row30325Orientation.signs 2 0x86baa896)) = box30325_15_gram17_run0 := by decide +kernel

private theorem box30325_15_gram17_run : box30325_15_gram16_left.bind (run row30325Orientation.signs 2 0x86baa896) = box30325_15_gram17_run0 :=
  box30325_15_gram17_run0_eq

def box30325_15_gram17 : Tree 12 := .close 2 0x86baa896
private theorem box30325_15_gram17_checked : box30325_15_gram17.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram16_left = true :=
  Tree.checkToFrom_close_eq box30325_15_gram17_run (by decide +kernel)

private def box30325_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram16_right.bind (run row30325Orientation.signs 27 0x61a9a6b891a5a894a1849184a163815261523120a4b921b963b898a695a6b3a692a632a6a486a376a2b576ba65baa8b682b6b2a6a896))).map Grid.toRows)
private def box30325_15_gram18_run0 : Option (Grid 12) := box30325_15_gram18_run0Rows.map Grid.ofRows
private theorem box30325_15_gram18_run0_eq : (box30325_15_gram16_right.bind (run row30325Orientation.signs 27 0x61a9a6b891a5a894a1849184a163815261523120a4b921b963b898a695a6b3a692a632a6a486a376a2b576ba65baa8b682b6b2a6a896)) = box30325_15_gram18_run0 := by decide +kernel

private theorem box30325_15_gram18_run : box30325_15_gram16_right.bind (run row30325Orientation.signs 27 0x61a9a6b891a5a894a1849184a163815261523120a4b921b963b898a695a6b3a692a632a6a486a376a2b576ba65baa8b682b6b2a6a896) = box30325_15_gram18_run0 :=
  box30325_15_gram18_run0_eq

def box30325_15_gram18 : Tree 12 := .close 27 0x61a9a6b891a5a894a1849184a163815261523120a4b921b963b898a695a6b3a692a632a6a486a376a2b576ba65baa8b682b6b2a6a896
private theorem box30325_15_gram18_checked : box30325_15_gram18.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box30325_15_gram18_run (by decide +kernel)

def box30325_15_gram16 : Tree 12 := .split 14 0xa491a1b998a691b4918465829862815221baa8b682b6b2a6a8b5b2a5 6 10 (-49304855514970) box30325_15_gram17 box30325_15_gram18
private theorem box30325_15_gram16_checked : box30325_15_gram16.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram15_left = true :=
  Tree.checkToFrom_split_eq box30325_15_gram16_run box30325_15_gram16_left_eq box30325_15_gram16_right_eq box30325_15_gram17_checked box30325_15_gram18_checked

private def box30325_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram15_right.bind (run row30325Orientation.signs 3 0x71a575baa8b7))).map Grid.toRows)
private def box30325_15_gram19_run0 : Option (Grid 12) := box30325_15_gram19_run0Rows.map Grid.ofRows
private theorem box30325_15_gram19_run0_eq : (box30325_15_gram15_right.bind (run row30325Orientation.signs 3 0x71a575baa8b7)) = box30325_15_gram19_run0 := by decide +kernel

private theorem box30325_15_gram19_run : box30325_15_gram15_right.bind (run row30325Orientation.signs 3 0x71a575baa8b7) = box30325_15_gram19_run0 :=
  box30325_15_gram19_run0_eq

private def box30325_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram19_run0 0 0 6 10 (-49304855514970) false).map Grid.toRows)
private def box30325_15_gram19_left : Option (Grid 12) := box30325_15_gram19_leftRows.map Grid.ofRows
private theorem box30325_15_gram19_left_eq : splitChild? row30325Orientation.signs box30325_15_gram19_run0 0 0 6 10 (-49304855514970) false = box30325_15_gram19_left := by decide +kernel

private def box30325_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram19_run0 0 0 6 10 (-49304855514970) true).map Grid.toRows)
private def box30325_15_gram19_right : Option (Grid 12) := box30325_15_gram19_rightRows.map Grid.ofRows
private theorem box30325_15_gram19_right_eq : splitChild? row30325Orientation.signs box30325_15_gram19_run0 0 0 6 10 (-49304855514970) true = box30325_15_gram19_right := by decide +kernel

private def box30325_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram19_left.bind (run row30325Orientation.signs 5 0xa896b296986292a672a6))).map Grid.toRows)
private def box30325_15_gram20_run0 : Option (Grid 12) := box30325_15_gram20_run0Rows.map Grid.ofRows
private theorem box30325_15_gram20_run0_eq : (box30325_15_gram19_left.bind (run row30325Orientation.signs 5 0xa896b296986292a672a6)) = box30325_15_gram20_run0 := by decide +kernel

private theorem box30325_15_gram20_run : box30325_15_gram19_left.bind (run row30325Orientation.signs 5 0xa896b296986292a672a6) = box30325_15_gram20_run0 :=
  box30325_15_gram20_run0_eq

private def box30325_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram20_run0 0 0 10 11 (110729809733630) false).map Grid.toRows)
private def box30325_15_gram20_left : Option (Grid 12) := box30325_15_gram20_leftRows.map Grid.ofRows
private theorem box30325_15_gram20_left_eq : splitChild? row30325Orientation.signs box30325_15_gram20_run0 0 0 10 11 (110729809733630) false = box30325_15_gram20_left := by decide +kernel

private def box30325_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram20_run0 0 0 10 11 (110729809733630) true).map Grid.toRows)
private def box30325_15_gram20_right : Option (Grid 12) := box30325_15_gram20_rightRows.map Grid.ofRows
private theorem box30325_15_gram20_right_eq : splitChild? row30325Orientation.signs box30325_15_gram20_run0 0 0 10 11 (110729809733630) true = box30325_15_gram20_right := by decide +kernel

private def box30325_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram20_left.bind (run row30325Orientation.signs 31 0x7631312071b961a963a832a8219782b697a6b2a692a6a896a3763176a2b572b571a591b4918498628152615276ba75ba65ba21ba65a8a8b682b6b2a6a1b5))).map Grid.toRows)
private def box30325_15_gram21_run0 : Option (Grid 12) := box30325_15_gram21_run0Rows.map Grid.ofRows
private theorem box30325_15_gram21_run0_eq : (box30325_15_gram20_left.bind (run row30325Orientation.signs 31 0x7631312071b961a963a832a8219782b697a6b2a692a6a896a3763176a2b572b571a591b4918498628152615276ba75ba65ba21ba65a8a8b682b6b2a6a1b5)) = box30325_15_gram21_run0 := by decide +kernel

private theorem box30325_15_gram21_run : box30325_15_gram20_left.bind (run row30325Orientation.signs 31 0x7631312071b961a963a832a8219782b697a6b2a692a6a896a3763176a2b572b571a591b4918498628152615276ba75ba65ba21ba65a8a8b682b6b2a6a1b5) = box30325_15_gram21_run0 :=
  box30325_15_gram21_run0_eq

def box30325_15_gram21 : Tree 12 := .close 31 0x7631312071b961a963a832a8219782b697a6b2a692a6a896a3763176a2b572b571a591b4918498628152615276ba75ba65ba21ba65a8a8b682b6b2a6a1b5
private theorem box30325_15_gram21_checked : box30325_15_gram21.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram20_left = true :=
  Tree.checkToFrom_close_eq box30325_15_gram21_run (by decide +kernel)

private def box30325_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram20_right.bind (run row30325Orientation.signs 32 0x6173765371925382536261526532927121303120321065ba219792a632a63176a2b572b57163719265826152312071b961a9a3b753b7219782b6b3a6b2a6a2b572b591b4918498a26582b3a7a8b682b697a6b2a692a6a376a2b571a5a86276ba75ba65ba82b6b2a6a2b5))).map Grid.toRows)
private def box30325_15_gram22_run0 : Option (Grid 12) := box30325_15_gram22_run0Rows.map Grid.ofRows
private theorem box30325_15_gram22_run0_eq : (box30325_15_gram20_right.bind (run row30325Orientation.signs 32 0x6173765371925382536261526532927121303120321065ba219792a632a63176a2b572b57163719265826152312071b961a9a3b753b7219782b6b3a6b2a6a2b572b591b4918498a26582b3a7a8b682b697a6b2a692a6a376a2b571a5a86276ba75ba65ba82b6b2a6a2b5)) = box30325_15_gram22_run0 := by decide +kernel

private def box30325_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram22_run0.bind (run row30325Orientation.signs 21 0x6173765371925382536261526532927121303120321065ba219792a632a63176a2b572b5716371926582))).map Grid.toRows)
private def box30325_15_gram22_run32 : Option (Grid 12) := box30325_15_gram22_run32Rows.map Grid.ofRows
private theorem box30325_15_gram22_run32_eq : (box30325_15_gram22_run0.bind (run row30325Orientation.signs 21 0x6173765371925382536261526532927121303120321065ba219792a632a63176a2b572b5716371926582)) = box30325_15_gram22_run32 := by decide +kernel

private theorem box30325_15_gram22_run : box30325_15_gram20_right.bind (run row30325Orientation.signs 53 0x6173765371925382536261526532927121303120321065ba219792a632a63176a2b572b57163719265826152312071b961a9a3b753b7219782b6b3a6b2a6a2b572b591b4918498a26582b3a7a8b682b697a6b2a692a6a376a2b571a5a86276ba75ba65ba82b6b2a6a2b5) = box30325_15_gram22_run32 :=
  run_from_eq row30325Orientation.signs 32 21 0x6173765371925382536261526532927121303120321065ba219792a632a63176a2b572b57163719265826152312071b961a9a3b753b7219782b6b3a6b2a6a2b572b591b4918498a26582b3a7a8b682b697a6b2a692a6a376a2b571a5a86276ba75ba65ba82b6b2a6a2b5 box30325_15_gram22_run0_eq (box30325_15_gram22_run32_eq)

def box30325_15_gram22 : Tree 12 := .close 53 0x6173765371925382536261526532927121303120321065ba219792a632a63176a2b572b57163719265826152312071b961a9a3b753b7219782b6b3a6b2a6a2b572b591b4918498a26582b3a7a8b682b697a6b2a692a6a376a2b571a5a86276ba75ba65ba82b6b2a6a2b5
private theorem box30325_15_gram22_checked : box30325_15_gram22.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box30325_15_gram22_run (by decide +kernel)

def box30325_15_gram20 : Tree 12 := .split 5 0xa896b296986292a672a6 10 11 (110729809733630) box30325_15_gram21 box30325_15_gram22
private theorem box30325_15_gram20_checked : box30325_15_gram20.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram19_left = true :=
  Tree.checkToFrom_split_eq box30325_15_gram20_run box30325_15_gram20_left_eq box30325_15_gram20_right_eq box30325_15_gram21_checked box30325_15_gram22_checked

private def box30325_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram19_right.bind (run row30325Orientation.signs 32 0x927192617261213061a9a1b732a6a3763176b1a571a5a19591b495a37163538293726152653276b1936121303120321021b961a9a1b73176b1a571a5a19591b495a37163538293726152936121303120321021b961a9a1b793a782a63176b1a591b4a89472637163615297b1a4b121303120321021b961a9a1b7a4863176b1a591b4716361522130312021b961a9a1b73176b1a591b4716361522130312021b961a9a1b73176b1a591b465a3716361522130312021b961a9a1b732a63176b1a5a49161a9a3b7a1b795a6b3a671a5a16371636152312021b961a932a691b4918465a365baa3b753b765a798a697a6b3a672b5815276ba21baa3b7a8b6b3a6b2a692a6a376))).map Grid.toRows)
private def box30325_15_gram23_run0 : Option (Grid 12) := box30325_15_gram23_run0Rows.map Grid.ofRows
private theorem box30325_15_gram23_run0_eq : (box30325_15_gram19_right.bind (run row30325Orientation.signs 32 0x927192617261213061a9a1b732a6a3763176b1a571a5a19591b495a37163538293726152653276b1936121303120321021b961a9a1b73176b1a571a5a19591b495a37163538293726152936121303120321021b961a9a1b793a782a63176b1a591b4a89472637163615297b1a4b121303120321021b961a9a1b7a4863176b1a591b4716361522130312021b961a9a1b73176b1a591b4716361522130312021b961a9a1b73176b1a591b465a3716361522130312021b961a9a1b732a63176b1a5a49161a9a3b7a1b795a6b3a671a5a16371636152312021b961a932a691b4918465a365baa3b753b765a798a697a6b3a672b5815276ba21baa3b7a8b6b3a6b2a692a6a376)) = box30325_15_gram23_run0 := by decide +kernel

private def box30325_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram23_run0.bind (run row30325Orientation.signs 32 0x927192617261213061a9a1b732a6a3763176b1a571a5a19591b495a37163538293726152653276b1936121303120321021b961a9a1b73176b1a571a5a19591b495a37163538293726152936121303120321021b961a9a1b793a782a63176b1a591b4a89472637163615297b1a4b121303120321021b961a9a1b7a4863176b1a591b4716361522130312021b961a9a1b73176b1a591b4716361522130312021b961a9a1b73176b1a591b465a3716361522130312021b961a9a1b732a63176b1a5a49161a9))).map Grid.toRows)
private def box30325_15_gram23_run32 : Option (Grid 12) := box30325_15_gram23_run32Rows.map Grid.ofRows
private theorem box30325_15_gram23_run32_eq : (box30325_15_gram23_run0.bind (run row30325Orientation.signs 32 0x927192617261213061a9a1b732a6a3763176b1a571a5a19591b495a37163538293726152653276b1936121303120321021b961a9a1b73176b1a571a5a19591b495a37163538293726152936121303120321021b961a9a1b793a782a63176b1a591b4a89472637163615297b1a4b121303120321021b961a9a1b7a4863176b1a591b4716361522130312021b961a9a1b73176b1a591b4716361522130312021b961a9a1b73176b1a591b465a3716361522130312021b961a9a1b732a63176b1a5a49161a9)) = box30325_15_gram23_run32 := by decide +kernel

private def box30325_15_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram23_run32.bind (run row30325Orientation.signs 32 0x927192617261213061a9a1b732a6a3763176b1a571a5a19591b495a37163538293726152653276b1936121303120321021b961a9a1b73176b1a571a5a19591b495a37163538293726152936121303120321021b961a9a1b793a782a63176b1a591b4a89472637163615297b1a4b121303120321021b961a9a1b7a4863176b1a591b47163))).map Grid.toRows)
private def box30325_15_gram23_run64 : Option (Grid 12) := box30325_15_gram23_run64Rows.map Grid.ofRows
private theorem box30325_15_gram23_run64_eq : (box30325_15_gram23_run32.bind (run row30325Orientation.signs 32 0x927192617261213061a9a1b732a6a3763176b1a571a5a19591b495a37163538293726152653276b1936121303120321021b961a9a1b73176b1a571a5a19591b495a37163538293726152936121303120321021b961a9a1b793a782a63176b1a591b4a89472637163615297b1a4b121303120321021b961a9a1b7a4863176b1a591b47163)) = box30325_15_gram23_run64 := by decide +kernel

private def box30325_15_gram23_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram23_run64.bind (run row30325Orientation.signs 32 0x927192617261213061a9a1b732a6a3763176b1a571a5a19591b495a37163538293726152653276b1936121303120321021b961a9a1b73176b1a571a5a19591b495a37163))).map Grid.toRows)
private def box30325_15_gram23_run96 : Option (Grid 12) := box30325_15_gram23_run96Rows.map Grid.ofRows
private theorem box30325_15_gram23_run96_eq : (box30325_15_gram23_run64.bind (run row30325Orientation.signs 32 0x927192617261213061a9a1b732a6a3763176b1a571a5a19591b495a37163538293726152653276b1936121303120321021b961a9a1b73176b1a571a5a19591b495a37163)) = box30325_15_gram23_run96 := by decide +kernel

private def box30325_15_gram23_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram23_run96.bind (run row30325Orientation.signs 2 0x92719261))).map Grid.toRows)
private def box30325_15_gram23_run128 : Option (Grid 12) := box30325_15_gram23_run128Rows.map Grid.ofRows
private theorem box30325_15_gram23_run128_eq : (box30325_15_gram23_run96.bind (run row30325Orientation.signs 2 0x92719261)) = box30325_15_gram23_run128 := by decide +kernel

private theorem box30325_15_gram23_run : box30325_15_gram19_right.bind (run row30325Orientation.signs 130 0x927192617261213061a9a1b732a6a3763176b1a571a5a19591b495a37163538293726152653276b1936121303120321021b961a9a1b73176b1a571a5a19591b495a37163538293726152936121303120321021b961a9a1b793a782a63176b1a591b4a89472637163615297b1a4b121303120321021b961a9a1b7a4863176b1a591b4716361522130312021b961a9a1b73176b1a591b4716361522130312021b961a9a1b73176b1a591b465a3716361522130312021b961a9a1b732a63176b1a5a49161a9a3b7a1b795a6b3a671a5a16371636152312021b961a932a691b4918465a365baa3b753b765a798a697a6b3a672b5815276ba21baa3b7a8b6b3a6b2a692a6a376) = box30325_15_gram23_run128 :=
  run_from_eq row30325Orientation.signs 32 98 0x927192617261213061a9a1b732a6a3763176b1a571a5a19591b495a37163538293726152653276b1936121303120321021b961a9a1b73176b1a571a5a19591b495a37163538293726152936121303120321021b961a9a1b793a782a63176b1a591b4a89472637163615297b1a4b121303120321021b961a9a1b7a4863176b1a591b4716361522130312021b961a9a1b73176b1a591b4716361522130312021b961a9a1b73176b1a591b465a3716361522130312021b961a9a1b732a63176b1a5a49161a9a3b7a1b795a6b3a671a5a16371636152312021b961a932a691b4918465a365baa3b753b765a798a697a6b3a672b5815276ba21baa3b7a8b6b3a6b2a692a6a376 box30325_15_gram23_run0_eq (run_from_eq row30325Orientation.signs 32 66 0x927192617261213061a9a1b732a6a3763176b1a571a5a19591b495a37163538293726152653276b1936121303120321021b961a9a1b73176b1a571a5a19591b495a37163538293726152936121303120321021b961a9a1b793a782a63176b1a591b4a89472637163615297b1a4b121303120321021b961a9a1b7a4863176b1a591b4716361522130312021b961a9a1b73176b1a591b4716361522130312021b961a9a1b73176b1a591b465a3716361522130312021b961a9a1b732a63176b1a5a49161a9 box30325_15_gram23_run32_eq (run_from_eq row30325Orientation.signs 32 34 0x927192617261213061a9a1b732a6a3763176b1a571a5a19591b495a37163538293726152653276b1936121303120321021b961a9a1b73176b1a571a5a19591b495a37163538293726152936121303120321021b961a9a1b793a782a63176b1a591b4a89472637163615297b1a4b121303120321021b961a9a1b7a4863176b1a591b47163 box30325_15_gram23_run64_eq (run_from_eq row30325Orientation.signs 32 2 0x927192617261213061a9a1b732a6a3763176b1a571a5a19591b495a37163538293726152653276b1936121303120321021b961a9a1b73176b1a571a5a19591b495a37163 box30325_15_gram23_run96_eq (box30325_15_gram23_run128_eq))))

def box30325_15_gram23 : Tree 12 := .close 130 0x927192617261213061a9a1b732a6a3763176b1a571a5a19591b495a37163538293726152653276b1936121303120321021b961a9a1b73176b1a571a5a19591b495a37163538293726152936121303120321021b961a9a1b793a782a63176b1a591b4a89472637163615297b1a4b121303120321021b961a9a1b7a4863176b1a591b4716361522130312021b961a9a1b73176b1a591b4716361522130312021b961a9a1b73176b1a591b465a3716361522130312021b961a9a1b732a63176b1a5a49161a9a3b7a1b795a6b3a671a5a16371636152312021b961a932a691b4918465a365baa3b753b765a798a697a6b3a672b5815276ba21baa3b7a8b6b3a6b2a692a6a376
private theorem box30325_15_gram23_checked : box30325_15_gram23.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box30325_15_gram23_run (by decide +kernel)

def box30325_15_gram19 : Tree 12 := .split 3 0x71a575baa8b7 6 10 (-49304855514970) box30325_15_gram20 box30325_15_gram23
private theorem box30325_15_gram19_checked : box30325_15_gram19.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram15_right = true :=
  Tree.checkToFrom_split_eq box30325_15_gram19_run box30325_15_gram19_left_eq box30325_15_gram19_right_eq box30325_15_gram20_checked box30325_15_gram23_checked

def box30325_15_gram15 : Tree 12 := .split 1 0x92a6 10 11 (99733248854096) box30325_15_gram16 box30325_15_gram19
private theorem box30325_15_gram15_checked : box30325_15_gram15.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box30325_15_gram15_run box30325_15_gram15_left_eq box30325_15_gram15_right_eq box30325_15_gram16_checked box30325_15_gram19_checked

def box30325_15_gram7 : Tree 12 := .split 0 0x0 6 10 (-68733339076337) box30325_15_gram8 box30325_15_gram15
private theorem box30325_15_gram7_checked : box30325_15_gram7.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box30325_15_gram7_run box30325_15_gram7_left_eq box30325_15_gram7_right_eq box30325_15_gram8_checked box30325_15_gram15_checked

def box30325_15_gram3 : Tree 12 := .split 0 0x0 10 11 (77740127095028) box30325_15_gram4 box30325_15_gram7
private theorem box30325_15_gram3_checked : box30325_15_gram3.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box30325_15_gram3_run box30325_15_gram3_left_eq box30325_15_gram3_right_eq box30325_15_gram4_checked box30325_15_gram7_checked

def box30325_15_gram1 : Tree 12 := .split 1 0xa1b5 6 10 (-107590306199072) box30325_15_gram2 box30325_15_gram3
private theorem box30325_15_gram1_checked : box30325_15_gram1.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box30325_15_gram1_run box30325_15_gram1_left_eq box30325_15_gram1_right_eq box30325_15_gram2_checked box30325_15_gram3_checked

private theorem box30325_15_gram24_run : box30325_15_gram0_right.bind (run row30325Orientation.signs 0 0x0) = box30325_15_gram0_right :=
  run_from_zero row30325Orientation.signs 0 box30325_15_gram0_right

private def box30325_15_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram0_right 0 0 6 10 (-77045069062732) false).map Grid.toRows)
private def box30325_15_gram24_left : Option (Grid 12) := box30325_15_gram24_leftRows.map Grid.ofRows
private theorem box30325_15_gram24_left_eq : splitChild? row30325Orientation.signs box30325_15_gram0_right 0 0 6 10 (-77045069062732) false = box30325_15_gram24_left := by decide +kernel

private def box30325_15_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram0_right 0 0 6 10 (-77045069062732) true).map Grid.toRows)
private def box30325_15_gram24_right : Option (Grid 12) := box30325_15_gram24_rightRows.map Grid.ofRows
private theorem box30325_15_gram24_right_eq : splitChild? row30325Orientation.signs box30325_15_gram0_right 0 0 6 10 (-77045069062732) true = box30325_15_gram24_right := by decide +kernel

private def box30325_15_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram24_left.bind (run row30325Orientation.signs 32 0x76317130312071b921b961a932a8a3b7b98671a5a19591b49184706395b298a297a275ba72bab3a8a8b692a672a69586a6b5a2b5a1b561b5ba6565b26582a86282b6b2a6))).map Grid.toRows)
private def box30325_15_gram25_run0 : Option (Grid 12) := box30325_15_gram25_run0Rows.map Grid.ofRows
private theorem box30325_15_gram25_run0_eq : (box30325_15_gram24_left.bind (run row30325Orientation.signs 32 0x76317130312071b921b961a932a8a3b7b98671a5a19591b49184706395b298a297a275ba72bab3a8a8b692a672a69586a6b5a2b5a1b561b5ba6565b26582a86282b6b2a6)) = box30325_15_gram25_run0 := by decide +kernel

private def box30325_15_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram25_run0.bind (run row30325Orientation.signs 2 0x76317130))).map Grid.toRows)
private def box30325_15_gram25_run32 : Option (Grid 12) := box30325_15_gram25_run32Rows.map Grid.ofRows
private theorem box30325_15_gram25_run32_eq : (box30325_15_gram25_run0.bind (run row30325Orientation.signs 2 0x76317130)) = box30325_15_gram25_run32 := by decide +kernel

private theorem box30325_15_gram25_run : box30325_15_gram24_left.bind (run row30325Orientation.signs 34 0x76317130312071b921b961a932a8a3b7b98671a5a19591b49184706395b298a297a275ba72bab3a8a8b692a672a69586a6b5a2b5a1b561b5ba6565b26582a86282b6b2a6) = box30325_15_gram25_run32 :=
  run_from_eq row30325Orientation.signs 32 2 0x76317130312071b921b961a932a8a3b7b98671a5a19591b49184706395b298a297a275ba72bab3a8a8b692a672a69586a6b5a2b5a1b561b5ba6565b26582a86282b6b2a6 box30325_15_gram25_run0_eq (box30325_15_gram25_run32_eq)

def box30325_15_gram25 : Tree 12 := .close 34 0x76317130312071b921b961a932a8a3b7b98671a5a19591b49184706395b298a297a275ba72bab3a8a8b692a672a69586a6b5a2b5a1b561b5ba6565b26582a86282b6b2a6
private theorem box30325_15_gram25_checked : box30325_15_gram25.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram24_left = true :=
  Tree.checkToFrom_close_eq box30325_15_gram25_run (by decide +kernel)

private theorem box30325_15_gram26_run : box30325_15_gram24_right.bind (run row30325Orientation.signs 0 0x0) = box30325_15_gram24_right :=
  run_from_zero row30325Orientation.signs 0 box30325_15_gram24_right

private def box30325_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram24_right 0 0 10 11 (165712614131302) false).map Grid.toRows)
private def box30325_15_gram26_left : Option (Grid 12) := box30325_15_gram26_leftRows.map Grid.ofRows
private theorem box30325_15_gram26_left_eq : splitChild? row30325Orientation.signs box30325_15_gram24_right 0 0 10 11 (165712614131302) false = box30325_15_gram26_left := by decide +kernel

private def box30325_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram24_right 0 0 10 11 (165712614131302) true).map Grid.toRows)
private def box30325_15_gram26_right : Option (Grid 12) := box30325_15_gram26_rightRows.map Grid.ofRows
private theorem box30325_15_gram26_right_eq : splitChild? row30325Orientation.signs box30325_15_gram24_right 0 0 10 11 (165712614131302) true = box30325_15_gram26_right := by decide +kernel

private theorem box30325_15_gram27_run : box30325_15_gram26_left.bind (run row30325Orientation.signs 0 0x0) = box30325_15_gram26_left :=
  run_from_zero row30325Orientation.signs 0 box30325_15_gram26_left

private def box30325_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram26_left 0 0 6 10 (-53460720508167) false).map Grid.toRows)
private def box30325_15_gram27_left : Option (Grid 12) := box30325_15_gram27_leftRows.map Grid.ofRows
private theorem box30325_15_gram27_left_eq : splitChild? row30325Orientation.signs box30325_15_gram26_left 0 0 6 10 (-53460720508167) false = box30325_15_gram27_left := by decide +kernel

private def box30325_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram26_left 0 0 6 10 (-53460720508167) true).map Grid.toRows)
private def box30325_15_gram27_right : Option (Grid 12) := box30325_15_gram27_rightRows.map Grid.ofRows
private theorem box30325_15_gram27_right_eq : splitChild? row30325Orientation.signs box30325_15_gram26_left 0 0 6 10 (-53460720508167) true = box30325_15_gram27_right := by decide +kernel

private def box30325_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram27_left.bind (run row30325Orientation.signs 5 0x9376a2b597a6b2a6a376))).map Grid.toRows)
private def box30325_15_gram28_run0 : Option (Grid 12) := box30325_15_gram28_run0Rows.map Grid.ofRows
private theorem box30325_15_gram28_run0_eq : (box30325_15_gram27_left.bind (run row30325Orientation.signs 5 0x9376a2b597a6b2a6a376)) = box30325_15_gram28_run0 := by decide +kernel

private theorem box30325_15_gram28_run : box30325_15_gram27_left.bind (run row30325Orientation.signs 5 0x9376a2b597a6b2a6a376) = box30325_15_gram28_run0 :=
  box30325_15_gram28_run0_eq

private def box30325_15_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram28_run0 0 0 10 11 (143719492372233) false).map Grid.toRows)
private def box30325_15_gram28_left : Option (Grid 12) := box30325_15_gram28_leftRows.map Grid.ofRows
private theorem box30325_15_gram28_left_eq : splitChild? row30325Orientation.signs box30325_15_gram28_run0 0 0 10 11 (143719492372233) false = box30325_15_gram28_left := by decide +kernel

private def box30325_15_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram28_run0 0 0 10 11 (143719492372233) true).map Grid.toRows)
private def box30325_15_gram28_right : Option (Grid 12) := box30325_15_gram28_rightRows.map Grid.ofRows
private theorem box30325_15_gram28_right_eq : splitChild? row30325Orientation.signs box30325_15_gram28_run0 0 0 10 11 (143719492372233) true = box30325_15_gram28_right := by decide +kernel

private def box30325_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram28_left.bind (run row30325Orientation.signs 4 0x72b571a575baa1b5))).map Grid.toRows)
private def box30325_15_gram29_run0 : Option (Grid 12) := box30325_15_gram29_run0Rows.map Grid.ofRows
private theorem box30325_15_gram29_run0_eq : (box30325_15_gram28_left.bind (run row30325Orientation.signs 4 0x72b571a575baa1b5)) = box30325_15_gram29_run0 := by decide +kernel

private theorem box30325_15_gram29_run : box30325_15_gram28_left.bind (run row30325Orientation.signs 4 0x72b571a575baa1b5) = box30325_15_gram29_run0 :=
  box30325_15_gram29_run0_eq

private def box30325_15_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram29_run0 0 0 6 10 (-65252894785450) false).map Grid.toRows)
private def box30325_15_gram29_left : Option (Grid 12) := box30325_15_gram29_leftRows.map Grid.ofRows
private theorem box30325_15_gram29_left_eq : splitChild? row30325Orientation.signs box30325_15_gram29_run0 0 0 6 10 (-65252894785450) false = box30325_15_gram29_left := by decide +kernel

private def box30325_15_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram29_run0 0 0 6 10 (-65252894785450) true).map Grid.toRows)
private def box30325_15_gram29_right : Option (Grid 12) := box30325_15_gram29_rightRows.map Grid.ofRows
private theorem box30325_15_gram29_right_eq : splitChild? row30325Orientation.signs box30325_15_gram29_run0 0 0 6 10 (-65252894785450) true = box30325_15_gram29_right := by decide +kernel

private def box30325_15_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram29_left.bind (run row30325Orientation.signs 23 0x7163719261527130312071b921b961a932a8a2b591b49184706365829862603265baa8b682b697a6b2a692a6a862))).map Grid.toRows)
private def box30325_15_gram30_run0 : Option (Grid 12) := box30325_15_gram30_run0Rows.map Grid.ofRows
private theorem box30325_15_gram30_run0_eq : (box30325_15_gram29_left.bind (run row30325Orientation.signs 23 0x7163719261527130312071b921b961a932a8a2b591b49184706365829862603265baa8b682b697a6b2a692a6a862)) = box30325_15_gram30_run0 := by decide +kernel

private theorem box30325_15_gram30_run : box30325_15_gram29_left.bind (run row30325Orientation.signs 23 0x7163719261527130312071b921b961a932a8a2b591b49184706365829862603265baa8b682b697a6b2a692a6a862) = box30325_15_gram30_run0 :=
  box30325_15_gram30_run0_eq

def box30325_15_gram30 : Tree 12 := .close 23 0x7163719261527130312071b921b961a932a8a2b591b49184706365829862603265baa8b682b697a6b2a692a6a862
private theorem box30325_15_gram30_checked : box30325_15_gram30.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram29_left = true :=
  Tree.checkToFrom_close_eq box30325_15_gram30_run (by decide +kernel)

private def box30325_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram29_right.bind (run row30325Orientation.signs 27 0xb1a7a1b66173716371926152312071b931b921b961a993a692a672a632a6a2b591b491846582986265bab3a782b697a6b2a692a6a376))).map Grid.toRows)
private def box30325_15_gram31_run0 : Option (Grid 12) := box30325_15_gram31_run0Rows.map Grid.ofRows
private theorem box30325_15_gram31_run0_eq : (box30325_15_gram29_right.bind (run row30325Orientation.signs 27 0xb1a7a1b66173716371926152312071b931b921b961a993a692a672a632a6a2b591b491846582986265bab3a782b697a6b2a692a6a376)) = box30325_15_gram31_run0 := by decide +kernel

private theorem box30325_15_gram31_run : box30325_15_gram29_right.bind (run row30325Orientation.signs 27 0xb1a7a1b66173716371926152312071b931b921b961a993a692a672a632a6a2b591b491846582986265bab3a782b697a6b2a692a6a376) = box30325_15_gram31_run0 :=
  box30325_15_gram31_run0_eq

def box30325_15_gram31 : Tree 12 := .close 27 0xb1a7a1b66173716371926152312071b931b921b961a993a692a672a632a6a2b591b491846582986265bab3a782b697a6b2a692a6a376
private theorem box30325_15_gram31_checked : box30325_15_gram31.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram29_right = true :=
  Tree.checkToFrom_close_eq box30325_15_gram31_run (by decide +kernel)

def box30325_15_gram29 : Tree 12 := .split 4 0x72b571a575baa1b5 6 10 (-65252894785450) box30325_15_gram30 box30325_15_gram31
private theorem box30325_15_gram29_checked : box30325_15_gram29.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram28_left = true :=
  Tree.checkToFrom_split_eq box30325_15_gram29_run box30325_15_gram29_left_eq box30325_15_gram29_right_eq box30325_15_gram30_checked box30325_15_gram31_checked

private def box30325_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram28_right.bind (run row30325Orientation.signs 19 0x312031b921b932a891b493844382a862986242b942b832a8b3a7a8b698b682b6b9a6b2a692a6))).map Grid.toRows)
private def box30325_15_gram32_run0 : Option (Grid 12) := box30325_15_gram32_run0Rows.map Grid.ofRows
private theorem box30325_15_gram32_run0_eq : (box30325_15_gram28_right.bind (run row30325Orientation.signs 19 0x312031b921b932a891b493844382a862986242b942b832a8b3a7a8b698b682b6b9a6b2a692a6)) = box30325_15_gram32_run0 := by decide +kernel

private theorem box30325_15_gram32_run : box30325_15_gram28_right.bind (run row30325Orientation.signs 19 0x312031b921b932a891b493844382a862986242b942b832a8b3a7a8b698b682b6b9a6b2a692a6) = box30325_15_gram32_run0 :=
  box30325_15_gram32_run0_eq

def box30325_15_gram32 : Tree 12 := .close 19 0x312031b921b932a891b493844382a862986242b942b832a8b3a7a8b698b682b6b9a6b2a692a6
private theorem box30325_15_gram32_checked : box30325_15_gram32.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram28_right = true :=
  Tree.checkToFrom_close_eq box30325_15_gram32_run (by decide +kernel)

def box30325_15_gram28 : Tree 12 := .split 5 0x9376a2b597a6b2a6a376 10 11 (143719492372233) box30325_15_gram29 box30325_15_gram32
private theorem box30325_15_gram28_checked : box30325_15_gram28.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram27_left = true :=
  Tree.checkToFrom_split_eq box30325_15_gram28_run box30325_15_gram28_left_eq box30325_15_gram28_right_eq box30325_15_gram29_checked box30325_15_gram32_checked

private def box30325_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram27_right.bind (run row30325Orientation.signs 1 0xa376))).map Grid.toRows)
private def box30325_15_gram33_run0 : Option (Grid 12) := box30325_15_gram33_run0Rows.map Grid.ofRows
private theorem box30325_15_gram33_run0_eq : (box30325_15_gram27_right.bind (run row30325Orientation.signs 1 0xa376)) = box30325_15_gram33_run0 := by decide +kernel

private theorem box30325_15_gram33_run : box30325_15_gram27_right.bind (run row30325Orientation.signs 1 0xa376) = box30325_15_gram33_run0 :=
  box30325_15_gram33_run0_eq

private def box30325_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram33_run0 0 0 10 11 (143719492372233) false).map Grid.toRows)
private def box30325_15_gram33_left : Option (Grid 12) := box30325_15_gram33_leftRows.map Grid.ofRows
private theorem box30325_15_gram33_left_eq : splitChild? row30325Orientation.signs box30325_15_gram33_run0 0 0 10 11 (143719492372233) false = box30325_15_gram33_left := by decide +kernel

private def box30325_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram33_run0 0 0 10 11 (143719492372233) true).map Grid.toRows)
private def box30325_15_gram33_right : Option (Grid 12) := box30325_15_gram33_rightRows.map Grid.ofRows
private theorem box30325_15_gram33_right_eq : splitChild? row30325Orientation.signs box30325_15_gram33_run0 0 0 10 11 (143719492372233) true = box30325_15_gram33_right := by decide +kernel

private def box30325_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram33_left.bind (run row30325Orientation.signs 3 0x75baa8b7b3a7))).map Grid.toRows)
private def box30325_15_gram34_run0 : Option (Grid 12) := box30325_15_gram34_run0Rows.map Grid.ofRows
private theorem box30325_15_gram34_run0_eq : (box30325_15_gram33_left.bind (run row30325Orientation.signs 3 0x75baa8b7b3a7)) = box30325_15_gram34_run0 := by decide +kernel

private theorem box30325_15_gram34_run : box30325_15_gram33_left.bind (run row30325Orientation.signs 3 0x75baa8b7b3a7) = box30325_15_gram34_run0 :=
  box30325_15_gram34_run0_eq

private def box30325_15_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram34_run0 0 0 6 10 (-41668546230885) false).map Grid.toRows)
private def box30325_15_gram34_left : Option (Grid 12) := box30325_15_gram34_leftRows.map Grid.ofRows
private theorem box30325_15_gram34_left_eq : splitChild? row30325Orientation.signs box30325_15_gram34_run0 0 0 6 10 (-41668546230885) false = box30325_15_gram34_left := by decide +kernel

private def box30325_15_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram34_run0 0 0 6 10 (-41668546230885) true).map Grid.toRows)
private def box30325_15_gram34_right : Option (Grid 12) := box30325_15_gram34_rightRows.map Grid.ofRows
private theorem box30325_15_gram34_right_eq : splitChild? row30325Orientation.signs box30325_15_gram34_run0 0 0 6 10 (-41668546230885) true = box30325_15_gram34_right := by decide +kernel

private def box30325_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram34_left.bind (run row30325Orientation.signs 5 0x92a632a6a2b593a6b2a6))).map Grid.toRows)
private def box30325_15_gram35_run0 : Option (Grid 12) := box30325_15_gram35_run0Rows.map Grid.ofRows
private theorem box30325_15_gram35_run0_eq : (box30325_15_gram34_left.bind (run row30325Orientation.signs 5 0x92a632a6a2b593a6b2a6)) = box30325_15_gram35_run0 := by decide +kernel

private theorem box30325_15_gram35_run : box30325_15_gram34_left.bind (run row30325Orientation.signs 5 0x92a632a6a2b593a6b2a6) = box30325_15_gram35_run0 :=
  box30325_15_gram35_run0_eq

private def box30325_15_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram35_run0 0 0 10 11 (132722931492699) false).map Grid.toRows)
private def box30325_15_gram35_left : Option (Grid 12) := box30325_15_gram35_leftRows.map Grid.ofRows
private theorem box30325_15_gram35_left_eq : splitChild? row30325Orientation.signs box30325_15_gram35_run0 0 0 10 11 (132722931492699) false = box30325_15_gram35_left := by decide +kernel

private def box30325_15_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram35_run0 0 0 10 11 (132722931492699) true).map Grid.toRows)
private def box30325_15_gram35_right : Option (Grid 12) := box30325_15_gram35_rightRows.map Grid.ofRows
private theorem box30325_15_gram35_right_eq : splitChild? row30325Orientation.signs box30325_15_gram35_run0 0 0 10 11 (132722931492699) true = box30325_15_gram35_right := by decide +kernel

private def box30325_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram35_left.bind (run row30325Orientation.signs 32 0x532121303120321031b921b953b7b3a693a6b2a692a632a6b986a2b5b1a591b49184a16398a293a26152312075ba65ba21ba63b865a8a3b7a8b682b6b3a6b2a6a1b5))).map Grid.toRows)
private def box30325_15_gram36_run0 : Option (Grid 12) := box30325_15_gram36_run0Rows.map Grid.ofRows
private theorem box30325_15_gram36_run0_eq : (box30325_15_gram35_left.bind (run row30325Orientation.signs 32 0x532121303120321031b921b953b7b3a693a6b2a692a632a6b986a2b5b1a591b49184a16398a293a26152312075ba65ba21ba63b865a8a3b7a8b682b6b3a6b2a6a1b5)) = box30325_15_gram36_run0 := by decide +kernel

private def box30325_15_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram36_run0.bind (run row30325Orientation.signs 1 0x5321))).map Grid.toRows)
private def box30325_15_gram36_run32 : Option (Grid 12) := box30325_15_gram36_run32Rows.map Grid.ofRows
private theorem box30325_15_gram36_run32_eq : (box30325_15_gram36_run0.bind (run row30325Orientation.signs 1 0x5321)) = box30325_15_gram36_run32 := by decide +kernel

private theorem box30325_15_gram36_run : box30325_15_gram35_left.bind (run row30325Orientation.signs 33 0x532121303120321031b921b953b7b3a693a6b2a692a632a6b986a2b5b1a591b49184a16398a293a26152312075ba65ba21ba63b865a8a3b7a8b682b6b3a6b2a6a1b5) = box30325_15_gram36_run32 :=
  run_from_eq row30325Orientation.signs 32 1 0x532121303120321031b921b953b7b3a693a6b2a692a632a6b986a2b5b1a591b49184a16398a293a26152312075ba65ba21ba63b865a8a3b7a8b682b6b3a6b2a6a1b5 box30325_15_gram36_run0_eq (box30325_15_gram36_run32_eq)

def box30325_15_gram36 : Tree 12 := .close 33 0x532121303120321031b921b953b7b3a693a6b2a692a632a6b986a2b5b1a591b49184a16398a293a26152312075ba65ba21ba63b865a8a3b7a8b682b6b3a6b2a6a1b5
private theorem box30325_15_gram36_checked : box30325_15_gram36.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram35_left = true :=
  Tree.checkToFrom_close_eq box30325_15_gram36_run (by decide +kernel)

private def box30325_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram35_right.bind (run row30325Orientation.signs 8 0xa8b787a2a8b7a2b587a2a8b6b2a672a6))).map Grid.toRows)
private def box30325_15_gram37_run0 : Option (Grid 12) := box30325_15_gram37_run0Rows.map Grid.ofRows
private theorem box30325_15_gram37_run0_eq : (box30325_15_gram35_right.bind (run row30325Orientation.signs 8 0xa8b787a2a8b7a2b587a2a8b6b2a672a6)) = box30325_15_gram37_run0 := by decide +kernel

private theorem box30325_15_gram37_run : box30325_15_gram35_right.bind (run row30325Orientation.signs 8 0xa8b787a2a8b7a2b587a2a8b6b2a672a6) = box30325_15_gram37_run0 :=
  box30325_15_gram37_run0_eq

private def box30325_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram37_run0 0 0 6 10 (-47564633369526) false).map Grid.toRows)
private def box30325_15_gram37_left : Option (Grid 12) := box30325_15_gram37_leftRows.map Grid.ofRows
private theorem box30325_15_gram37_left_eq : splitChild? row30325Orientation.signs box30325_15_gram37_run0 0 0 6 10 (-47564633369526) false = box30325_15_gram37_left := by decide +kernel

private def box30325_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram37_run0 0 0 6 10 (-47564633369526) true).map Grid.toRows)
private def box30325_15_gram37_right : Option (Grid 12) := box30325_15_gram37_rightRows.map Grid.ofRows
private theorem box30325_15_gram37_right_eq : splitChild? row30325Orientation.signs box30325_15_gram37_run0 0 0 6 10 (-47564633369526) true = box30325_15_gram37_right := by decide +kernel

private def box30325_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram37_left.bind (run row30325Orientation.signs 14 0x312031b921b993a632a6a37691b4918498a293a263a8b3a7a8b692a6))).map Grid.toRows)
private def box30325_15_gram38_run0 : Option (Grid 12) := box30325_15_gram38_run0Rows.map Grid.ofRows
private theorem box30325_15_gram38_run0_eq : (box30325_15_gram37_left.bind (run row30325Orientation.signs 14 0x312031b921b993a632a6a37691b4918498a293a263a8b3a7a8b692a6)) = box30325_15_gram38_run0 := by decide +kernel

private theorem box30325_15_gram38_run : box30325_15_gram37_left.bind (run row30325Orientation.signs 14 0x312031b921b993a632a6a37691b4918498a293a263a8b3a7a8b692a6) = box30325_15_gram38_run0 :=
  box30325_15_gram38_run0_eq

def box30325_15_gram38 : Tree 12 := .close 14 0x312031b921b993a632a6a37691b4918498a293a263a8b3a7a8b692a6
private theorem box30325_15_gram38_checked : box30325_15_gram38.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram37_left = true :=
  Tree.checkToFrom_close_eq box30325_15_gram38_run (by decide +kernel)

private def box30325_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram37_right.bind (run row30325Orientation.signs 16 0x321031b921b993a632a6a376a2b591b4918498a293a263a8b3a7a8b6b2a6a376))).map Grid.toRows)
private def box30325_15_gram39_run0 : Option (Grid 12) := box30325_15_gram39_run0Rows.map Grid.ofRows
private theorem box30325_15_gram39_run0_eq : (box30325_15_gram37_right.bind (run row30325Orientation.signs 16 0x321031b921b993a632a6a376a2b591b4918498a293a263a8b3a7a8b6b2a6a376)) = box30325_15_gram39_run0 := by decide +kernel

private theorem box30325_15_gram39_run : box30325_15_gram37_right.bind (run row30325Orientation.signs 16 0x321031b921b993a632a6a376a2b591b4918498a293a263a8b3a7a8b6b2a6a376) = box30325_15_gram39_run0 :=
  box30325_15_gram39_run0_eq

def box30325_15_gram39 : Tree 12 := .close 16 0x321031b921b993a632a6a376a2b591b4918498a293a263a8b3a7a8b6b2a6a376
private theorem box30325_15_gram39_checked : box30325_15_gram39.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram37_right = true :=
  Tree.checkToFrom_close_eq box30325_15_gram39_run (by decide +kernel)

def box30325_15_gram37 : Tree 12 := .split 8 0xa8b787a2a8b7a2b587a2a8b6b2a672a6 6 10 (-47564633369526) box30325_15_gram38 box30325_15_gram39
private theorem box30325_15_gram37_checked : box30325_15_gram37.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram35_right = true :=
  Tree.checkToFrom_split_eq box30325_15_gram37_run box30325_15_gram37_left_eq box30325_15_gram37_right_eq box30325_15_gram38_checked box30325_15_gram39_checked

def box30325_15_gram35 : Tree 12 := .split 5 0x92a632a6a2b593a6b2a6 10 11 (132722931492699) box30325_15_gram36 box30325_15_gram37
private theorem box30325_15_gram35_checked : box30325_15_gram35.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram34_left = true :=
  Tree.checkToFrom_split_eq box30325_15_gram35_run box30325_15_gram35_left_eq box30325_15_gram35_right_eq box30325_15_gram36_checked box30325_15_gram37_checked

private def box30325_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram34_right.bind (run row30325Orientation.signs 32 0x918691b481946194918481a291726170217061302130712021ba31b7b1a571a5706360a2a051a120712021baa063706360a250a2a12021baa163a06360a26152a0323260312063b8b3a632a665a3a06360a2a3b753b7b3a6a076706360a2a07272b57063a062603232606130312021ba63b8a3b798a6b3a6b2a692a632a6a2b56582603263b8a3b7a8b682b697a6b3a6b2a672a632a6a376))).map Grid.toRows)
private def box30325_15_gram40_run0 : Option (Grid 12) := box30325_15_gram40_run0Rows.map Grid.ofRows
private theorem box30325_15_gram40_run0_eq : (box30325_15_gram34_right.bind (run row30325Orientation.signs 32 0x918691b481946194918481a291726170217061302130712021ba31b7b1a571a5706360a2a051a120712021baa063706360a250a2a12021baa163a06360a26152a0323260312063b8b3a632a665a3a06360a2a3b753b7b3a6a076706360a2a07272b57063a062603232606130312021ba63b8a3b798a6b3a6b2a692a632a6a2b56582603263b8a3b7a8b682b697a6b3a6b2a672a632a6a376)) = box30325_15_gram40_run0 := by decide +kernel

private def box30325_15_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram40_run0.bind (run row30325Orientation.signs 32 0x918691b481946194918481a291726170217061302130712021ba31b7b1a571a5706360a2a051a120712021baa063706360a250a2a12021baa163a06360a26152a0323260312063b8b3a632a665a3a06360a2a3b753b7b3a6))).map Grid.toRows)
private def box30325_15_gram40_run32 : Option (Grid 12) := box30325_15_gram40_run32Rows.map Grid.ofRows
private theorem box30325_15_gram40_run32_eq : (box30325_15_gram40_run0.bind (run row30325Orientation.signs 32 0x918691b481946194918481a291726170217061302130712021ba31b7b1a571a5706360a2a051a120712021baa063706360a250a2a12021baa163a06360a26152a0323260312063b8b3a632a665a3a06360a2a3b753b7b3a6)) = box30325_15_gram40_run32 := by decide +kernel

private def box30325_15_gram40_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram40_run32.bind (run row30325Orientation.signs 12 0x918691b481946194918481a2917261702170613021307120))).map Grid.toRows)
private def box30325_15_gram40_run64 : Option (Grid 12) := box30325_15_gram40_run64Rows.map Grid.ofRows
private theorem box30325_15_gram40_run64_eq : (box30325_15_gram40_run32.bind (run row30325Orientation.signs 12 0x918691b481946194918481a2917261702170613021307120)) = box30325_15_gram40_run64 := by decide +kernel

private theorem box30325_15_gram40_run : box30325_15_gram34_right.bind (run row30325Orientation.signs 76 0x918691b481946194918481a291726170217061302130712021ba31b7b1a571a5706360a2a051a120712021baa063706360a250a2a12021baa163a06360a26152a0323260312063b8b3a632a665a3a06360a2a3b753b7b3a6a076706360a2a07272b57063a062603232606130312021ba63b8a3b798a6b3a6b2a692a632a6a2b56582603263b8a3b7a8b682b697a6b3a6b2a672a632a6a376) = box30325_15_gram40_run64 :=
  run_from_eq row30325Orientation.signs 32 44 0x918691b481946194918481a291726170217061302130712021ba31b7b1a571a5706360a2a051a120712021baa063706360a250a2a12021baa163a06360a26152a0323260312063b8b3a632a665a3a06360a2a3b753b7b3a6a076706360a2a07272b57063a062603232606130312021ba63b8a3b798a6b3a6b2a692a632a6a2b56582603263b8a3b7a8b682b697a6b3a6b2a672a632a6a376 box30325_15_gram40_run0_eq (run_from_eq row30325Orientation.signs 32 12 0x918691b481946194918481a291726170217061302130712021ba31b7b1a571a5706360a2a051a120712021baa063706360a250a2a12021baa163a06360a26152a0323260312063b8b3a632a665a3a06360a2a3b753b7b3a6 box30325_15_gram40_run32_eq (box30325_15_gram40_run64_eq))

def box30325_15_gram40 : Tree 12 := .close 76 0x918691b481946194918481a291726170217061302130712021ba31b7b1a571a5706360a2a051a120712021baa063706360a250a2a12021baa163a06360a26152a0323260312063b8b3a632a665a3a06360a2a3b753b7b3a6a076706360a2a07272b57063a062603232606130312021ba63b8a3b798a6b3a6b2a692a632a6a2b56582603263b8a3b7a8b682b697a6b3a6b2a672a632a6a376
private theorem box30325_15_gram40_checked : box30325_15_gram40.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram34_right = true :=
  Tree.checkToFrom_close_eq box30325_15_gram40_run (by decide +kernel)

def box30325_15_gram34 : Tree 12 := .split 3 0x75baa8b7b3a7 6 10 (-41668546230885) box30325_15_gram35 box30325_15_gram40
private theorem box30325_15_gram34_checked : box30325_15_gram34.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram33_left = true :=
  Tree.checkToFrom_split_eq box30325_15_gram34_run box30325_15_gram34_left_eq box30325_15_gram34_right_eq box30325_15_gram35_checked box30325_15_gram40_checked

private def box30325_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram33_right.bind (run row30325Orientation.signs 6 0x3260603232a6a2b5b3a7b2a6))).map Grid.toRows)
private def box30325_15_gram41_run0 : Option (Grid 12) := box30325_15_gram41_run0Rows.map Grid.ofRows
private theorem box30325_15_gram41_run0_eq : (box30325_15_gram33_right.bind (run row30325Orientation.signs 6 0x3260603232a6a2b5b3a7b2a6)) = box30325_15_gram41_run0 := by decide +kernel

private theorem box30325_15_gram41_run : box30325_15_gram33_right.bind (run row30325Orientation.signs 6 0x3260603232a6a2b5b3a7b2a6) = box30325_15_gram41_run0 :=
  box30325_15_gram41_run0_eq

private def box30325_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram41_run0 0 0 6 10 (-41668546230885) false).map Grid.toRows)
private def box30325_15_gram41_left : Option (Grid 12) := box30325_15_gram41_leftRows.map Grid.ofRows
private theorem box30325_15_gram41_left_eq : splitChild? row30325Orientation.signs box30325_15_gram41_run0 0 0 6 10 (-41668546230885) false = box30325_15_gram41_left := by decide +kernel

private def box30325_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_15_gram41_run0 0 0 6 10 (-41668546230885) true).map Grid.toRows)
private def box30325_15_gram41_right : Option (Grid 12) := box30325_15_gram41_rightRows.map Grid.ofRows
private theorem box30325_15_gram41_right_eq : splitChild? row30325Orientation.signs box30325_15_gram41_run0 0 0 6 10 (-41668546230885) true = box30325_15_gram41_right := by decide +kernel

private def box30325_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram41_left.bind (run row30325Orientation.signs 14 0x213031b921b932a8a8b791b487a293a2a8b6b9a693a6b2a692a672a6))).map Grid.toRows)
private def box30325_15_gram42_run0 : Option (Grid 12) := box30325_15_gram42_run0Rows.map Grid.ofRows
private theorem box30325_15_gram42_run0_eq : (box30325_15_gram41_left.bind (run row30325Orientation.signs 14 0x213031b921b932a8a8b791b487a293a2a8b6b9a693a6b2a692a672a6)) = box30325_15_gram42_run0 := by decide +kernel

private theorem box30325_15_gram42_run : box30325_15_gram41_left.bind (run row30325Orientation.signs 14 0x213031b921b932a8a8b791b487a293a2a8b6b9a693a6b2a692a672a6) = box30325_15_gram42_run0 :=
  box30325_15_gram42_run0_eq

def box30325_15_gram42 : Tree 12 := .close 14 0x213031b921b932a8a8b791b487a293a2a8b6b9a693a6b2a692a672a6
private theorem box30325_15_gram42_checked : box30325_15_gram42.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box30325_15_gram42_run (by decide +kernel)

private def box30325_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram41_right.bind (run row30325Orientation.signs 13 0x932121303120321031b921b991b493a2b9a693a692a632a6a376))).map Grid.toRows)
private def box30325_15_gram43_run0 : Option (Grid 12) := box30325_15_gram43_run0Rows.map Grid.ofRows
private theorem box30325_15_gram43_run0_eq : (box30325_15_gram41_right.bind (run row30325Orientation.signs 13 0x932121303120321031b921b991b493a2b9a693a692a632a6a376)) = box30325_15_gram43_run0 := by decide +kernel

private theorem box30325_15_gram43_run : box30325_15_gram41_right.bind (run row30325Orientation.signs 13 0x932121303120321031b921b991b493a2b9a693a692a632a6a376) = box30325_15_gram43_run0 :=
  box30325_15_gram43_run0_eq

def box30325_15_gram43 : Tree 12 := .close 13 0x932121303120321031b921b991b493a2b9a693a692a632a6a376
private theorem box30325_15_gram43_checked : box30325_15_gram43.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box30325_15_gram43_run (by decide +kernel)

def box30325_15_gram41 : Tree 12 := .split 6 0x3260603232a6a2b5b3a7b2a6 6 10 (-41668546230885) box30325_15_gram42 box30325_15_gram43
private theorem box30325_15_gram41_checked : box30325_15_gram41.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram33_right = true :=
  Tree.checkToFrom_split_eq box30325_15_gram41_run box30325_15_gram41_left_eq box30325_15_gram41_right_eq box30325_15_gram42_checked box30325_15_gram43_checked

def box30325_15_gram33 : Tree 12 := .split 1 0xa376 10 11 (143719492372233) box30325_15_gram34 box30325_15_gram41
private theorem box30325_15_gram33_checked : box30325_15_gram33.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram27_right = true :=
  Tree.checkToFrom_split_eq box30325_15_gram33_run box30325_15_gram33_left_eq box30325_15_gram33_right_eq box30325_15_gram34_checked box30325_15_gram41_checked

def box30325_15_gram27 : Tree 12 := .split 0 0x0 6 10 (-53460720508167) box30325_15_gram28 box30325_15_gram33
private theorem box30325_15_gram27_checked : box30325_15_gram27.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box30325_15_gram27_run box30325_15_gram27_left_eq box30325_15_gram27_right_eq box30325_15_gram28_checked box30325_15_gram33_checked

private def box30325_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_15_gram26_right.bind (run row30325Orientation.signs 1 0xb0a6))).map Grid.toRows)
private def box30325_15_gram44_run0 : Option (Grid 12) := box30325_15_gram44_run0Rows.map Grid.ofRows
private theorem box30325_15_gram44_run0_eq : (box30325_15_gram26_right.bind (run row30325Orientation.signs 1 0xb0a6)) = box30325_15_gram44_run0 := by decide +kernel

private theorem box30325_15_gram44_run : box30325_15_gram26_right.bind (run row30325Orientation.signs 1 0xb0a6) = box30325_15_gram44_run0 :=
  box30325_15_gram44_run0_eq

def box30325_15_gram44 : Tree 12 := .close 1 0xb0a6
private theorem box30325_15_gram44_checked : box30325_15_gram44.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram26_right = true :=
  Tree.checkToFrom_close_eq box30325_15_gram44_run (by decide +kernel)

def box30325_15_gram26 : Tree 12 := .split 0 0x0 10 11 (165712614131302) box30325_15_gram27 box30325_15_gram44
private theorem box30325_15_gram26_checked : box30325_15_gram26.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram24_right = true :=
  Tree.checkToFrom_split_eq box30325_15_gram26_run box30325_15_gram26_left_eq box30325_15_gram26_right_eq box30325_15_gram27_checked box30325_15_gram44_checked

def box30325_15_gram24 : Tree 12 := .split 0 0x0 6 10 (-77045069062732) box30325_15_gram25 box30325_15_gram26
private theorem box30325_15_gram24_checked : box30325_15_gram24.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box30325_15_gram24_run box30325_15_gram24_left_eq box30325_15_gram24_right_eq box30325_15_gram25_checked box30325_15_gram26_checked

def box30325_15_gram0 : Tree 12 := .split 2 0x64b98763 10 11 (121726370613165) box30325_15_gram1 box30325_15_gram24
private theorem box30325_15_gram0_checked : box30325_15_gram0.checkToFrom row30325Orientation.signs (fun _ => false) box30325_15_start = true :=
  Tree.checkToFrom_split_eq box30325_15_gram0_run box30325_15_gram0_left_eq box30325_15_gram0_right_eq box30325_15_gram1_checked box30325_15_gram24_checked

def box30325_15 : CoherenceTree 12 := .box box30325_15_gram0

theorem box30325_15_checked : box30325_15.withAngles row30325Pattern row30325Orientation.signs row30325Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30325Pattern) (s := row30325Orientation.signs) (cuts := row30325Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box30325_15_gram0)
    box30325_15_start_eq box30325_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
