module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30325Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30325 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30325_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30325Pattern row30325Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box30325_14_start : Option (Grid 12) := box30325_14_startRows.map Grid.ofRows
private theorem box30325_14_start_eq : (some (angleStart row30325Pattern row30325Cuts (208959985835573, 209329421742506))) = box30325_14_start := by decide +kernel

private def box30325_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_start.bind (run row30325Orientation.signs 7 0x326064b9b37687636582a8626032))).map Grid.toRows)
private def box30325_14_gram0_run0 : Option (Grid 12) := box30325_14_gram0_run0Rows.map Grid.ofRows
private theorem box30325_14_gram0_run0_eq : (box30325_14_start.bind (run row30325Orientation.signs 7 0x326064b9b37687636582a8626032)) = box30325_14_gram0_run0 := by decide +kernel

private theorem box30325_14_gram0_run : box30325_14_start.bind (run row30325Orientation.signs 7 0x326064b9b37687636582a8626032) = box30325_14_gram0_run0 :=
  box30325_14_gram0_run0_eq

private def box30325_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram0_run0 0 0 10 11 (121023470286590) false).map Grid.toRows)
private def box30325_14_gram0_left : Option (Grid 12) := box30325_14_gram0_leftRows.map Grid.ofRows
private theorem box30325_14_gram0_left_eq : splitChild? row30325Orientation.signs box30325_14_gram0_run0 0 0 10 11 (121023470286590) false = box30325_14_gram0_left := by decide +kernel

private def box30325_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram0_run0 0 0 10 11 (121023470286590) true).map Grid.toRows)
private def box30325_14_gram0_right : Option (Grid 12) := box30325_14_gram0_rightRows.map Grid.ofRows
private theorem box30325_14_gram0_right_eq : splitChild? row30325Orientation.signs box30325_14_gram0_run0 0 0 10 11 (121023470286590) true = box30325_14_gram0_right := by decide +kernel

private def box30325_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram0_left.bind (run row30325Orientation.signs 1 0xa1b5))).map Grid.toRows)
private def box30325_14_gram1_run0 : Option (Grid 12) := box30325_14_gram1_run0Rows.map Grid.ofRows
private theorem box30325_14_gram1_run0_eq : (box30325_14_gram0_left.bind (run row30325Orientation.signs 1 0xa1b5)) = box30325_14_gram1_run0 := by decide +kernel

private theorem box30325_14_gram1_run : box30325_14_gram0_left.bind (run row30325Orientation.signs 1 0xa1b5) = box30325_14_gram1_run0 :=
  box30325_14_gram1_run0_eq

private def box30325_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram1_run0 0 0 6 10 (-107500063733859) false).map Grid.toRows)
private def box30325_14_gram1_left : Option (Grid 12) := box30325_14_gram1_leftRows.map Grid.ofRows
private theorem box30325_14_gram1_left_eq : splitChild? row30325Orientation.signs box30325_14_gram1_run0 0 0 6 10 (-107500063733859) false = box30325_14_gram1_left := by decide +kernel

private def box30325_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram1_run0 0 0 6 10 (-107500063733859) true).map Grid.toRows)
private def box30325_14_gram1_right : Option (Grid 12) := box30325_14_gram1_rightRows.map Grid.ofRows
private theorem box30325_14_gram1_right_eq : splitChild? row30325Orientation.signs box30325_14_gram1_run0 0 0 6 10 (-107500063733859) true = box30325_14_gram1_right := by decide +kernel

private def box30325_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram1_left.bind (run row30325Orientation.signs 1 0xa296))).map Grid.toRows)
private def box30325_14_gram2_run0 : Option (Grid 12) := box30325_14_gram2_run0Rows.map Grid.ofRows
private theorem box30325_14_gram2_run0_eq : (box30325_14_gram1_left.bind (run row30325Orientation.signs 1 0xa296)) = box30325_14_gram2_run0 := by decide +kernel

private theorem box30325_14_gram2_run : box30325_14_gram1_left.bind (run row30325Orientation.signs 1 0xa296) = box30325_14_gram2_run0 :=
  box30325_14_gram2_run0_eq

def box30325_14_gram2 : Tree 12 := .close 1 0xa296
private theorem box30325_14_gram2_checked : box30325_14_gram2.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box30325_14_gram2_run (by decide +kernel)

private def box30325_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram1_right.bind (run row30325Orientation.signs 1 0x92a6))).map Grid.toRows)
private def box30325_14_gram3_run0 : Option (Grid 12) := box30325_14_gram3_run0Rows.map Grid.ofRows
private theorem box30325_14_gram3_run0_eq : (box30325_14_gram1_right.bind (run row30325Orientation.signs 1 0x92a6)) = box30325_14_gram3_run0 := by decide +kernel

private theorem box30325_14_gram3_run : box30325_14_gram1_right.bind (run row30325Orientation.signs 1 0x92a6) = box30325_14_gram3_run0 :=
  box30325_14_gram3_run0_eq

private def box30325_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram3_run0 0 0 10 11 (76870494558632) false).map Grid.toRows)
private def box30325_14_gram3_left : Option (Grid 12) := box30325_14_gram3_leftRows.map Grid.ofRows
private theorem box30325_14_gram3_left_eq : splitChild? row30325Orientation.signs box30325_14_gram3_run0 0 0 10 11 (76870494558632) false = box30325_14_gram3_left := by decide +kernel

private def box30325_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram3_run0 0 0 10 11 (76870494558632) true).map Grid.toRows)
private def box30325_14_gram3_right : Option (Grid 12) := box30325_14_gram3_rightRows.map Grid.ofRows
private theorem box30325_14_gram3_right_eq : splitChild? row30325Orientation.signs box30325_14_gram3_run0 0 0 10 11 (76870494558632) true = box30325_14_gram3_right := by decide +kernel

private def box30325_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram3_left.bind (run row30325Orientation.signs 9 0x92baba7575ba4296ba7575baba7575bab2a5))).map Grid.toRows)
private def box30325_14_gram4_run0 : Option (Grid 12) := box30325_14_gram4_run0Rows.map Grid.ofRows
private theorem box30325_14_gram4_run0_eq : (box30325_14_gram3_left.bind (run row30325Orientation.signs 9 0x92baba7575ba4296ba7575baba7575bab2a5)) = box30325_14_gram4_run0 := by decide +kernel

private theorem box30325_14_gram4_run : box30325_14_gram3_left.bind (run row30325Orientation.signs 9 0x92baba7575ba4296ba7575baba7575bab2a5) = box30325_14_gram4_run0 :=
  box30325_14_gram4_run0_eq

private def box30325_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram4_run0 0 0 6 10 (-68139212996285) false).map Grid.toRows)
private def box30325_14_gram4_left : Option (Grid 12) := box30325_14_gram4_leftRows.map Grid.ofRows
private theorem box30325_14_gram4_left_eq : splitChild? row30325Orientation.signs box30325_14_gram4_run0 0 0 6 10 (-68139212996285) false = box30325_14_gram4_left := by decide +kernel

private def box30325_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram4_run0 0 0 6 10 (-68139212996285) true).map Grid.toRows)
private def box30325_14_gram4_right : Option (Grid 12) := box30325_14_gram4_rightRows.map Grid.ofRows
private theorem box30325_14_gram4_right_eq : splitChild? row30325Orientation.signs box30325_14_gram4_run0 0 0 6 10 (-68139212996285) true = box30325_14_gram4_right := by decide +kernel

private def box30325_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram4_left.bind (run row30325Orientation.signs 1 0xa296))).map Grid.toRows)
private def box30325_14_gram5_run0 : Option (Grid 12) := box30325_14_gram5_run0Rows.map Grid.ofRows
private theorem box30325_14_gram5_run0_eq : (box30325_14_gram4_left.bind (run row30325Orientation.signs 1 0xa296)) = box30325_14_gram5_run0 := by decide +kernel

private theorem box30325_14_gram5_run : box30325_14_gram4_left.bind (run row30325Orientation.signs 1 0xa296) = box30325_14_gram5_run0 :=
  box30325_14_gram5_run0_eq

def box30325_14_gram5 : Tree 12 := .close 1 0xa296
private theorem box30325_14_gram5_checked : box30325_14_gram5.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram4_left = true :=
  Tree.checkToFrom_close_eq box30325_14_gram5_run (by decide +kernel)

private def box30325_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram4_right.bind (run row30325Orientation.signs 8 0x94baa4b9b4a9a49292ba42ba42b9b2a6))).map Grid.toRows)
private def box30325_14_gram6_run0 : Option (Grid 12) := box30325_14_gram6_run0Rows.map Grid.ofRows
private theorem box30325_14_gram6_run0_eq : (box30325_14_gram4_right.bind (run row30325Orientation.signs 8 0x94baa4b9b4a9a49292ba42ba42b9b2a6)) = box30325_14_gram6_run0 := by decide +kernel

private theorem box30325_14_gram6_run : box30325_14_gram4_right.bind (run row30325Orientation.signs 8 0x94baa4b9b4a9a49292ba42ba42b9b2a6) = box30325_14_gram6_run0 :=
  box30325_14_gram6_run0_eq

def box30325_14_gram6 : Tree 12 := .close 8 0x94baa4b9b4a9a49292ba42ba42b9b2a6
private theorem box30325_14_gram6_checked : box30325_14_gram6.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box30325_14_gram6_run (by decide +kernel)

def box30325_14_gram4 : Tree 12 := .split 9 0x92baba7575ba4296ba7575baba7575bab2a5 6 10 (-68139212996285) box30325_14_gram5 box30325_14_gram6
private theorem box30325_14_gram4_checked : box30325_14_gram4.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box30325_14_gram4_run box30325_14_gram4_left_eq box30325_14_gram4_right_eq box30325_14_gram5_checked box30325_14_gram6_checked

private def box30325_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram3_right.bind (run row30325Orientation.signs 2 0x53b775ba))).map Grid.toRows)
private def box30325_14_gram7_run0 : Option (Grid 12) := box30325_14_gram7_run0Rows.map Grid.ofRows
private theorem box30325_14_gram7_run0_eq : (box30325_14_gram3_right.bind (run row30325Orientation.signs 2 0x53b775ba)) = box30325_14_gram7_run0 := by decide +kernel

private theorem box30325_14_gram7_run : box30325_14_gram3_right.bind (run row30325Orientation.signs 2 0x53b775ba) = box30325_14_gram7_run0 :=
  box30325_14_gram7_run0_eq

private def box30325_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram7_run0 0 0 6 10 (-68139212996285) false).map Grid.toRows)
private def box30325_14_gram7_left : Option (Grid 12) := box30325_14_gram7_leftRows.map Grid.ofRows
private theorem box30325_14_gram7_left_eq : splitChild? row30325Orientation.signs box30325_14_gram7_run0 0 0 6 10 (-68139212996285) false = box30325_14_gram7_left := by decide +kernel

private def box30325_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram7_run0 0 0 6 10 (-68139212996285) true).map Grid.toRows)
private def box30325_14_gram7_right : Option (Grid 12) := box30325_14_gram7_rightRows.map Grid.ofRows
private theorem box30325_14_gram7_right_eq : splitChild? row30325Orientation.signs box30325_14_gram7_run0 0 0 6 10 (-68139212996285) true = box30325_14_gram7_right := by decide +kernel

private def box30325_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram7_left.bind (run row30325Orientation.signs 4 0x9862b2a692a6a862))).map Grid.toRows)
private def box30325_14_gram8_run0 : Option (Grid 12) := box30325_14_gram8_run0Rows.map Grid.ofRows
private theorem box30325_14_gram8_run0_eq : (box30325_14_gram7_left.bind (run row30325Orientation.signs 4 0x9862b2a692a6a862)) = box30325_14_gram8_run0 := by decide +kernel

private theorem box30325_14_gram8_run : box30325_14_gram7_left.bind (run row30325Orientation.signs 4 0x9862b2a692a6a862) = box30325_14_gram8_run0 :=
  box30325_14_gram8_run0_eq

private def box30325_14_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram8_run0 0 0 10 11 (98946982422611) false).map Grid.toRows)
private def box30325_14_gram8_left : Option (Grid 12) := box30325_14_gram8_leftRows.map Grid.ofRows
private theorem box30325_14_gram8_left_eq : splitChild? row30325Orientation.signs box30325_14_gram8_run0 0 0 10 11 (98946982422611) false = box30325_14_gram8_left := by decide +kernel

private def box30325_14_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram8_run0 0 0 10 11 (98946982422611) true).map Grid.toRows)
private def box30325_14_gram8_right : Option (Grid 12) := box30325_14_gram8_rightRows.map Grid.ofRows
private theorem box30325_14_gram8_right_eq : splitChild? row30325Orientation.signs box30325_14_gram8_run0 0 0 10 11 (98946982422611) true = box30325_14_gram8_right := by decide +kernel

private def box30325_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram8_left.bind (run row30325Orientation.signs 4 0x72b571a575baa1b5))).map Grid.toRows)
private def box30325_14_gram9_run0 : Option (Grid 12) := box30325_14_gram9_run0Rows.map Grid.ofRows
private theorem box30325_14_gram9_run0_eq : (box30325_14_gram8_left.bind (run row30325Orientation.signs 4 0x72b571a575baa1b5)) = box30325_14_gram9_run0 := by decide +kernel

private theorem box30325_14_gram9_run : box30325_14_gram8_left.bind (run row30325Orientation.signs 4 0x72b571a575baa1b5) = box30325_14_gram9_run0 :=
  box30325_14_gram9_run0_eq

private def box30325_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram9_run0 0 0 6 10 (-87819638365072) false).map Grid.toRows)
private def box30325_14_gram9_left : Option (Grid 12) := box30325_14_gram9_leftRows.map Grid.ofRows
private theorem box30325_14_gram9_left_eq : splitChild? row30325Orientation.signs box30325_14_gram9_run0 0 0 6 10 (-87819638365072) false = box30325_14_gram9_left := by decide +kernel

private def box30325_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram9_run0 0 0 6 10 (-87819638365072) true).map Grid.toRows)
private def box30325_14_gram9_right : Option (Grid 12) := box30325_14_gram9_rightRows.map Grid.ofRows
private theorem box30325_14_gram9_right_eq : splitChild? row30325Orientation.signs box30325_14_gram9_run0 0 0 6 10 (-87819638365072) true = box30325_14_gram9_right := by decide +kernel

private def box30325_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram9_left.bind (run row30325Orientation.signs 15 0x21858194918491729862815297ba92ba21bab2a997a692a682a6a896a296))).map Grid.toRows)
private def box30325_14_gram10_run0 : Option (Grid 12) := box30325_14_gram10_run0Rows.map Grid.ofRows
private theorem box30325_14_gram10_run0_eq : (box30325_14_gram9_left.bind (run row30325Orientation.signs 15 0x21858194918491729862815297ba92ba21bab2a997a692a682a6a896a296)) = box30325_14_gram10_run0 := by decide +kernel

private theorem box30325_14_gram10_run : box30325_14_gram9_left.bind (run row30325Orientation.signs 15 0x21858194918491729862815297ba92ba21bab2a997a692a682a6a896a296) = box30325_14_gram10_run0 :=
  box30325_14_gram10_run0_eq

def box30325_14_gram10 : Tree 12 := .close 15 0x21858194918491729862815297ba92ba21bab2a997a692a682a6a896a296
private theorem box30325_14_gram10_checked : box30325_14_gram10.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box30325_14_gram10_run (by decide +kernel)

private def box30325_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram9_right.bind (run row30325Orientation.signs 8 0x98b6b9a698a69862a6b8a8b692a6a896))).map Grid.toRows)
private def box30325_14_gram11_run0 : Option (Grid 12) := box30325_14_gram11_run0Rows.map Grid.ofRows
private theorem box30325_14_gram11_run0_eq : (box30325_14_gram9_right.bind (run row30325Orientation.signs 8 0x98b6b9a698a69862a6b8a8b692a6a896)) = box30325_14_gram11_run0 := by decide +kernel

private theorem box30325_14_gram11_run : box30325_14_gram9_right.bind (run row30325Orientation.signs 8 0x98b6b9a698a69862a6b8a8b692a6a896) = box30325_14_gram11_run0 :=
  box30325_14_gram11_run0_eq

def box30325_14_gram11 : Tree 12 := .close 8 0x98b6b9a698a69862a6b8a8b692a6a896
private theorem box30325_14_gram11_checked : box30325_14_gram11.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box30325_14_gram11_run (by decide +kernel)

def box30325_14_gram9 : Tree 12 := .split 4 0x72b571a575baa1b5 6 10 (-87819638365072) box30325_14_gram10 box30325_14_gram11
private theorem box30325_14_gram9_checked : box30325_14_gram9.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram8_left = true :=
  Tree.checkToFrom_split_eq box30325_14_gram9_run box30325_14_gram9_left_eq box30325_14_gram9_right_eq box30325_14_gram10_checked box30325_14_gram11_checked

private def box30325_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram8_right.bind (run row30325Orientation.signs 7 0xa89692a6a2b572b571a575bab2a6))).map Grid.toRows)
private def box30325_14_gram12_run0 : Option (Grid 12) := box30325_14_gram12_run0Rows.map Grid.ofRows
private theorem box30325_14_gram12_run0_eq : (box30325_14_gram8_right.bind (run row30325Orientation.signs 7 0xa89692a6a2b572b571a575bab2a6)) = box30325_14_gram12_run0 := by decide +kernel

private theorem box30325_14_gram12_run : box30325_14_gram8_right.bind (run row30325Orientation.signs 7 0xa89692a6a2b572b571a575bab2a6) = box30325_14_gram12_run0 :=
  box30325_14_gram12_run0_eq

private def box30325_14_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram12_run0 0 0 6 10 (-87819638365072) false).map Grid.toRows)
private def box30325_14_gram12_left : Option (Grid 12) := box30325_14_gram12_leftRows.map Grid.ofRows
private theorem box30325_14_gram12_left_eq : splitChild? row30325Orientation.signs box30325_14_gram12_run0 0 0 6 10 (-87819638365072) false = box30325_14_gram12_left := by decide +kernel

private def box30325_14_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram12_run0 0 0 6 10 (-87819638365072) true).map Grid.toRows)
private def box30325_14_gram12_right : Option (Grid 12) := box30325_14_gram12_rightRows.map Grid.ofRows
private theorem box30325_14_gram12_right_eq : splitChild? row30325Orientation.signs box30325_14_gram12_run0 0 0 6 10 (-87819638365072) true = box30325_14_gram12_right := by decide +kernel

private def box30325_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram12_left.bind (run row30325Orientation.signs 22 0x2130219792a63176a2b5716397a271926152312065ba21b961a997a6b2a692a672a6a29691b4918498a2a862))).map Grid.toRows)
private def box30325_14_gram13_run0 : Option (Grid 12) := box30325_14_gram13_run0Rows.map Grid.ofRows
private theorem box30325_14_gram13_run0_eq : (box30325_14_gram12_left.bind (run row30325Orientation.signs 22 0x2130219792a63176a2b5716397a271926152312065ba21b961a997a6b2a692a672a6a29691b4918498a2a862)) = box30325_14_gram13_run0 := by decide +kernel

private theorem box30325_14_gram13_run : box30325_14_gram12_left.bind (run row30325Orientation.signs 22 0x2130219792a63176a2b5716397a271926152312065ba21b961a997a6b2a692a672a6a29691b4918498a2a862) = box30325_14_gram13_run0 :=
  box30325_14_gram13_run0_eq

def box30325_14_gram13 : Tree 12 := .close 22 0x2130219792a63176a2b5716397a271926152312065ba21b961a997a6b2a692a672a6a29691b4918498a2a862
private theorem box30325_14_gram13_checked : box30325_14_gram13.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram12_left = true :=
  Tree.checkToFrom_close_eq box30325_14_gram13_run (by decide +kernel)

private def box30325_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram12_right.bind (run row30325Orientation.signs 32 0x31b7b3a7b197b3a59184716397a27192a3825382a372617281527291637153212130312032106197219798a65376317671636152312071b921b961a992a682a6a896a2b591b491846582986265ba97a6b2a692a682a6a896))).map Grid.toRows)
private def box30325_14_gram14_run0 : Option (Grid 12) := box30325_14_gram14_run0Rows.map Grid.ofRows
private theorem box30325_14_gram14_run0_eq : (box30325_14_gram12_right.bind (run row30325Orientation.signs 32 0x31b7b3a7b197b3a59184716397a27192a3825382a372617281527291637153212130312032106197219798a65376317671636152312071b921b961a992a682a6a896a2b591b491846582986265ba97a6b2a692a682a6a896)) = box30325_14_gram14_run0 := by decide +kernel

private def box30325_14_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram14_run0.bind (run row30325Orientation.signs 12 0x31b7b3a7b197b3a59184716397a27192a3825382a3726172))).map Grid.toRows)
private def box30325_14_gram14_run32 : Option (Grid 12) := box30325_14_gram14_run32Rows.map Grid.ofRows
private theorem box30325_14_gram14_run32_eq : (box30325_14_gram14_run0.bind (run row30325Orientation.signs 12 0x31b7b3a7b197b3a59184716397a27192a3825382a3726172)) = box30325_14_gram14_run32 := by decide +kernel

private theorem box30325_14_gram14_run : box30325_14_gram12_right.bind (run row30325Orientation.signs 44 0x31b7b3a7b197b3a59184716397a27192a3825382a372617281527291637153212130312032106197219798a65376317671636152312071b921b961a992a682a6a896a2b591b491846582986265ba97a6b2a692a682a6a896) = box30325_14_gram14_run32 :=
  run_from_eq row30325Orientation.signs 32 12 0x31b7b3a7b197b3a59184716397a27192a3825382a372617281527291637153212130312032106197219798a65376317671636152312071b921b961a992a682a6a896a2b591b491846582986265ba97a6b2a692a682a6a896 box30325_14_gram14_run0_eq (box30325_14_gram14_run32_eq)

def box30325_14_gram14 : Tree 12 := .close 44 0x31b7b3a7b197b3a59184716397a27192a3825382a372617281527291637153212130312032106197219798a65376317671636152312071b921b961a992a682a6a896a2b591b491846582986265ba97a6b2a692a682a6a896
private theorem box30325_14_gram14_checked : box30325_14_gram14.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram12_right = true :=
  Tree.checkToFrom_close_eq box30325_14_gram14_run (by decide +kernel)

def box30325_14_gram12 : Tree 12 := .split 7 0xa89692a6a2b572b571a575bab2a6 6 10 (-87819638365072) box30325_14_gram13 box30325_14_gram14
private theorem box30325_14_gram12_checked : box30325_14_gram12.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram8_right = true :=
  Tree.checkToFrom_split_eq box30325_14_gram12_run box30325_14_gram12_left_eq box30325_14_gram12_right_eq box30325_14_gram13_checked box30325_14_gram14_checked

def box30325_14_gram8 : Tree 12 := .split 4 0x9862b2a692a6a862 10 11 (98946982422611) box30325_14_gram9 box30325_14_gram12
private theorem box30325_14_gram8_checked : box30325_14_gram8.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram7_left = true :=
  Tree.checkToFrom_split_eq box30325_14_gram8_run box30325_14_gram8_left_eq box30325_14_gram8_right_eq box30325_14_gram9_checked box30325_14_gram12_checked

private theorem box30325_14_gram15_run : box30325_14_gram7_right.bind (run row30325Orientation.signs 0 0x0) = box30325_14_gram7_right :=
  run_from_zero row30325Orientation.signs 0 box30325_14_gram7_right

private def box30325_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram7_right 0 0 10 11 (98946982422611) false).map Grid.toRows)
private def box30325_14_gram15_left : Option (Grid 12) := box30325_14_gram15_leftRows.map Grid.ofRows
private theorem box30325_14_gram15_left_eq : splitChild? row30325Orientation.signs box30325_14_gram7_right 0 0 10 11 (98946982422611) false = box30325_14_gram15_left := by decide +kernel

private def box30325_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram7_right 0 0 10 11 (98946982422611) true).map Grid.toRows)
private def box30325_14_gram15_right : Option (Grid 12) := box30325_14_gram15_rightRows.map Grid.ofRows
private theorem box30325_14_gram15_right_eq : splitChild? row30325Orientation.signs box30325_14_gram7_right 0 0 10 11 (98946982422611) true = box30325_14_gram15_right := by decide +kernel

private def box30325_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram15_left.bind (run row30325Orientation.signs 17 0x97b198a64296a2b571a591b491849862815275ba21baa8b682b6b2a6a8b5a1b5b2a5))).map Grid.toRows)
private def box30325_14_gram16_run0 : Option (Grid 12) := box30325_14_gram16_run0Rows.map Grid.ofRows
private theorem box30325_14_gram16_run0_eq : (box30325_14_gram15_left.bind (run row30325Orientation.signs 17 0x97b198a64296a2b571a591b491849862815275ba21baa8b682b6b2a6a8b5a1b5b2a5)) = box30325_14_gram16_run0 := by decide +kernel

private theorem box30325_14_gram16_run : box30325_14_gram15_left.bind (run row30325Orientation.signs 17 0x97b198a64296a2b571a591b491849862815275ba21baa8b682b6b2a6a8b5a1b5b2a5) = box30325_14_gram16_run0 :=
  box30325_14_gram16_run0_eq

private def box30325_14_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram16_run0 0 0 6 10 (-48458787627498) false).map Grid.toRows)
private def box30325_14_gram16_left : Option (Grid 12) := box30325_14_gram16_leftRows.map Grid.ofRows
private theorem box30325_14_gram16_left_eq : splitChild? row30325Orientation.signs box30325_14_gram16_run0 0 0 6 10 (-48458787627498) false = box30325_14_gram16_left := by decide +kernel

private def box30325_14_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram16_run0 0 0 6 10 (-48458787627498) true).map Grid.toRows)
private def box30325_14_gram16_right : Option (Grid 12) := box30325_14_gram16_rightRows.map Grid.ofRows
private theorem box30325_14_gram16_right_eq : splitChild? row30325Orientation.signs box30325_14_gram16_run0 0 0 6 10 (-48458787627498) true = box30325_14_gram16_right := by decide +kernel

private def box30325_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram16_left.bind (run row30325Orientation.signs 3 0xb6a8a8b6a896))).map Grid.toRows)
private def box30325_14_gram17_run0 : Option (Grid 12) := box30325_14_gram17_run0Rows.map Grid.ofRows
private theorem box30325_14_gram17_run0_eq : (box30325_14_gram16_left.bind (run row30325Orientation.signs 3 0xb6a8a8b6a896)) = box30325_14_gram17_run0 := by decide +kernel

private theorem box30325_14_gram17_run : box30325_14_gram16_left.bind (run row30325Orientation.signs 3 0xb6a8a8b6a896) = box30325_14_gram17_run0 :=
  box30325_14_gram17_run0_eq

def box30325_14_gram17 : Tree 12 := .close 3 0xb6a8a8b6a896
private theorem box30325_14_gram17_checked : box30325_14_gram17.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram16_left = true :=
  Tree.checkToFrom_close_eq box30325_14_gram17_run (by decide +kernel)

private def box30325_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram16_right.bind (run row30325Orientation.signs 32 0xa84242b14271213074baa4b942b9b4a974a931b7a48672b57163a49264826152312076ba65ba42b921b965a7a8b692b682b697a6b3a6b2a692a632a6a896a376))).map Grid.toRows)
private def box30325_14_gram18_run0 : Option (Grid 12) := box30325_14_gram18_run0Rows.map Grid.ofRows
private theorem box30325_14_gram18_run0_eq : (box30325_14_gram16_right.bind (run row30325Orientation.signs 32 0xa84242b14271213074baa4b942b9b4a974a931b7a48672b57163a49264826152312076ba65ba42b921b965a7a8b692b682b697a6b3a6b2a692a632a6a896a376)) = box30325_14_gram18_run0 := by decide +kernel

private theorem box30325_14_gram18_run : box30325_14_gram16_right.bind (run row30325Orientation.signs 32 0xa84242b14271213074baa4b942b9b4a974a931b7a48672b57163a49264826152312076ba65ba42b921b965a7a8b692b682b697a6b3a6b2a692a632a6a896a376) = box30325_14_gram18_run0 :=
  box30325_14_gram18_run0_eq

def box30325_14_gram18 : Tree 12 := .close 32 0xa84242b14271213074baa4b942b9b4a974a931b7a48672b57163a49264826152312076ba65ba42b921b965a7a8b692b682b697a6b3a6b2a692a632a6a896a376
private theorem box30325_14_gram18_checked : box30325_14_gram18.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram16_right = true :=
  Tree.checkToFrom_close_eq box30325_14_gram18_run (by decide +kernel)

def box30325_14_gram16 : Tree 12 := .split 17 0x97b198a64296a2b571a591b491849862815275ba21baa8b682b6b2a6a8b5a1b5b2a5 6 10 (-48458787627498) box30325_14_gram17 box30325_14_gram18
private theorem box30325_14_gram16_checked : box30325_14_gram16.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram15_left = true :=
  Tree.checkToFrom_split_eq box30325_14_gram16_run box30325_14_gram16_left_eq box30325_14_gram16_right_eq box30325_14_gram17_checked box30325_14_gram18_checked

private def box30325_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram15_right.bind (run row30325Orientation.signs 2 0x71a575ba))).map Grid.toRows)
private def box30325_14_gram19_run0 : Option (Grid 12) := box30325_14_gram19_run0Rows.map Grid.ofRows
private theorem box30325_14_gram19_run0_eq : (box30325_14_gram15_right.bind (run row30325Orientation.signs 2 0x71a575ba)) = box30325_14_gram19_run0 := by decide +kernel

private theorem box30325_14_gram19_run : box30325_14_gram15_right.bind (run row30325Orientation.signs 2 0x71a575ba) = box30325_14_gram19_run0 :=
  box30325_14_gram19_run0_eq

private def box30325_14_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram19_run0 0 0 6 10 (-48458787627498) false).map Grid.toRows)
private def box30325_14_gram19_left : Option (Grid 12) := box30325_14_gram19_leftRows.map Grid.ofRows
private theorem box30325_14_gram19_left_eq : splitChild? row30325Orientation.signs box30325_14_gram19_run0 0 0 6 10 (-48458787627498) false = box30325_14_gram19_left := by decide +kernel

private def box30325_14_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram19_run0 0 0 6 10 (-48458787627498) true).map Grid.toRows)
private def box30325_14_gram19_right : Option (Grid 12) := box30325_14_gram19_rightRows.map Grid.ofRows
private theorem box30325_14_gram19_right_eq : splitChild? row30325Orientation.signs box30325_14_gram19_run0 0 0 6 10 (-48458787627498) true = box30325_14_gram19_right := by decide +kernel

private def box30325_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram19_left.bind (run row30325Orientation.signs 30 0x82b6b2a6b296a2b5b2a692a6b296a2b5b2a692a6b296a2b5b2a692a6b296a2b5b2a692a6b296a2b5b2a692a6a2b5b296b3a797a6b2a692a672a6a376))).map Grid.toRows)
private def box30325_14_gram20_run0 : Option (Grid 12) := box30325_14_gram20_run0Rows.map Grid.ofRows
private theorem box30325_14_gram20_run0_eq : (box30325_14_gram19_left.bind (run row30325Orientation.signs 30 0x82b6b2a6b296a2b5b2a692a6b296a2b5b2a692a6b296a2b5b2a692a6b296a2b5b2a692a6b296a2b5b2a692a6a2b5b296b3a797a6b2a692a672a6a376)) = box30325_14_gram20_run0 := by decide +kernel

private theorem box30325_14_gram20_run : box30325_14_gram19_left.bind (run row30325Orientation.signs 30 0x82b6b2a6b296a2b5b2a692a6b296a2b5b2a692a6b296a2b5b2a692a6b296a2b5b2a692a6b296a2b5b2a692a6a2b5b296b3a797a6b2a692a672a6a376) = box30325_14_gram20_run0 :=
  box30325_14_gram20_run0_eq

private def box30325_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram20_run0 0 0 10 11 (109985226354600) false).map Grid.toRows)
private def box30325_14_gram20_left : Option (Grid 12) := box30325_14_gram20_leftRows.map Grid.ofRows
private theorem box30325_14_gram20_left_eq : splitChild? row30325Orientation.signs box30325_14_gram20_run0 0 0 10 11 (109985226354600) false = box30325_14_gram20_left := by decide +kernel

private def box30325_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram20_run0 0 0 10 11 (109985226354600) true).map Grid.toRows)
private def box30325_14_gram20_right : Option (Grid 12) := box30325_14_gram20_rightRows.map Grid.ofRows
private theorem box30325_14_gram20_right_eq : splitChild? row30325Orientation.signs box30325_14_gram20_run0 0 0 10 11 (109985226354600) true = box30325_14_gram20_right := by decide +kernel

private def box30325_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram20_left.bind (run row30325Orientation.signs 32 0x312031b9b3a832a8a3b7219782b697a6b3a693a6b2a692a6a896b986a3769376a2b572b591b49184716398a26152312076ba21ba63b865a8b3a8b2a832a8a3b7a8b682b6b3a6b2a6a896a8629862))).map Grid.toRows)
private def box30325_14_gram21_run0 : Option (Grid 12) := box30325_14_gram21_run0Rows.map Grid.ofRows
private theorem box30325_14_gram21_run0_eq : (box30325_14_gram20_left.bind (run row30325Orientation.signs 32 0x312031b9b3a832a8a3b7219782b697a6b3a693a6b2a692a6a896b986a3769376a2b572b591b49184716398a26152312076ba21ba63b865a8b3a8b2a832a8a3b7a8b682b6b3a6b2a6a896a8629862)) = box30325_14_gram21_run0 := by decide +kernel

private def box30325_14_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram21_run0.bind (run row30325Orientation.signs 7 0x312031b9b3a832a8a3b7219782b6))).map Grid.toRows)
private def box30325_14_gram21_run32 : Option (Grid 12) := box30325_14_gram21_run32Rows.map Grid.ofRows
private theorem box30325_14_gram21_run32_eq : (box30325_14_gram21_run0.bind (run row30325Orientation.signs 7 0x312031b9b3a832a8a3b7219782b6)) = box30325_14_gram21_run32 := by decide +kernel

private theorem box30325_14_gram21_run : box30325_14_gram20_left.bind (run row30325Orientation.signs 39 0x312031b9b3a832a8a3b7219782b697a6b3a693a6b2a692a6a896b986a3769376a2b572b591b49184716398a26152312076ba21ba63b865a8b3a8b2a832a8a3b7a8b682b6b3a6b2a6a896a8629862) = box30325_14_gram21_run32 :=
  run_from_eq row30325Orientation.signs 32 7 0x312031b9b3a832a8a3b7219782b697a6b3a693a6b2a692a6a896b986a3769376a2b572b591b49184716398a26152312076ba21ba63b865a8b3a8b2a832a8a3b7a8b682b6b3a6b2a6a896a8629862 box30325_14_gram21_run0_eq (box30325_14_gram21_run32_eq)

def box30325_14_gram21 : Tree 12 := .close 39 0x312031b9b3a832a8a3b7219782b697a6b3a693a6b2a692a6a896b986a3769376a2b572b591b49184716398a26152312076ba21ba63b865a8b3a8b2a832a8a3b7a8b682b6b3a6b2a6a896a8629862
private theorem box30325_14_gram21_checked : box30325_14_gram21.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram20_left = true :=
  Tree.checkToFrom_close_eq box30325_14_gram21_run (by decide +kernel)

private def box30325_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram20_right.bind (run row30325Orientation.signs 32 0x63717631312071b931b961a9b3a863a832a8a3b7219782b697a6b3a693a6b2a692a6a8969376a2b572b571a591b4918498a2615276ba75ba65ba21ba63a8a3b7b3a7a8b6b3a6b2a6a896a2b56582a8629862))).map Grid.toRows)
private def box30325_14_gram22_run0 : Option (Grid 12) := box30325_14_gram22_run0Rows.map Grid.ofRows
private theorem box30325_14_gram22_run0_eq : (box30325_14_gram20_right.bind (run row30325Orientation.signs 32 0x63717631312071b931b961a9b3a863a832a8a3b7219782b697a6b3a693a6b2a692a6a8969376a2b572b571a591b4918498a2615276ba75ba65ba21ba63a8a3b7b3a7a8b6b3a6b2a6a896a2b56582a8629862)) = box30325_14_gram22_run0 := by decide +kernel

private def box30325_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram22_run0.bind (run row30325Orientation.signs 9 0x63717631312071b931b961a9b3a863a832a8))).map Grid.toRows)
private def box30325_14_gram22_run32 : Option (Grid 12) := box30325_14_gram22_run32Rows.map Grid.ofRows
private theorem box30325_14_gram22_run32_eq : (box30325_14_gram22_run0.bind (run row30325Orientation.signs 9 0x63717631312071b931b961a9b3a863a832a8)) = box30325_14_gram22_run32 := by decide +kernel

private theorem box30325_14_gram22_run : box30325_14_gram20_right.bind (run row30325Orientation.signs 41 0x63717631312071b931b961a9b3a863a832a8a3b7219782b697a6b3a693a6b2a692a6a8969376a2b572b571a591b4918498a2615276ba75ba65ba21ba63a8a3b7b3a7a8b6b3a6b2a6a896a2b56582a8629862) = box30325_14_gram22_run32 :=
  run_from_eq row30325Orientation.signs 32 9 0x63717631312071b931b961a9b3a863a832a8a3b7219782b697a6b3a693a6b2a692a6a8969376a2b572b571a591b4918498a2615276ba75ba65ba21ba63a8a3b7b3a7a8b6b3a6b2a6a896a2b56582a8629862 box30325_14_gram22_run0_eq (box30325_14_gram22_run32_eq)

def box30325_14_gram22 : Tree 12 := .close 41 0x63717631312071b931b961a9b3a863a832a8a3b7219782b697a6b3a693a6b2a692a6a8969376a2b572b571a591b4918498a2615276ba75ba65ba21ba63a8a3b7b3a7a8b6b3a6b2a6a896a2b56582a8629862
private theorem box30325_14_gram22_checked : box30325_14_gram22.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box30325_14_gram22_run (by decide +kernel)

def box30325_14_gram20 : Tree 12 := .split 30 0x82b6b2a6b296a2b5b2a692a6b296a2b5b2a692a6b296a2b5b2a692a6b296a2b5b2a692a6b296a2b5b2a692a6a2b5b296b3a797a6b2a692a672a6a376 10 11 (109985226354600) box30325_14_gram21 box30325_14_gram22
private theorem box30325_14_gram20_checked : box30325_14_gram20.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram19_left = true :=
  Tree.checkToFrom_split_eq box30325_14_gram20_run box30325_14_gram20_left_eq box30325_14_gram20_right_eq box30325_14_gram21_checked box30325_14_gram22_checked

private def box30325_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram19_right.bind (run row30325Orientation.signs 32 0x632121303120321061a9a1b721b63176b1a571a5a19591b4615265325391b29192712130321021b961a9a1b731b795a6b1a571a5a16371636152312065ba21b961a993a632a672b591b4918465a39862815276ba21baa3b753b782b697a6b3a6b2a692a672a6a376))).map Grid.toRows)
private def box30325_14_gram23_run0 : Option (Grid 12) := box30325_14_gram23_run0Rows.map Grid.ofRows
private theorem box30325_14_gram23_run0_eq : (box30325_14_gram19_right.bind (run row30325Orientation.signs 32 0x632121303120321061a9a1b721b63176b1a571a5a19591b4615265325391b29192712130321021b961a9a1b731b795a6b1a571a5a16371636152312065ba21b961a993a632a672b591b4918465a39862815276ba21baa3b753b782b697a6b3a6b2a692a672a6a376)) = box30325_14_gram23_run0 := by decide +kernel

private def box30325_14_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram23_run0.bind (run row30325Orientation.signs 20 0x632121303120321061a9a1b721b63176b1a571a5a19591b4615265325391b29192712130321021b9))).map Grid.toRows)
private def box30325_14_gram23_run32 : Option (Grid 12) := box30325_14_gram23_run32Rows.map Grid.ofRows
private theorem box30325_14_gram23_run32_eq : (box30325_14_gram23_run0.bind (run row30325Orientation.signs 20 0x632121303120321061a9a1b721b63176b1a571a5a19591b4615265325391b29192712130321021b9)) = box30325_14_gram23_run32 := by decide +kernel

private theorem box30325_14_gram23_run : box30325_14_gram19_right.bind (run row30325Orientation.signs 52 0x632121303120321061a9a1b721b63176b1a571a5a19591b4615265325391b29192712130321021b961a9a1b731b795a6b1a571a5a16371636152312065ba21b961a993a632a672b591b4918465a39862815276ba21baa3b753b782b697a6b3a6b2a692a672a6a376) = box30325_14_gram23_run32 :=
  run_from_eq row30325Orientation.signs 32 20 0x632121303120321061a9a1b721b63176b1a571a5a19591b4615265325391b29192712130321021b961a9a1b731b795a6b1a571a5a16371636152312065ba21b961a993a632a672b591b4918465a39862815276ba21baa3b753b782b697a6b3a6b2a692a672a6a376 box30325_14_gram23_run0_eq (box30325_14_gram23_run32_eq)

def box30325_14_gram23 : Tree 12 := .close 52 0x632121303120321061a9a1b721b63176b1a571a5a19591b4615265325391b29192712130321021b961a9a1b731b795a6b1a571a5a16371636152312065ba21b961a993a632a672b591b4918465a39862815276ba21baa3b753b782b697a6b3a6b2a692a672a6a376
private theorem box30325_14_gram23_checked : box30325_14_gram23.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram19_right = true :=
  Tree.checkToFrom_close_eq box30325_14_gram23_run (by decide +kernel)

def box30325_14_gram19 : Tree 12 := .split 2 0x71a575ba 6 10 (-48458787627498) box30325_14_gram20 box30325_14_gram23
private theorem box30325_14_gram19_checked : box30325_14_gram19.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram15_right = true :=
  Tree.checkToFrom_split_eq box30325_14_gram19_run box30325_14_gram19_left_eq box30325_14_gram19_right_eq box30325_14_gram20_checked box30325_14_gram23_checked

def box30325_14_gram15 : Tree 12 := .split 0 0x0 10 11 (98946982422611) box30325_14_gram16 box30325_14_gram19
private theorem box30325_14_gram15_checked : box30325_14_gram15.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box30325_14_gram15_run box30325_14_gram15_left_eq box30325_14_gram15_right_eq box30325_14_gram16_checked box30325_14_gram19_checked

def box30325_14_gram7 : Tree 12 := .split 2 0x53b775ba 6 10 (-68139212996285) box30325_14_gram8 box30325_14_gram15
private theorem box30325_14_gram7_checked : box30325_14_gram7.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box30325_14_gram7_run box30325_14_gram7_left_eq box30325_14_gram7_right_eq box30325_14_gram8_checked box30325_14_gram15_checked

def box30325_14_gram3 : Tree 12 := .split 1 0x92a6 10 11 (76870494558632) box30325_14_gram4 box30325_14_gram7
private theorem box30325_14_gram3_checked : box30325_14_gram3.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box30325_14_gram3_run box30325_14_gram3_left_eq box30325_14_gram3_right_eq box30325_14_gram4_checked box30325_14_gram7_checked

def box30325_14_gram1 : Tree 12 := .split 1 0xa1b5 6 10 (-107500063733859) box30325_14_gram2 box30325_14_gram3
private theorem box30325_14_gram1_checked : box30325_14_gram1.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box30325_14_gram1_run box30325_14_gram1_left_eq box30325_14_gram1_right_eq box30325_14_gram2_checked box30325_14_gram3_checked

private def box30325_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram0_right.bind (run row30325Orientation.signs 2 0xa6b9b3a7))).map Grid.toRows)
private def box30325_14_gram24_run0 : Option (Grid 12) := box30325_14_gram24_run0Rows.map Grid.ofRows
private theorem box30325_14_gram24_run0_eq : (box30325_14_gram0_right.bind (run row30325Orientation.signs 2 0xa6b9b3a7)) = box30325_14_gram24_run0 := by decide +kernel

private theorem box30325_14_gram24_run : box30325_14_gram0_right.bind (run row30325Orientation.signs 2 0xa6b9b3a7) = box30325_14_gram24_run0 :=
  box30325_14_gram24_run0_eq

private def box30325_14_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram24_run0 0 0 6 10 (-77086009420960) false).map Grid.toRows)
private def box30325_14_gram24_left : Option (Grid 12) := box30325_14_gram24_leftRows.map Grid.ofRows
private theorem box30325_14_gram24_left_eq : splitChild? row30325Orientation.signs box30325_14_gram24_run0 0 0 6 10 (-77086009420960) false = box30325_14_gram24_left := by decide +kernel

private def box30325_14_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram24_run0 0 0 6 10 (-77086009420960) true).map Grid.toRows)
private def box30325_14_gram24_right : Option (Grid 12) := box30325_14_gram24_rightRows.map Grid.ofRows
private theorem box30325_14_gram24_right_eq : splitChild? row30325Orientation.signs box30325_14_gram24_run0 0 0 6 10 (-77086009420960) true = box30325_14_gram24_right := by decide +kernel

private def box30325_14_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram24_left.bind (run row30325Orientation.signs 32 0x312021b932a8a3b7a8b692a6b9863176a6b5a2b59184718398a287a2ba62a86281526152b391312071b931b921b961a9b3a8a8b693a692a6b9869376a6b5a2b5a1b571a591b4918498a297a2ba62a86285b692a672a6a6b5a2b572b5a1b565b2658275baa3b7a8b682b675a6b2a6ba86a862))).map Grid.toRows)
private def box30325_14_gram25_run0 : Option (Grid 12) := box30325_14_gram25_run0Rows.map Grid.ofRows
private theorem box30325_14_gram25_run0_eq : (box30325_14_gram24_left.bind (run row30325Orientation.signs 32 0x312021b932a8a3b7a8b692a6b9863176a6b5a2b59184718398a287a2ba62a86281526152b391312071b931b921b961a9b3a8a8b693a692a6b9869376a6b5a2b5a1b571a591b4918498a297a2ba62a86285b692a672a6a6b5a2b572b5a1b565b2658275baa3b7a8b682b675a6b2a6ba86a862)) = box30325_14_gram25_run0 := by decide +kernel

private def box30325_14_gram25_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram25_run0.bind (run row30325Orientation.signs 25 0x312021b932a8a3b7a8b692a6b9863176a6b5a2b59184718398a287a2ba62a86281526152b391312071b931b921b961a9b3a8))).map Grid.toRows)
private def box30325_14_gram25_run32 : Option (Grid 12) := box30325_14_gram25_run32Rows.map Grid.ofRows
private theorem box30325_14_gram25_run32_eq : (box30325_14_gram25_run0.bind (run row30325Orientation.signs 25 0x312021b932a8a3b7a8b692a6b9863176a6b5a2b59184718398a287a2ba62a86281526152b391312071b931b921b961a9b3a8)) = box30325_14_gram25_run32 := by decide +kernel

private theorem box30325_14_gram25_run : box30325_14_gram24_left.bind (run row30325Orientation.signs 57 0x312021b932a8a3b7a8b692a6b9863176a6b5a2b59184718398a287a2ba62a86281526152b391312071b931b921b961a9b3a8a8b693a692a6b9869376a6b5a2b5a1b571a591b4918498a297a2ba62a86285b692a672a6a6b5a2b572b5a1b565b2658275baa3b7a8b682b675a6b2a6ba86a862) = box30325_14_gram25_run32 :=
  run_from_eq row30325Orientation.signs 32 25 0x312021b932a8a3b7a8b692a6b9863176a6b5a2b59184718398a287a2ba62a86281526152b391312071b931b921b961a9b3a8a8b693a692a6b9869376a6b5a2b5a1b571a591b4918498a297a2ba62a86285b692a672a6a6b5a2b572b5a1b565b2658275baa3b7a8b682b675a6b2a6ba86a862 box30325_14_gram25_run0_eq (box30325_14_gram25_run32_eq)

def box30325_14_gram25 : Tree 12 := .close 57 0x312021b932a8a3b7a8b692a6b9863176a6b5a2b59184718398a287a2ba62a86281526152b391312071b931b921b961a9b3a8a8b693a692a6b9869376a6b5a2b5a1b571a591b4918498a297a2ba62a86285b692a672a6a6b5a2b572b5a1b565b2658275baa3b7a8b682b675a6b2a6ba86a862
private theorem box30325_14_gram25_checked : box30325_14_gram25.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram24_left = true :=
  Tree.checkToFrom_close_eq box30325_14_gram25_run (by decide +kernel)

private theorem box30325_14_gram26_run : box30325_14_gram24_right.bind (run row30325Orientation.signs 0 0x0) = box30325_14_gram24_right :=
  run_from_zero row30325Orientation.signs 0 box30325_14_gram24_right

private def box30325_14_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram24_right 0 0 10 11 (165176446014548) false).map Grid.toRows)
private def box30325_14_gram26_left : Option (Grid 12) := box30325_14_gram26_leftRows.map Grid.ofRows
private theorem box30325_14_gram26_left_eq : splitChild? row30325Orientation.signs box30325_14_gram24_right 0 0 10 11 (165176446014548) false = box30325_14_gram26_left := by decide +kernel

private def box30325_14_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram24_right 0 0 10 11 (165176446014548) true).map Grid.toRows)
private def box30325_14_gram26_right : Option (Grid 12) := box30325_14_gram26_rightRows.map Grid.ofRows
private theorem box30325_14_gram26_right_eq : splitChild? row30325Orientation.signs box30325_14_gram24_right 0 0 10 11 (165176446014548) true = box30325_14_gram26_right := by decide +kernel

private theorem box30325_14_gram27_run : box30325_14_gram26_left.bind (run row30325Orientation.signs 0 0x0) = box30325_14_gram26_left :=
  run_from_zero row30325Orientation.signs 0 box30325_14_gram26_left

private def box30325_14_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram26_left 0 0 6 10 (-52932185839835) false).map Grid.toRows)
private def box30325_14_gram27_left : Option (Grid 12) := box30325_14_gram27_leftRows.map Grid.ofRows
private theorem box30325_14_gram27_left_eq : splitChild? row30325Orientation.signs box30325_14_gram26_left 0 0 6 10 (-52932185839835) false = box30325_14_gram27_left := by decide +kernel

private def box30325_14_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram26_left 0 0 6 10 (-52932185839835) true).map Grid.toRows)
private def box30325_14_gram27_right : Option (Grid 12) := box30325_14_gram27_rightRows.map Grid.ofRows
private theorem box30325_14_gram27_right_eq : splitChild? row30325Orientation.signs box30325_14_gram26_left 0 0 6 10 (-52932185839835) true = box30325_14_gram27_right := by decide +kernel

private def box30325_14_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram27_left.bind (run row30325Orientation.signs 6 0x9376a2b597a6b2a6a376a862))).map Grid.toRows)
private def box30325_14_gram28_run0 : Option (Grid 12) := box30325_14_gram28_run0Rows.map Grid.ofRows
private theorem box30325_14_gram28_run0_eq : (box30325_14_gram27_left.bind (run row30325Orientation.signs 6 0x9376a2b597a6b2a6a376a862)) = box30325_14_gram28_run0 := by decide +kernel

private theorem box30325_14_gram28_run : box30325_14_gram27_left.bind (run row30325Orientation.signs 6 0x9376a2b597a6b2a6a376a862) = box30325_14_gram28_run0 :=
  box30325_14_gram28_run0_eq

private def box30325_14_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram28_run0 0 0 10 11 (143099958150569) false).map Grid.toRows)
private def box30325_14_gram28_left : Option (Grid 12) := box30325_14_gram28_leftRows.map Grid.ofRows
private theorem box30325_14_gram28_left_eq : splitChild? row30325Orientation.signs box30325_14_gram28_run0 0 0 10 11 (143099958150569) false = box30325_14_gram28_left := by decide +kernel

private def box30325_14_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram28_run0 0 0 10 11 (143099958150569) true).map Grid.toRows)
private def box30325_14_gram28_right : Option (Grid 12) := box30325_14_gram28_rightRows.map Grid.ofRows
private theorem box30325_14_gram28_right_eq : splitChild? row30325Orientation.signs box30325_14_gram28_run0 0 0 10 11 (143099958150569) true = box30325_14_gram28_right := by decide +kernel

private def box30325_14_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram28_left.bind (run row30325Orientation.signs 3 0x71a575baa1b5))).map Grid.toRows)
private def box30325_14_gram29_run0 : Option (Grid 12) := box30325_14_gram29_run0Rows.map Grid.ofRows
private theorem box30325_14_gram29_run0_eq : (box30325_14_gram28_left.bind (run row30325Orientation.signs 3 0x71a575baa1b5)) = box30325_14_gram29_run0 := by decide +kernel

private theorem box30325_14_gram29_run : box30325_14_gram28_left.bind (run row30325Orientation.signs 3 0x71a575baa1b5) = box30325_14_gram29_run0 :=
  box30325_14_gram29_run0_eq

private def box30325_14_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram29_run0 0 0 6 10 (-65009097630398) false).map Grid.toRows)
private def box30325_14_gram29_left : Option (Grid 12) := box30325_14_gram29_leftRows.map Grid.ofRows
private theorem box30325_14_gram29_left_eq : splitChild? row30325Orientation.signs box30325_14_gram29_run0 0 0 6 10 (-65009097630398) false = box30325_14_gram29_left := by decide +kernel

private def box30325_14_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram29_run0 0 0 6 10 (-65009097630398) true).map Grid.toRows)
private def box30325_14_gram29_right : Option (Grid 12) := box30325_14_gram29_rightRows.map Grid.ofRows
private theorem box30325_14_gram29_right_eq : splitChild? row30325Orientation.signs box30325_14_gram29_run0 0 0 6 10 (-65009097630398) true = box30325_14_gram29_right := by decide +kernel

private def box30325_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram29_left.bind (run row30325Orientation.signs 19 0x716361527130312071b921b961a932a8a896a2b591b491847063986265ba97a6b2a692a6a376))).map Grid.toRows)
private def box30325_14_gram30_run0 : Option (Grid 12) := box30325_14_gram30_run0Rows.map Grid.ofRows
private theorem box30325_14_gram30_run0_eq : (box30325_14_gram29_left.bind (run row30325Orientation.signs 19 0x716361527130312071b921b961a932a8a896a2b591b491847063986265ba97a6b2a692a6a376)) = box30325_14_gram30_run0 := by decide +kernel

private theorem box30325_14_gram30_run : box30325_14_gram29_left.bind (run row30325Orientation.signs 19 0x716361527130312071b921b961a932a8a896a2b591b491847063986265ba97a6b2a692a6a376) = box30325_14_gram30_run0 :=
  box30325_14_gram30_run0_eq

def box30325_14_gram30 : Tree 12 := .close 19 0x716361527130312071b921b961a932a8a896a2b591b491847063986265ba97a6b2a692a6a376
private theorem box30325_14_gram30_checked : box30325_14_gram30.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram29_left = true :=
  Tree.checkToFrom_close_eq box30325_14_gram30_run (by decide +kernel)

private def box30325_14_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram29_right.bind (run row30325Orientation.signs 17 0x3192913293b1932121303120321031b921b993a691b4918493a2986292a632a6a376))).map Grid.toRows)
private def box30325_14_gram31_run0 : Option (Grid 12) := box30325_14_gram31_run0Rows.map Grid.ofRows
private theorem box30325_14_gram31_run0_eq : (box30325_14_gram29_right.bind (run row30325Orientation.signs 17 0x3192913293b1932121303120321031b921b993a691b4918493a2986292a632a6a376)) = box30325_14_gram31_run0 := by decide +kernel

private theorem box30325_14_gram31_run : box30325_14_gram29_right.bind (run row30325Orientation.signs 17 0x3192913293b1932121303120321031b921b993a691b4918493a2986292a632a6a376) = box30325_14_gram31_run0 :=
  box30325_14_gram31_run0_eq

def box30325_14_gram31 : Tree 12 := .close 17 0x3192913293b1932121303120321031b921b993a691b4918493a2986292a632a6a376
private theorem box30325_14_gram31_checked : box30325_14_gram31.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram29_right = true :=
  Tree.checkToFrom_close_eq box30325_14_gram31_run (by decide +kernel)

def box30325_14_gram29 : Tree 12 := .split 3 0x71a575baa1b5 6 10 (-65009097630398) box30325_14_gram30 box30325_14_gram31
private theorem box30325_14_gram29_checked : box30325_14_gram29.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram28_left = true :=
  Tree.checkToFrom_split_eq box30325_14_gram29_run box30325_14_gram29_left_eq box30325_14_gram29_right_eq box30325_14_gram30_checked box30325_14_gram31_checked

private def box30325_14_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram28_right.bind (run row30325Orientation.signs 23 0x312031b921b932a8a8b791b4938487a293a24382986242b942b832a8b3a7a8b698b682b6b9a6b2a692a672a6a2b5))).map Grid.toRows)
private def box30325_14_gram32_run0 : Option (Grid 12) := box30325_14_gram32_run0Rows.map Grid.ofRows
private theorem box30325_14_gram32_run0_eq : (box30325_14_gram28_right.bind (run row30325Orientation.signs 23 0x312031b921b932a8a8b791b4938487a293a24382986242b942b832a8b3a7a8b698b682b6b9a6b2a692a672a6a2b5)) = box30325_14_gram32_run0 := by decide +kernel

private theorem box30325_14_gram32_run : box30325_14_gram28_right.bind (run row30325Orientation.signs 23 0x312031b921b932a8a8b791b4938487a293a24382986242b942b832a8b3a7a8b698b682b6b9a6b2a692a672a6a2b5) = box30325_14_gram32_run0 :=
  box30325_14_gram32_run0_eq

def box30325_14_gram32 : Tree 12 := .close 23 0x312031b921b932a8a8b791b4938487a293a24382986242b942b832a8b3a7a8b698b682b6b9a6b2a692a672a6a2b5
private theorem box30325_14_gram32_checked : box30325_14_gram32.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram28_right = true :=
  Tree.checkToFrom_close_eq box30325_14_gram32_run (by decide +kernel)

def box30325_14_gram28 : Tree 12 := .split 6 0x9376a2b597a6b2a6a376a862 10 11 (143099958150569) box30325_14_gram29 box30325_14_gram32
private theorem box30325_14_gram28_checked : box30325_14_gram28.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram27_left = true :=
  Tree.checkToFrom_split_eq box30325_14_gram28_run box30325_14_gram28_left_eq box30325_14_gram28_right_eq box30325_14_gram29_checked box30325_14_gram32_checked

private def box30325_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram27_right.bind (run row30325Orientation.signs 6 0x3260603232a6a2b5b2a6a376))).map Grid.toRows)
private def box30325_14_gram33_run0 : Option (Grid 12) := box30325_14_gram33_run0Rows.map Grid.ofRows
private theorem box30325_14_gram33_run0_eq : (box30325_14_gram27_right.bind (run row30325Orientation.signs 6 0x3260603232a6a2b5b2a6a376)) = box30325_14_gram33_run0 := by decide +kernel

private theorem box30325_14_gram33_run : box30325_14_gram27_right.bind (run row30325Orientation.signs 6 0x3260603232a6a2b5b2a6a376) = box30325_14_gram33_run0 :=
  box30325_14_gram33_run0_eq

private def box30325_14_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram33_run0 0 0 10 11 (143099958150569) false).map Grid.toRows)
private def box30325_14_gram33_left : Option (Grid 12) := box30325_14_gram33_leftRows.map Grid.ofRows
private theorem box30325_14_gram33_left_eq : splitChild? row30325Orientation.signs box30325_14_gram33_run0 0 0 10 11 (143099958150569) false = box30325_14_gram33_left := by decide +kernel

private def box30325_14_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram33_run0 0 0 10 11 (143099958150569) true).map Grid.toRows)
private def box30325_14_gram33_right : Option (Grid 12) := box30325_14_gram33_rightRows.map Grid.ofRows
private theorem box30325_14_gram33_right_eq : splitChild? row30325Orientation.signs box30325_14_gram33_run0 0 0 10 11 (143099958150569) true = box30325_14_gram33_right := by decide +kernel

private def box30325_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram33_left.bind (run row30325Orientation.signs 3 0x75baa8b7a1b5))).map Grid.toRows)
private def box30325_14_gram34_run0 : Option (Grid 12) := box30325_14_gram34_run0Rows.map Grid.ofRows
private theorem box30325_14_gram34_run0_eq : (box30325_14_gram33_left.bind (run row30325Orientation.signs 3 0x75baa8b7a1b5)) = box30325_14_gram34_run0 := by decide +kernel

private theorem box30325_14_gram34_run : box30325_14_gram33_left.bind (run row30325Orientation.signs 3 0x75baa8b7a1b5) = box30325_14_gram34_run0 :=
  box30325_14_gram34_run0_eq

private def box30325_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram34_run0 0 0 6 10 (-40855274049273) false).map Grid.toRows)
private def box30325_14_gram34_left : Option (Grid 12) := box30325_14_gram34_leftRows.map Grid.ofRows
private theorem box30325_14_gram34_left_eq : splitChild? row30325Orientation.signs box30325_14_gram34_run0 0 0 6 10 (-40855274049273) false = box30325_14_gram34_left := by decide +kernel

private def box30325_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram34_run0 0 0 6 10 (-40855274049273) true).map Grid.toRows)
private def box30325_14_gram34_right : Option (Grid 12) := box30325_14_gram34_rightRows.map Grid.ofRows
private theorem box30325_14_gram34_right_eq : splitChild? row30325Orientation.signs box30325_14_gram34_run0 0 0 6 10 (-40855274049273) true = box30325_14_gram34_right := by decide +kernel

private def box30325_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram34_left.bind (run row30325Orientation.signs 4 0xa2b593a6b2a692a6))).map Grid.toRows)
private def box30325_14_gram35_run0 : Option (Grid 12) := box30325_14_gram35_run0Rows.map Grid.ofRows
private theorem box30325_14_gram35_run0_eq : (box30325_14_gram34_left.bind (run row30325Orientation.signs 4 0xa2b593a6b2a692a6)) = box30325_14_gram35_run0 := by decide +kernel

private theorem box30325_14_gram35_run : box30325_14_gram34_left.bind (run row30325Orientation.signs 4 0xa2b593a6b2a692a6) = box30325_14_gram35_run0 :=
  box30325_14_gram35_run0_eq

private def box30325_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram35_run0 0 0 10 11 (132061714218579) false).map Grid.toRows)
private def box30325_14_gram35_left : Option (Grid 12) := box30325_14_gram35_leftRows.map Grid.ofRows
private theorem box30325_14_gram35_left_eq : splitChild? row30325Orientation.signs box30325_14_gram35_run0 0 0 10 11 (132061714218579) false = box30325_14_gram35_left := by decide +kernel

private def box30325_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram35_run0 0 0 10 11 (132061714218579) true).map Grid.toRows)
private def box30325_14_gram35_right : Option (Grid 12) := box30325_14_gram35_rightRows.map Grid.ofRows
private theorem box30325_14_gram35_right_eq : splitChild? row30325Orientation.signs box30325_14_gram35_run0 0 0 10 11 (132061714218579) true = box30325_14_gram35_right := by decide +kernel

private def box30325_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram35_left.bind (run row30325Orientation.signs 29 0x321031b7219797a632a6a2b572b571a591b49184a163716398a26152312076ba65ba71ba31ba21ba63b865a832a8a3b7a8b682b6b3a6b2a6a1b5))).map Grid.toRows)
private def box30325_14_gram36_run0 : Option (Grid 12) := box30325_14_gram36_run0Rows.map Grid.ofRows
private theorem box30325_14_gram36_run0_eq : (box30325_14_gram35_left.bind (run row30325Orientation.signs 29 0x321031b7219797a632a6a2b572b571a591b49184a163716398a26152312076ba65ba71ba31ba21ba63b865a832a8a3b7a8b682b6b3a6b2a6a1b5)) = box30325_14_gram36_run0 := by decide +kernel

private theorem box30325_14_gram36_run : box30325_14_gram35_left.bind (run row30325Orientation.signs 29 0x321031b7219797a632a6a2b572b571a591b49184a163716398a26152312076ba65ba71ba31ba21ba63b865a832a8a3b7a8b682b6b3a6b2a6a1b5) = box30325_14_gram36_run0 :=
  box30325_14_gram36_run0_eq

def box30325_14_gram36 : Tree 12 := .close 29 0x321031b7219797a632a6a2b572b571a591b49184a163716398a26152312076ba65ba71ba31ba21ba63b865a832a8a3b7a8b682b6b3a6b2a6a1b5
private theorem box30325_14_gram36_checked : box30325_14_gram36.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram35_left = true :=
  Tree.checkToFrom_close_eq box30325_14_gram36_run (by decide +kernel)

private def box30325_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram35_right.bind (run row30325Orientation.signs 18 0x932121303120321031b921b991b4918498a293a2a8b6a8b787a2b3a7a8b672a632a6a2b5))).map Grid.toRows)
private def box30325_14_gram37_run0 : Option (Grid 12) := box30325_14_gram37_run0Rows.map Grid.ofRows
private theorem box30325_14_gram37_run0_eq : (box30325_14_gram35_right.bind (run row30325Orientation.signs 18 0x932121303120321031b921b991b4918498a293a2a8b6a8b787a2b3a7a8b672a632a6a2b5)) = box30325_14_gram37_run0 := by decide +kernel

private theorem box30325_14_gram37_run : box30325_14_gram35_right.bind (run row30325Orientation.signs 18 0x932121303120321031b921b991b4918498a293a2a8b6a8b787a2b3a7a8b672a632a6a2b5) = box30325_14_gram37_run0 :=
  box30325_14_gram37_run0_eq

def box30325_14_gram37 : Tree 12 := .close 18 0x932121303120321031b921b991b4918498a293a2a8b6a8b787a2b3a7a8b672a632a6a2b5
private theorem box30325_14_gram37_checked : box30325_14_gram37.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram35_right = true :=
  Tree.checkToFrom_close_eq box30325_14_gram37_run (by decide +kernel)

def box30325_14_gram35 : Tree 12 := .split 4 0xa2b593a6b2a692a6 10 11 (132061714218579) box30325_14_gram36 box30325_14_gram37
private theorem box30325_14_gram35_checked : box30325_14_gram35.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box30325_14_gram35_run box30325_14_gram35_left_eq box30325_14_gram35_right_eq box30325_14_gram36_checked box30325_14_gram37_checked

private def box30325_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram34_right.bind (run row30325Orientation.signs 32 0xb1a5b1949184a16391b281a261a261522130312021baa1b731b7b3a632a6b1a571a5a163716361527130312065ba21ba63b8a3b7b3a6b2a692a632a6a2b565a370636582603276ba63b8a3b753b7a8b682b6b3a6b2a632a6a376))).map Grid.toRows)
private def box30325_14_gram38_run0 : Option (Grid 12) := box30325_14_gram38_run0Rows.map Grid.ofRows
private theorem box30325_14_gram38_run0_eq : (box30325_14_gram34_right.bind (run row30325Orientation.signs 32 0xb1a5b1949184a16391b281a261a261522130312021baa1b731b7b3a632a6b1a571a5a163716361527130312065ba21ba63b8a3b7b3a6b2a692a632a6a2b565a370636582603276ba63b8a3b753b7a8b682b6b3a6b2a632a6a376)) = box30325_14_gram38_run0 := by decide +kernel

private def box30325_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram38_run0.bind (run row30325Orientation.signs 13 0xb1a5b1949184a16391b281a261a261522130312021baa1b731b7))).map Grid.toRows)
private def box30325_14_gram38_run32 : Option (Grid 12) := box30325_14_gram38_run32Rows.map Grid.ofRows
private theorem box30325_14_gram38_run32_eq : (box30325_14_gram38_run0.bind (run row30325Orientation.signs 13 0xb1a5b1949184a16391b281a261a261522130312021baa1b731b7)) = box30325_14_gram38_run32 := by decide +kernel

private theorem box30325_14_gram38_run : box30325_14_gram34_right.bind (run row30325Orientation.signs 45 0xb1a5b1949184a16391b281a261a261522130312021baa1b731b7b3a632a6b1a571a5a163716361527130312065ba21ba63b8a3b7b3a6b2a692a632a6a2b565a370636582603276ba63b8a3b753b7a8b682b6b3a6b2a632a6a376) = box30325_14_gram38_run32 :=
  run_from_eq row30325Orientation.signs 32 13 0xb1a5b1949184a16391b281a261a261522130312021baa1b731b7b3a632a6b1a571a5a163716361527130312065ba21ba63b8a3b7b3a6b2a692a632a6a2b565a370636582603276ba63b8a3b753b7a8b682b6b3a6b2a632a6a376 box30325_14_gram38_run0_eq (box30325_14_gram38_run32_eq)

def box30325_14_gram38 : Tree 12 := .close 45 0xb1a5b1949184a16391b281a261a261522130312021baa1b731b7b3a632a6b1a571a5a163716361527130312065ba21ba63b8a3b7b3a6b2a692a632a6a2b565a370636582603276ba63b8a3b753b7a8b682b6b3a6b2a632a6a376
private theorem box30325_14_gram38_checked : box30325_14_gram38.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box30325_14_gram38_run (by decide +kernel)

def box30325_14_gram34 : Tree 12 := .split 3 0x75baa8b7a1b5 6 10 (-40855274049273) box30325_14_gram35 box30325_14_gram38
private theorem box30325_14_gram34_checked : box30325_14_gram34.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram33_left = true :=
  Tree.checkToFrom_split_eq box30325_14_gram34_run box30325_14_gram34_left_eq box30325_14_gram34_right_eq box30325_14_gram35_checked box30325_14_gram38_checked

private def box30325_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram33_right.bind (run row30325Orientation.signs 2 0xb3a7a2b5))).map Grid.toRows)
private def box30325_14_gram39_run0 : Option (Grid 12) := box30325_14_gram39_run0Rows.map Grid.ofRows
private theorem box30325_14_gram39_run0_eq : (box30325_14_gram33_right.bind (run row30325Orientation.signs 2 0xb3a7a2b5)) = box30325_14_gram39_run0 := by decide +kernel

private theorem box30325_14_gram39_run : box30325_14_gram33_right.bind (run row30325Orientation.signs 2 0xb3a7a2b5) = box30325_14_gram39_run0 :=
  box30325_14_gram39_run0_eq

private def box30325_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram39_run0 0 0 6 10 (-40855274049273) false).map Grid.toRows)
private def box30325_14_gram39_left : Option (Grid 12) := box30325_14_gram39_leftRows.map Grid.ofRows
private theorem box30325_14_gram39_left_eq : splitChild? row30325Orientation.signs box30325_14_gram39_run0 0 0 6 10 (-40855274049273) false = box30325_14_gram39_left := by decide +kernel

private def box30325_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30325Orientation.signs box30325_14_gram39_run0 0 0 6 10 (-40855274049273) true).map Grid.toRows)
private def box30325_14_gram39_right : Option (Grid 12) := box30325_14_gram39_rightRows.map Grid.ofRows
private theorem box30325_14_gram39_right_eq : splitChild? row30325Orientation.signs box30325_14_gram39_run0 0 0 6 10 (-40855274049273) true = box30325_14_gram39_right := by decide +kernel

private def box30325_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram39_left.bind (run row30325Orientation.signs 15 0x312031b921b932a8a8b791b487a293a2a8b6b9a693a6b2a692a672a6a376))).map Grid.toRows)
private def box30325_14_gram40_run0 : Option (Grid 12) := box30325_14_gram40_run0Rows.map Grid.ofRows
private theorem box30325_14_gram40_run0_eq : (box30325_14_gram39_left.bind (run row30325Orientation.signs 15 0x312031b921b932a8a8b791b487a293a2a8b6b9a693a6b2a692a672a6a376)) = box30325_14_gram40_run0 := by decide +kernel

private theorem box30325_14_gram40_run : box30325_14_gram39_left.bind (run row30325Orientation.signs 15 0x312031b921b932a8a8b791b487a293a2a8b6b9a693a6b2a692a672a6a376) = box30325_14_gram40_run0 :=
  box30325_14_gram40_run0_eq

def box30325_14_gram40 : Tree 12 := .close 15 0x312031b921b932a8a8b791b487a293a2a8b6b9a693a6b2a692a672a6a376
private theorem box30325_14_gram40_checked : box30325_14_gram40.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box30325_14_gram40_run (by decide +kernel)

private def box30325_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram39_right.bind (run row30325Orientation.signs 13 0x932121303120321031b921b991b493a2b9a693a692a632a6a376))).map Grid.toRows)
private def box30325_14_gram41_run0 : Option (Grid 12) := box30325_14_gram41_run0Rows.map Grid.ofRows
private theorem box30325_14_gram41_run0_eq : (box30325_14_gram39_right.bind (run row30325Orientation.signs 13 0x932121303120321031b921b991b493a2b9a693a692a632a6a376)) = box30325_14_gram41_run0 := by decide +kernel

private theorem box30325_14_gram41_run : box30325_14_gram39_right.bind (run row30325Orientation.signs 13 0x932121303120321031b921b991b493a2b9a693a692a632a6a376) = box30325_14_gram41_run0 :=
  box30325_14_gram41_run0_eq

def box30325_14_gram41 : Tree 12 := .close 13 0x932121303120321031b921b991b493a2b9a693a692a632a6a376
private theorem box30325_14_gram41_checked : box30325_14_gram41.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box30325_14_gram41_run (by decide +kernel)

def box30325_14_gram39 : Tree 12 := .split 2 0xb3a7a2b5 6 10 (-40855274049273) box30325_14_gram40 box30325_14_gram41
private theorem box30325_14_gram39_checked : box30325_14_gram39.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram33_right = true :=
  Tree.checkToFrom_split_eq box30325_14_gram39_run box30325_14_gram39_left_eq box30325_14_gram39_right_eq box30325_14_gram40_checked box30325_14_gram41_checked

def box30325_14_gram33 : Tree 12 := .split 6 0x3260603232a6a2b5b2a6a376 10 11 (143099958150569) box30325_14_gram34 box30325_14_gram39
private theorem box30325_14_gram33_checked : box30325_14_gram33.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram27_right = true :=
  Tree.checkToFrom_split_eq box30325_14_gram33_run box30325_14_gram33_left_eq box30325_14_gram33_right_eq box30325_14_gram34_checked box30325_14_gram39_checked

def box30325_14_gram27 : Tree 12 := .split 0 0x0 6 10 (-52932185839835) box30325_14_gram28 box30325_14_gram33
private theorem box30325_14_gram27_checked : box30325_14_gram27.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram26_left = true :=
  Tree.checkToFrom_split_eq box30325_14_gram27_run box30325_14_gram27_left_eq box30325_14_gram27_right_eq box30325_14_gram28_checked box30325_14_gram33_checked

private def box30325_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30325_14_gram26_right.bind (run row30325Orientation.signs 22 0xa321213031203210a1b931b921b932a8b3a793a7a8b6b9a693a6b2a692a6a376a28591b497baa6b9a8b6b9a6))).map Grid.toRows)
private def box30325_14_gram42_run0 : Option (Grid 12) := box30325_14_gram42_run0Rows.map Grid.ofRows
private theorem box30325_14_gram42_run0_eq : (box30325_14_gram26_right.bind (run row30325Orientation.signs 22 0xa321213031203210a1b931b921b932a8b3a793a7a8b6b9a693a6b2a692a6a376a28591b497baa6b9a8b6b9a6)) = box30325_14_gram42_run0 := by decide +kernel

private theorem box30325_14_gram42_run : box30325_14_gram26_right.bind (run row30325Orientation.signs 22 0xa321213031203210a1b931b921b932a8b3a793a7a8b6b9a693a6b2a692a6a376a28591b497baa6b9a8b6b9a6) = box30325_14_gram42_run0 :=
  box30325_14_gram42_run0_eq

def box30325_14_gram42 : Tree 12 := .close 22 0xa321213031203210a1b931b921b932a8b3a793a7a8b6b9a693a6b2a692a6a376a28591b497baa6b9a8b6b9a6
private theorem box30325_14_gram42_checked : box30325_14_gram42.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram26_right = true :=
  Tree.checkToFrom_close_eq box30325_14_gram42_run (by decide +kernel)

def box30325_14_gram26 : Tree 12 := .split 0 0x0 10 11 (165176446014548) box30325_14_gram27 box30325_14_gram42
private theorem box30325_14_gram26_checked : box30325_14_gram26.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram24_right = true :=
  Tree.checkToFrom_split_eq box30325_14_gram26_run box30325_14_gram26_left_eq box30325_14_gram26_right_eq box30325_14_gram27_checked box30325_14_gram42_checked

def box30325_14_gram24 : Tree 12 := .split 2 0xa6b9b3a7 6 10 (-77086009420960) box30325_14_gram25 box30325_14_gram26
private theorem box30325_14_gram24_checked : box30325_14_gram24.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box30325_14_gram24_run box30325_14_gram24_left_eq box30325_14_gram24_right_eq box30325_14_gram25_checked box30325_14_gram26_checked

def box30325_14_gram0 : Tree 12 := .split 7 0x326064b9b37687636582a8626032 10 11 (121023470286590) box30325_14_gram1 box30325_14_gram24
private theorem box30325_14_gram0_checked : box30325_14_gram0.checkToFrom row30325Orientation.signs (fun _ => false) box30325_14_start = true :=
  Tree.checkToFrom_split_eq box30325_14_gram0_run box30325_14_gram0_left_eq box30325_14_gram0_right_eq box30325_14_gram1_checked box30325_14_gram24_checked

def box30325_14 : CoherenceTree 12 := .box box30325_14_gram0

theorem box30325_14_checked : box30325_14.withAngles row30325Pattern row30325Orientation.signs row30325Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30325Pattern) (s := row30325Orientation.signs) (cuts := row30325Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box30325_14_gram0)
    box30325_14_start_eq box30325_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
