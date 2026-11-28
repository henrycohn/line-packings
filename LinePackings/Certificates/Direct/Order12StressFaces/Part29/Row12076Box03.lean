module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12076 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12076_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12076Pattern row12076Cuts (204896190859312, 205265626766245)))).map Grid.toRows)
private def box12076_3_start : Option (Grid 12) := box12076_3_startRows.map Grid.ofRows
private theorem box12076_3_start_eq : (some (angleStart row12076Pattern row12076Cuts (204896190859312, 205265626766245))) = box12076_3_start := by decide +kernel

private def box12076_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_3_start.bind (run row12076Orientation.signs 9 0x61302130a3b7b3a760323260a3b760327263))).map Grid.toRows)
private def box12076_3_gram0_run0 : Option (Grid 12) := box12076_3_gram0_run0Rows.map Grid.ofRows
private theorem box12076_3_gram0_run0_eq : (box12076_3_start.bind (run row12076Orientation.signs 9 0x61302130a3b7b3a760323260a3b760327263)) = box12076_3_gram0_run0 := by decide +kernel

private theorem box12076_3_gram0_run : box12076_3_start.bind (run row12076Orientation.signs 9 0x61302130a3b7b3a760323260a3b760327263) = box12076_3_gram0_run0 :=
  box12076_3_gram0_run0_eq

private def box12076_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram0_run0 0 0 6 10 (-111046945961444) false).map Grid.toRows)
private def box12076_3_gram0_left : Option (Grid 12) := box12076_3_gram0_leftRows.map Grid.ofRows
private theorem box12076_3_gram0_left_eq : splitChild? row12076Orientation.signs box12076_3_gram0_run0 0 0 6 10 (-111046945961444) false = box12076_3_gram0_left := by decide +kernel

private def box12076_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram0_run0 0 0 6 10 (-111046945961444) true).map Grid.toRows)
private def box12076_3_gram0_right : Option (Grid 12) := box12076_3_gram0_rightRows.map Grid.ofRows
private theorem box12076_3_gram0_right_eq : splitChild? row12076Orientation.signs box12076_3_gram0_run0 0 0 6 10 (-111046945961444) true = box12076_3_gram0_right := by decide +kernel

private def box12076_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_3_gram0_left.bind (run row12076Orientation.signs 6 0xa67376baa6b776baa6b776ba))).map Grid.toRows)
private def box12076_3_gram1_run0 : Option (Grid 12) := box12076_3_gram1_run0Rows.map Grid.ofRows
private theorem box12076_3_gram1_run0_eq : (box12076_3_gram0_left.bind (run row12076Orientation.signs 6 0xa67376baa6b776baa6b776ba)) = box12076_3_gram1_run0 := by decide +kernel

private theorem box12076_3_gram1_run : box12076_3_gram0_left.bind (run row12076Orientation.signs 6 0xa67376baa6b776baa6b776ba) = box12076_3_gram1_run0 :=
  box12076_3_gram1_run0_eq

def box12076_3_gram1 : Tree 12 := .close 6 0xa67376baa6b776baa6b776ba
private theorem box12076_3_gram1_checked : box12076_3_gram1.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram0_left = true :=
  Tree.checkToFrom_close_eq box12076_3_gram1_run (by decide +kernel)

private theorem box12076_3_gram2_run : box12076_3_gram0_right.bind (run row12076Orientation.signs 0 0x0) = box12076_3_gram0_right :=
  run_from_zero row12076Orientation.signs 0 box12076_3_gram0_right

private def box12076_3_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram0_right 0 0 8 10 (-103844435703002) false).map Grid.toRows)
private def box12076_3_gram2_left : Option (Grid 12) := box12076_3_gram2_leftRows.map Grid.ofRows
private theorem box12076_3_gram2_left_eq : splitChild? row12076Orientation.signs box12076_3_gram0_right 0 0 8 10 (-103844435703002) false = box12076_3_gram2_left := by decide +kernel

private def box12076_3_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram0_right 0 0 8 10 (-103844435703002) true).map Grid.toRows)
private def box12076_3_gram2_right : Option (Grid 12) := box12076_3_gram2_rightRows.map Grid.ofRows
private theorem box12076_3_gram2_right_eq : splitChild? row12076Orientation.signs box12076_3_gram0_right 0 0 8 10 (-103844435703002) true = box12076_3_gram2_right := by decide +kernel

private theorem box12076_3_gram3_run : box12076_3_gram2_left.bind (run row12076Orientation.signs 0 0x0) = box12076_3_gram2_left :=
  run_from_zero row12076Orientation.signs 0 box12076_3_gram2_left

private def box12076_3_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram2_left 0 0 6 10 (-63937605559043) false).map Grid.toRows)
private def box12076_3_gram3_left : Option (Grid 12) := box12076_3_gram3_leftRows.map Grid.ofRows
private theorem box12076_3_gram3_left_eq : splitChild? row12076Orientation.signs box12076_3_gram2_left 0 0 6 10 (-63937605559043) false = box12076_3_gram3_left := by decide +kernel

private def box12076_3_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram2_left 0 0 6 10 (-63937605559043) true).map Grid.toRows)
private def box12076_3_gram3_right : Option (Grid 12) := box12076_3_gram3_rightRows.map Grid.ofRows
private theorem box12076_3_gram3_right_eq : splitChild? row12076Orientation.signs box12076_3_gram2_left 0 0 6 10 (-63937605559043) true = box12076_3_gram3_right := by decide +kernel

private def box12076_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_3_gram3_left.bind (run row12076Orientation.signs 4 0x63baa3b7b3a7a386))).map Grid.toRows)
private def box12076_3_gram4_run0 : Option (Grid 12) := box12076_3_gram4_run0Rows.map Grid.ofRows
private theorem box12076_3_gram4_run0_eq : (box12076_3_gram3_left.bind (run row12076Orientation.signs 4 0x63baa3b7b3a7a386)) = box12076_3_gram4_run0 := by decide +kernel

private theorem box12076_3_gram4_run : box12076_3_gram3_left.bind (run row12076Orientation.signs 4 0x63baa3b7b3a7a386) = box12076_3_gram4_run0 :=
  box12076_3_gram4_run0_eq

def box12076_3_gram4 : Tree 12 := .close 4 0x63baa3b7b3a7a386
private theorem box12076_3_gram4_checked : box12076_3_gram4.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram3_left = true :=
  Tree.checkToFrom_close_eq box12076_3_gram4_run (by decide +kernel)

private def box12076_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_3_gram3_right.bind (run row12076Orientation.signs 2 0x76baa896))).map Grid.toRows)
private def box12076_3_gram5_run0 : Option (Grid 12) := box12076_3_gram5_run0Rows.map Grid.ofRows
private theorem box12076_3_gram5_run0_eq : (box12076_3_gram3_right.bind (run row12076Orientation.signs 2 0x76baa896)) = box12076_3_gram5_run0 := by decide +kernel

private theorem box12076_3_gram5_run : box12076_3_gram3_right.bind (run row12076Orientation.signs 2 0x76baa896) = box12076_3_gram5_run0 :=
  box12076_3_gram5_run0_eq

private def box12076_3_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram5_run0 0 0 8 10 (-140038457971449) false).map Grid.toRows)
private def box12076_3_gram5_left : Option (Grid 12) := box12076_3_gram5_leftRows.map Grid.ofRows
private theorem box12076_3_gram5_left_eq : splitChild? row12076Orientation.signs box12076_3_gram5_run0 0 0 8 10 (-140038457971449) false = box12076_3_gram5_left := by decide +kernel

private def box12076_3_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram5_run0 0 0 8 10 (-140038457971449) true).map Grid.toRows)
private def box12076_3_gram5_right : Option (Grid 12) := box12076_3_gram5_rightRows.map Grid.ofRows
private theorem box12076_3_gram5_right_eq : splitChild? row12076Orientation.signs box12076_3_gram5_run0 0 0 8 10 (-140038457971449) true = box12076_3_gram5_right := by decide +kernel

private def box12076_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_3_gram5_left.bind (run row12076Orientation.signs 26 0x4320421043baa3b7b3a742a772a632a67295a28597a476a375a39783a683403143bab4a863a853a8a3b7b3a793a682a6a986a386))).map Grid.toRows)
private def box12076_3_gram6_run0 : Option (Grid 12) := box12076_3_gram6_run0Rows.map Grid.ofRows
private theorem box12076_3_gram6_run0_eq : (box12076_3_gram5_left.bind (run row12076Orientation.signs 26 0x4320421043baa3b7b3a742a772a632a67295a28597a476a375a39783a683403143bab4a863a853a8a3b7b3a793a682a6a986a386)) = box12076_3_gram6_run0 := by decide +kernel

private theorem box12076_3_gram6_run : box12076_3_gram5_left.bind (run row12076Orientation.signs 26 0x4320421043baa3b7b3a742a772a632a67295a28597a476a375a39783a683403143bab4a863a853a8a3b7b3a793a682a6a986a386) = box12076_3_gram6_run0 :=
  box12076_3_gram6_run0_eq

def box12076_3_gram6 : Tree 12 := .close 26 0x4320421043baa3b7b3a742a772a632a67295a28597a476a375a39783a683403143bab4a863a853a8a3b7b3a793a682a6a986a386
private theorem box12076_3_gram6_checked : box12076_3_gram6.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram5_left = true :=
  Tree.checkToFrom_close_eq box12076_3_gram6_run (by decide +kernel)

private theorem box12076_3_gram7_run : box12076_3_gram5_right.bind (run row12076Orientation.signs 0 0x0) = box12076_3_gram5_right :=
  run_from_zero row12076Orientation.signs 0 box12076_3_gram5_right

private def box12076_3_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram5_right 0 0 6 10 (-40382935357843) false).map Grid.toRows)
private def box12076_3_gram7_left : Option (Grid 12) := box12076_3_gram7_leftRows.map Grid.ofRows
private theorem box12076_3_gram7_left_eq : splitChild? row12076Orientation.signs box12076_3_gram5_right 0 0 6 10 (-40382935357843) false = box12076_3_gram7_left := by decide +kernel

private def box12076_3_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram5_right 0 0 6 10 (-40382935357843) true).map Grid.toRows)
private def box12076_3_gram7_right : Option (Grid 12) := box12076_3_gram7_rightRows.map Grid.ofRows
private theorem box12076_3_gram7_right_eq : splitChild? row12076Orientation.signs box12076_3_gram5_right 0 0 6 10 (-40382935357843) true = box12076_3_gram7_right := by decide +kernel

private def box12076_3_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_3_gram7_left.bind (run row12076Orientation.signs 5 0x63a7a386a67376baa386))).map Grid.toRows)
private def box12076_3_gram8_run0 : Option (Grid 12) := box12076_3_gram8_run0Rows.map Grid.ofRows
private theorem box12076_3_gram8_run0_eq : (box12076_3_gram7_left.bind (run row12076Orientation.signs 5 0x63a7a386a67376baa386)) = box12076_3_gram8_run0 := by decide +kernel

private theorem box12076_3_gram8_run : box12076_3_gram7_left.bind (run row12076Orientation.signs 5 0x63a7a386a67376baa386) = box12076_3_gram8_run0 :=
  box12076_3_gram8_run0_eq

def box12076_3_gram8 : Tree 12 := .close 5 0x63a7a386a67376baa386
private theorem box12076_3_gram8_checked : box12076_3_gram8.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram7_left = true :=
  Tree.checkToFrom_close_eq box12076_3_gram8_run (by decide +kernel)

private def box12076_3_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_3_gram7_right.bind (run row12076Orientation.signs 4 0x82a672a6a37676ba))).map Grid.toRows)
private def box12076_3_gram9_run0 : Option (Grid 12) := box12076_3_gram9_run0Rows.map Grid.ofRows
private theorem box12076_3_gram9_run0_eq : (box12076_3_gram7_right.bind (run row12076Orientation.signs 4 0x82a672a6a37676ba)) = box12076_3_gram9_run0 := by decide +kernel

private theorem box12076_3_gram9_run : box12076_3_gram7_right.bind (run row12076Orientation.signs 4 0x82a672a6a37676ba) = box12076_3_gram9_run0 :=
  box12076_3_gram9_run0_eq

private def box12076_3_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram9_run0 0 0 8 10 (-121941446837226) false).map Grid.toRows)
private def box12076_3_gram9_left : Option (Grid 12) := box12076_3_gram9_leftRows.map Grid.ofRows
private theorem box12076_3_gram9_left_eq : splitChild? row12076Orientation.signs box12076_3_gram9_run0 0 0 8 10 (-121941446837226) false = box12076_3_gram9_left := by decide +kernel

private def box12076_3_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram9_run0 0 0 8 10 (-121941446837226) true).map Grid.toRows)
private def box12076_3_gram9_right : Option (Grid 12) := box12076_3_gram9_rightRows.map Grid.ofRows
private theorem box12076_3_gram9_right_eq : splitChild? row12076Orientation.signs box12076_3_gram9_run0 0 0 8 10 (-121941446837226) true = box12076_3_gram9_right := by decide +kernel

private def box12076_3_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_3_gram9_left.bind (run row12076Orientation.signs 32 0x9174975391a29721932172302130321075a853a8a3b7b3a797a632a6a28597a4a194708491a24031213087ba84ba43bab4a8a3b7b3a793a692a682a632a6a986a386a285))).map Grid.toRows)
private def box12076_3_gram10_run0 : Option (Grid 12) := box12076_3_gram10_run0Rows.map Grid.ofRows
private theorem box12076_3_gram10_run0_eq : (box12076_3_gram9_left.bind (run row12076Orientation.signs 32 0x9174975391a29721932172302130321075a853a8a3b7b3a797a632a6a28597a4a194708491a24031213087ba84ba43bab4a8a3b7b3a793a692a682a632a6a986a386a285)) = box12076_3_gram10_run0 := by decide +kernel

private def box12076_3_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_3_gram10_run0.bind (run row12076Orientation.signs 2 0x91749753))).map Grid.toRows)
private def box12076_3_gram10_run32 : Option (Grid 12) := box12076_3_gram10_run32Rows.map Grid.ofRows
private theorem box12076_3_gram10_run32_eq : (box12076_3_gram10_run0.bind (run row12076Orientation.signs 2 0x91749753)) = box12076_3_gram10_run32 := by decide +kernel

private theorem box12076_3_gram10_run : box12076_3_gram9_left.bind (run row12076Orientation.signs 34 0x9174975391a29721932172302130321075a853a8a3b7b3a797a632a6a28597a4a194708491a24031213087ba84ba43bab4a8a3b7b3a793a692a682a632a6a986a386a285) = box12076_3_gram10_run32 :=
  run_from_eq row12076Orientation.signs 32 2 0x9174975391a29721932172302130321075a853a8a3b7b3a797a632a6a28597a4a194708491a24031213087ba84ba43bab4a8a3b7b3a793a692a682a632a6a986a386a285 box12076_3_gram10_run0_eq (box12076_3_gram10_run32_eq)

def box12076_3_gram10 : Tree 12 := .close 34 0x9174975391a29721932172302130321075a853a8a3b7b3a797a632a6a28597a4a194708491a24031213087ba84ba43bab4a8a3b7b3a793a692a682a632a6a986a386a285
private theorem box12076_3_gram10_checked : box12076_3_gram10.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram9_left = true :=
  Tree.checkToFrom_close_eq box12076_3_gram10_run (by decide +kernel)

private def box12076_3_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_3_gram9_right.bind (run row12076Orientation.signs 11 0x4031431060744031431040314310403143a664a9a986))).map Grid.toRows)
private def box12076_3_gram11_run0 : Option (Grid 12) := box12076_3_gram11_run0Rows.map Grid.ofRows
private theorem box12076_3_gram11_run0_eq : (box12076_3_gram9_right.bind (run row12076Orientation.signs 11 0x4031431060744031431040314310403143a664a9a986)) = box12076_3_gram11_run0 := by decide +kernel

private theorem box12076_3_gram11_run : box12076_3_gram9_right.bind (run row12076Orientation.signs 11 0x4031431060744031431040314310403143a664a9a986) = box12076_3_gram11_run0 :=
  box12076_3_gram11_run0_eq

private def box12076_3_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram11_run0 0 0 6 10 (-28605600257243) false).map Grid.toRows)
private def box12076_3_gram11_left : Option (Grid 12) := box12076_3_gram11_leftRows.map Grid.ofRows
private theorem box12076_3_gram11_left_eq : splitChild? row12076Orientation.signs box12076_3_gram11_run0 0 0 6 10 (-28605600257243) false = box12076_3_gram11_left := by decide +kernel

private def box12076_3_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram11_run0 0 0 6 10 (-28605600257243) true).map Grid.toRows)
private def box12076_3_gram11_right : Option (Grid 12) := box12076_3_gram11_rightRows.map Grid.ofRows
private theorem box12076_3_gram11_right_eq : splitChild? row12076Orientation.signs box12076_3_gram11_run0 0 0 6 10 (-28605600257243) true = box12076_3_gram11_right := by decide +kernel

private def box12076_3_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_3_gram11_left.bind (run row12076Orientation.signs 14 0x3210219772a632a6a376a2859174978397ba87ba76bab9a6b8a693a6))).map Grid.toRows)
private def box12076_3_gram12_run0 : Option (Grid 12) := box12076_3_gram12_run0Rows.map Grid.ofRows
private theorem box12076_3_gram12_run0_eq : (box12076_3_gram11_left.bind (run row12076Orientation.signs 14 0x3210219772a632a6a376a2859174978397ba87ba76bab9a6b8a693a6)) = box12076_3_gram12_run0 := by decide +kernel

private theorem box12076_3_gram12_run : box12076_3_gram11_left.bind (run row12076Orientation.signs 14 0x3210219772a632a6a376a2859174978397ba87ba76bab9a6b8a693a6) = box12076_3_gram12_run0 :=
  box12076_3_gram12_run0_eq

def box12076_3_gram12 : Tree 12 := .close 14 0x3210219772a632a6a376a2859174978397ba87ba76bab9a6b8a693a6
private theorem box12076_3_gram12_checked : box12076_3_gram12.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram11_left = true :=
  Tree.checkToFrom_close_eq box12076_3_gram12_run (by decide +kernel)

private def box12076_3_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_3_gram11_right.bind (run row12076Orientation.signs 14 0x619491746174613097ba76ba64a9b9a6a98660746032403132604310))).map Grid.toRows)
private def box12076_3_gram13_run0 : Option (Grid 12) := box12076_3_gram13_run0Rows.map Grid.ofRows
private theorem box12076_3_gram13_run0_eq : (box12076_3_gram11_right.bind (run row12076Orientation.signs 14 0x619491746174613097ba76ba64a9b9a6a98660746032403132604310)) = box12076_3_gram13_run0 := by decide +kernel

private theorem box12076_3_gram13_run : box12076_3_gram11_right.bind (run row12076Orientation.signs 14 0x619491746174613097ba76ba64a9b9a6a98660746032403132604310) = box12076_3_gram13_run0 :=
  box12076_3_gram13_run0_eq

def box12076_3_gram13 : Tree 12 := .close 14 0x619491746174613097ba76ba64a9b9a6a98660746032403132604310
private theorem box12076_3_gram13_checked : box12076_3_gram13.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram11_right = true :=
  Tree.checkToFrom_close_eq box12076_3_gram13_run (by decide +kernel)

def box12076_3_gram11 : Tree 12 := .split 11 0x4031431060744031431040314310403143a664a9a986 6 10 (-28605600257243) box12076_3_gram12 box12076_3_gram13
private theorem box12076_3_gram11_checked : box12076_3_gram11.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram9_right = true :=
  Tree.checkToFrom_split_eq box12076_3_gram11_run box12076_3_gram11_left_eq box12076_3_gram11_right_eq box12076_3_gram12_checked box12076_3_gram13_checked

def box12076_3_gram9 : Tree 12 := .split 4 0x82a672a6a37676ba 8 10 (-121941446837226) box12076_3_gram10 box12076_3_gram11
private theorem box12076_3_gram9_checked : box12076_3_gram9.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram7_right = true :=
  Tree.checkToFrom_split_eq box12076_3_gram9_run box12076_3_gram9_left_eq box12076_3_gram9_right_eq box12076_3_gram10_checked box12076_3_gram11_checked

def box12076_3_gram7 : Tree 12 := .split 0 0x0 6 10 (-40382935357843) box12076_3_gram8 box12076_3_gram9
private theorem box12076_3_gram7_checked : box12076_3_gram7.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram5_right = true :=
  Tree.checkToFrom_split_eq box12076_3_gram7_run box12076_3_gram7_left_eq box12076_3_gram7_right_eq box12076_3_gram8_checked box12076_3_gram9_checked

def box12076_3_gram5 : Tree 12 := .split 2 0x76baa896 8 10 (-140038457971449) box12076_3_gram6 box12076_3_gram7
private theorem box12076_3_gram5_checked : box12076_3_gram5.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram3_right = true :=
  Tree.checkToFrom_split_eq box12076_3_gram5_run box12076_3_gram5_left_eq box12076_3_gram5_right_eq box12076_3_gram6_checked box12076_3_gram7_checked

def box12076_3_gram3 : Tree 12 := .split 0 0x0 6 10 (-63937605559043) box12076_3_gram4 box12076_3_gram5
private theorem box12076_3_gram3_checked : box12076_3_gram3.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram2_left = true :=
  Tree.checkToFrom_split_eq box12076_3_gram3_run box12076_3_gram3_left_eq box12076_3_gram3_right_eq box12076_3_gram4_checked box12076_3_gram5_checked

private theorem box12076_3_gram14_run : box12076_3_gram2_right.bind (run row12076Orientation.signs 0 0x0) = box12076_3_gram2_right :=
  run_from_zero row12076Orientation.signs 0 box12076_3_gram2_right

private def box12076_3_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram2_right 0 0 6 10 (-63937605559043) false).map Grid.toRows)
private def box12076_3_gram14_left : Option (Grid 12) := box12076_3_gram14_leftRows.map Grid.ofRows
private theorem box12076_3_gram14_left_eq : splitChild? row12076Orientation.signs box12076_3_gram2_right 0 0 6 10 (-63937605559043) false = box12076_3_gram14_left := by decide +kernel

private def box12076_3_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram2_right 0 0 6 10 (-63937605559043) true).map Grid.toRows)
private def box12076_3_gram14_right : Option (Grid 12) := box12076_3_gram14_rightRows.map Grid.ofRows
private theorem box12076_3_gram14_right_eq : splitChild? row12076Orientation.signs box12076_3_gram2_right 0 0 6 10 (-63937605559043) true = box12076_3_gram14_right := by decide +kernel

private def box12076_3_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_3_gram14_left.bind (run row12076Orientation.signs 3 0x4031437676ba))).map Grid.toRows)
private def box12076_3_gram15_run0 : Option (Grid 12) := box12076_3_gram15_run0Rows.map Grid.ofRows
private theorem box12076_3_gram15_run0_eq : (box12076_3_gram14_left.bind (run row12076Orientation.signs 3 0x4031437676ba)) = box12076_3_gram15_run0 := by decide +kernel

private theorem box12076_3_gram15_run : box12076_3_gram14_left.bind (run row12076Orientation.signs 3 0x4031437676ba) = box12076_3_gram15_run0 :=
  box12076_3_gram15_run0_eq

private def box12076_3_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram15_run0 0 0 8 10 (-60336350429822) false).map Grid.toRows)
private def box12076_3_gram15_left : Option (Grid 12) := box12076_3_gram15_leftRows.map Grid.ofRows
private theorem box12076_3_gram15_left_eq : splitChild? row12076Orientation.signs box12076_3_gram15_run0 0 0 8 10 (-60336350429822) false = box12076_3_gram15_left := by decide +kernel

private def box12076_3_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram15_run0 0 0 8 10 (-60336350429822) true).map Grid.toRows)
private def box12076_3_gram15_right : Option (Grid 12) := box12076_3_gram15_rightRows.map Grid.ofRows
private theorem box12076_3_gram15_right_eq : splitChild? row12076Orientation.signs box12076_3_gram15_run0 0 0 8 10 (-60336350429822) true = box12076_3_gram15_right := by decide +kernel

private def box12076_3_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_3_gram15_left.bind (run row12076Orientation.signs 16 0x40312130431065a760744031326043106074403143104031431087ba40314310))).map Grid.toRows)
private def box12076_3_gram16_run0 : Option (Grid 12) := box12076_3_gram16_run0Rows.map Grid.ofRows
private theorem box12076_3_gram16_run0_eq : (box12076_3_gram15_left.bind (run row12076Orientation.signs 16 0x40312130431065a760744031326043106074403143104031431087ba40314310)) = box12076_3_gram16_run0 := by decide +kernel

private theorem box12076_3_gram16_run : box12076_3_gram15_left.bind (run row12076Orientation.signs 16 0x40312130431065a760744031326043106074403143104031431087ba40314310) = box12076_3_gram16_run0 :=
  box12076_3_gram16_run0_eq

private def box12076_3_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram16_run0 0 0 6 10 (-87492275760244) false).map Grid.toRows)
private def box12076_3_gram16_left : Option (Grid 12) := box12076_3_gram16_leftRows.map Grid.ofRows
private theorem box12076_3_gram16_left_eq : splitChild? row12076Orientation.signs box12076_3_gram16_run0 0 0 6 10 (-87492275760244) false = box12076_3_gram16_left := by decide +kernel

private def box12076_3_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram16_run0 0 0 6 10 (-87492275760244) true).map Grid.toRows)
private def box12076_3_gram16_right : Option (Grid 12) := box12076_3_gram16_rightRows.map Grid.ofRows
private theorem box12076_3_gram16_right_eq : splitChild? row12076Orientation.signs box12076_3_gram16_run0 0 0 6 10 (-87492275760244) true = box12076_3_gram16_right := by decide +kernel

private def box12076_3_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_3_gram16_left.bind (run row12076Orientation.signs 21 0x907690a4a074607490a39783a073a963876370636032326076ba63a8a3b7b3a7b3a693a6a986a386a376))).map Grid.toRows)
private def box12076_3_gram17_run0 : Option (Grid 12) := box12076_3_gram17_run0Rows.map Grid.ofRows
private theorem box12076_3_gram17_run0_eq : (box12076_3_gram16_left.bind (run row12076Orientation.signs 21 0x907690a4a074607490a39783a073a963876370636032326076ba63a8a3b7b3a7b3a693a6a986a386a376)) = box12076_3_gram17_run0 := by decide +kernel

private theorem box12076_3_gram17_run : box12076_3_gram16_left.bind (run row12076Orientation.signs 21 0x907690a4a074607490a39783a073a963876370636032326076ba63a8a3b7b3a7b3a693a6a986a386a376) = box12076_3_gram17_run0 :=
  box12076_3_gram17_run0_eq

def box12076_3_gram17 : Tree 12 := .close 21 0x907690a4a074607490a39783a073a963876370636032326076ba63a8a3b7b3a7b3a693a6a986a386a376
private theorem box12076_3_gram17_checked : box12076_3_gram17.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram16_left = true :=
  Tree.checkToFrom_close_eq box12076_3_gram17_run (by decide +kernel)

private def box12076_3_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_3_gram16_right.bind (run row12076Orientation.signs 32 0xa06464a3a063a6436043603240316470321063a86497219797a672a6a3764376a076729560749783a073756370636032326076ba64a963a853a8a3b7b3a797b6b9a6b3a693a6a986a376))).map Grid.toRows)
private def box12076_3_gram18_run0 : Option (Grid 12) := box12076_3_gram18_run0Rows.map Grid.ofRows
private theorem box12076_3_gram18_run0_eq : (box12076_3_gram16_right.bind (run row12076Orientation.signs 32 0xa06464a3a063a6436043603240316470321063a86497219797a672a6a3764376a076729560749783a073756370636032326076ba64a963a853a8a3b7b3a797b6b9a6b3a693a6a986a376)) = box12076_3_gram18_run0 := by decide +kernel

private def box12076_3_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_3_gram18_run0.bind (run row12076Orientation.signs 5 0xa06464a3a063a6436043))).map Grid.toRows)
private def box12076_3_gram18_run32 : Option (Grid 12) := box12076_3_gram18_run32Rows.map Grid.ofRows
private theorem box12076_3_gram18_run32_eq : (box12076_3_gram18_run0.bind (run row12076Orientation.signs 5 0xa06464a3a063a6436043)) = box12076_3_gram18_run32 := by decide +kernel

private theorem box12076_3_gram18_run : box12076_3_gram16_right.bind (run row12076Orientation.signs 37 0xa06464a3a063a6436043603240316470321063a86497219797a672a6a3764376a076729560749783a073756370636032326076ba64a963a853a8a3b7b3a797b6b9a6b3a693a6a986a376) = box12076_3_gram18_run32 :=
  run_from_eq row12076Orientation.signs 32 5 0xa06464a3a063a6436043603240316470321063a86497219797a672a6a3764376a076729560749783a073756370636032326076ba64a963a853a8a3b7b3a797b6b9a6b3a693a6a986a376 box12076_3_gram18_run0_eq (box12076_3_gram18_run32_eq)

def box12076_3_gram18 : Tree 12 := .close 37 0xa06464a3a063a6436043603240316470321063a86497219797a672a6a3764376a076729560749783a073756370636032326076ba64a963a853a8a3b7b3a797b6b9a6b3a693a6a986a376
private theorem box12076_3_gram18_checked : box12076_3_gram18.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram16_right = true :=
  Tree.checkToFrom_close_eq box12076_3_gram18_run (by decide +kernel)

def box12076_3_gram16 : Tree 12 := .split 16 0x40312130431065a760744031326043106074403143104031431087ba40314310 6 10 (-87492275760244) box12076_3_gram17 box12076_3_gram18
private theorem box12076_3_gram16_checked : box12076_3_gram16.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram15_left = true :=
  Tree.checkToFrom_split_eq box12076_3_gram16_run box12076_3_gram16_left_eq box12076_3_gram16_right_eq box12076_3_gram17_checked box12076_3_gram18_checked

private def box12076_3_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_3_gram15_right.bind (run row12076Orientation.signs 12 0x4031431090a4a0746074906240314310a986a08540314310))).map Grid.toRows)
private def box12076_3_gram19_run0 : Option (Grid 12) := box12076_3_gram19_run0Rows.map Grid.ofRows
private theorem box12076_3_gram19_run0_eq : (box12076_3_gram15_right.bind (run row12076Orientation.signs 12 0x4031431090a4a0746074906240314310a986a08540314310)) = box12076_3_gram19_run0 := by decide +kernel

private theorem box12076_3_gram19_run : box12076_3_gram15_right.bind (run row12076Orientation.signs 12 0x4031431090a4a0746074906240314310a986a08540314310) = box12076_3_gram19_run0 :=
  box12076_3_gram19_run0_eq

private def box12076_3_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram19_run0 0 0 6 10 (-87492275760244) false).map Grid.toRows)
private def box12076_3_gram19_left : Option (Grid 12) := box12076_3_gram19_leftRows.map Grid.ofRows
private theorem box12076_3_gram19_left_eq : splitChild? row12076Orientation.signs box12076_3_gram19_run0 0 0 6 10 (-87492275760244) false = box12076_3_gram19_left := by decide +kernel

private def box12076_3_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram19_run0 0 0 6 10 (-87492275760244) true).map Grid.toRows)
private def box12076_3_gram19_right : Option (Grid 12) := box12076_3_gram19_rightRows.map Grid.ofRows
private theorem box12076_3_gram19_right_eq : splitChild? row12076Orientation.signs box12076_3_gram19_run0 0 0 6 10 (-87492275760244) true = box12076_3_gram19_right := by decide +kernel

private def box12076_3_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_3_gram19_left.bind (run row12076Orientation.signs 17 0x5096609590a46074a073706350926032326076ba64a965a8a3b7b3a7b3a6a986a376))).map Grid.toRows)
private def box12076_3_gram20_run0 : Option (Grid 12) := box12076_3_gram20_run0Rows.map Grid.ofRows
private theorem box12076_3_gram20_run0_eq : (box12076_3_gram19_left.bind (run row12076Orientation.signs 17 0x5096609590a46074a073706350926032326076ba64a965a8a3b7b3a7b3a6a986a376)) = box12076_3_gram20_run0 := by decide +kernel

private theorem box12076_3_gram20_run : box12076_3_gram19_left.bind (run row12076Orientation.signs 17 0x5096609590a46074a073706350926032326076ba64a965a8a3b7b3a7b3a6a986a376) = box12076_3_gram20_run0 :=
  box12076_3_gram20_run0_eq

def box12076_3_gram20 : Tree 12 := .close 17 0x5096609590a46074a073706350926032326076ba64a965a8a3b7b3a7b3a6a986a376
private theorem box12076_3_gram20_checked : box12076_3_gram20.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram19_left = true :=
  Tree.checkToFrom_close_eq box12076_3_gram20_run (by decide +kernel)

private def box12076_3_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_3_gram19_right.bind (run row12076Orientation.signs 9 0x431043a640766074706376ba64a9a986a376))).map Grid.toRows)
private def box12076_3_gram21_run0 : Option (Grid 12) := box12076_3_gram21_run0Rows.map Grid.ofRows
private theorem box12076_3_gram21_run0_eq : (box12076_3_gram19_right.bind (run row12076Orientation.signs 9 0x431043a640766074706376ba64a9a986a376)) = box12076_3_gram21_run0 := by decide +kernel

private theorem box12076_3_gram21_run : box12076_3_gram19_right.bind (run row12076Orientation.signs 9 0x431043a640766074706376ba64a9a986a376) = box12076_3_gram21_run0 :=
  box12076_3_gram21_run0_eq

def box12076_3_gram21 : Tree 12 := .close 9 0x431043a640766074706376ba64a9a986a376
private theorem box12076_3_gram21_checked : box12076_3_gram21.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram19_right = true :=
  Tree.checkToFrom_close_eq box12076_3_gram21_run (by decide +kernel)

def box12076_3_gram19 : Tree 12 := .split 12 0x4031431090a4a0746074906240314310a986a08540314310 6 10 (-87492275760244) box12076_3_gram20 box12076_3_gram21
private theorem box12076_3_gram19_checked : box12076_3_gram19.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram15_right = true :=
  Tree.checkToFrom_split_eq box12076_3_gram19_run box12076_3_gram19_left_eq box12076_3_gram19_right_eq box12076_3_gram20_checked box12076_3_gram21_checked

def box12076_3_gram15 : Tree 12 := .split 3 0x4031437676ba 8 10 (-60336350429822) box12076_3_gram16 box12076_3_gram19
private theorem box12076_3_gram15_checked : box12076_3_gram15.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram14_left = true :=
  Tree.checkToFrom_split_eq box12076_3_gram15_run box12076_3_gram15_left_eq box12076_3_gram15_right_eq box12076_3_gram16_checked box12076_3_gram19_checked

private theorem box12076_3_gram22_run : box12076_3_gram14_right.bind (run row12076Orientation.signs 0 0x0) = box12076_3_gram14_right :=
  run_from_zero row12076Orientation.signs 0 box12076_3_gram14_right

private def box12076_3_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram14_right 0 0 8 10 (-60336350429822) false).map Grid.toRows)
private def box12076_3_gram22_left : Option (Grid 12) := box12076_3_gram22_leftRows.map Grid.ofRows
private theorem box12076_3_gram22_left_eq : splitChild? row12076Orientation.signs box12076_3_gram14_right 0 0 8 10 (-60336350429822) false = box12076_3_gram22_left := by decide +kernel

private def box12076_3_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram14_right 0 0 8 10 (-60336350429822) true).map Grid.toRows)
private def box12076_3_gram22_right : Option (Grid 12) := box12076_3_gram22_rightRows.map Grid.ofRows
private theorem box12076_3_gram22_right_eq : splitChild? row12076Orientation.signs box12076_3_gram14_right 0 0 8 10 (-60336350429822) true = box12076_3_gram22_right := by decide +kernel

private def box12076_3_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_3_gram22_left.bind (run row12076Orientation.signs 1 0x87ba))).map Grid.toRows)
private def box12076_3_gram23_run0 : Option (Grid 12) := box12076_3_gram23_run0Rows.map Grid.ofRows
private theorem box12076_3_gram23_run0_eq : (box12076_3_gram22_left.bind (run row12076Orientation.signs 1 0x87ba)) = box12076_3_gram23_run0 := by decide +kernel

private theorem box12076_3_gram23_run : box12076_3_gram22_left.bind (run row12076Orientation.signs 1 0x87ba) = box12076_3_gram23_run0 :=
  box12076_3_gram23_run0_eq

private def box12076_3_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram23_run0 0 0 6 10 (-40382935357843) false).map Grid.toRows)
private def box12076_3_gram23_left : Option (Grid 12) := box12076_3_gram23_leftRows.map Grid.ofRows
private theorem box12076_3_gram23_left_eq : splitChild? row12076Orientation.signs box12076_3_gram23_run0 0 0 6 10 (-40382935357843) false = box12076_3_gram23_left := by decide +kernel

private def box12076_3_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram23_run0 0 0 6 10 (-40382935357843) true).map Grid.toRows)
private def box12076_3_gram23_right : Option (Grid 12) := box12076_3_gram23_rightRows.map Grid.ofRows
private theorem box12076_3_gram23_right_eq : splitChild? row12076Orientation.signs box12076_3_gram23_run0 0 0 6 10 (-40382935357843) true = box12076_3_gram23_right := by decide +kernel

private def box12076_3_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_3_gram23_left.bind (run row12076Orientation.signs 13 0xa69464a36471431061a44031a3764376a17661a476ba64a9a986))).map Grid.toRows)
private def box12076_3_gram24_run0 : Option (Grid 12) := box12076_3_gram24_run0Rows.map Grid.ofRows
private theorem box12076_3_gram24_run0_eq : (box12076_3_gram23_left.bind (run row12076Orientation.signs 13 0xa69464a36471431061a44031a3764376a17661a476ba64a9a986)) = box12076_3_gram24_run0 := by decide +kernel

private theorem box12076_3_gram24_run : box12076_3_gram23_left.bind (run row12076Orientation.signs 13 0xa69464a36471431061a44031a3764376a17661a476ba64a9a986) = box12076_3_gram24_run0 :=
  box12076_3_gram24_run0_eq

def box12076_3_gram24 : Tree 12 := .close 13 0xa69464a36471431061a44031a3764376a17661a476ba64a9a986
private theorem box12076_3_gram24_checked : box12076_3_gram24.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram23_left = true :=
  Tree.checkToFrom_close_eq box12076_3_gram24_run (by decide +kernel)

private def box12076_3_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_3_gram23_right.bind (run row12076Orientation.signs 14 0x6032403132604310607440314310403143a672a6a37676ba64a9a986))).map Grid.toRows)
private def box12076_3_gram25_run0 : Option (Grid 12) := box12076_3_gram25_run0Rows.map Grid.ofRows
private theorem box12076_3_gram25_run0_eq : (box12076_3_gram23_right.bind (run row12076Orientation.signs 14 0x6032403132604310607440314310403143a672a6a37676ba64a9a986)) = box12076_3_gram25_run0 := by decide +kernel

private theorem box12076_3_gram25_run : box12076_3_gram23_right.bind (run row12076Orientation.signs 14 0x6032403132604310607440314310403143a672a6a37676ba64a9a986) = box12076_3_gram25_run0 :=
  box12076_3_gram25_run0_eq

private def box12076_3_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram25_run0 0 0 8 10 (-82090393066412) false).map Grid.toRows)
private def box12076_3_gram25_left : Option (Grid 12) := box12076_3_gram25_leftRows.map Grid.ofRows
private theorem box12076_3_gram25_left_eq : splitChild? row12076Orientation.signs box12076_3_gram25_run0 0 0 8 10 (-82090393066412) false = box12076_3_gram25_left := by decide +kernel

private def box12076_3_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram25_run0 0 0 8 10 (-82090393066412) true).map Grid.toRows)
private def box12076_3_gram25_right : Option (Grid 12) := box12076_3_gram25_rightRows.map Grid.ofRows
private theorem box12076_3_gram25_right_eq : splitChild? row12076Orientation.signs box12076_3_gram25_run0 0 0 8 10 (-82090393066412) true = box12076_3_gram25_right := by decide +kernel

private def box12076_3_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_3_gram25_left.bind (run row12076Orientation.signs 25 0x764164707640613061a46074706460327641403132606130431043a6a17661a460746032403132606130431064a9a9866074))).map Grid.toRows)
private def box12076_3_gram26_run0 : Option (Grid 12) := box12076_3_gram26_run0Rows.map Grid.ofRows
private theorem box12076_3_gram26_run0_eq : (box12076_3_gram25_left.bind (run row12076Orientation.signs 25 0x764164707640613061a46074706460327641403132606130431043a6a17661a460746032403132606130431064a9a9866074)) = box12076_3_gram26_run0 := by decide +kernel

private theorem box12076_3_gram26_run : box12076_3_gram25_left.bind (run row12076Orientation.signs 25 0x764164707640613061a46074706460327641403132606130431043a6a17661a460746032403132606130431064a9a9866074) = box12076_3_gram26_run0 :=
  box12076_3_gram26_run0_eq

def box12076_3_gram26 : Tree 12 := .close 25 0x764164707640613061a46074706460327641403132606130431043a6a17661a460746032403132606130431064a9a9866074
private theorem box12076_3_gram26_checked : box12076_3_gram26.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram25_left = true :=
  Tree.checkToFrom_close_eq box12076_3_gram26_run (by decide +kernel)

private def box12076_3_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_3_gram25_right.bind (run row12076Orientation.signs 28 0x612061a92197a196a17691767295a19461949174607491727230613097ba64a975a8b9a697a687a6a9866074706460324031326021304310))).map Grid.toRows)
private def box12076_3_gram27_run0 : Option (Grid 12) := box12076_3_gram27_run0Rows.map Grid.ofRows
private theorem box12076_3_gram27_run0_eq : (box12076_3_gram25_right.bind (run row12076Orientation.signs 28 0x612061a92197a196a17691767295a19461949174607491727230613097ba64a975a8b9a697a687a6a9866074706460324031326021304310)) = box12076_3_gram27_run0 := by decide +kernel

private theorem box12076_3_gram27_run : box12076_3_gram25_right.bind (run row12076Orientation.signs 28 0x612061a92197a196a17691767295a19461949174607491727230613097ba64a975a8b9a697a687a6a9866074706460324031326021304310) = box12076_3_gram27_run0 :=
  box12076_3_gram27_run0_eq

def box12076_3_gram27 : Tree 12 := .close 28 0x612061a92197a196a17691767295a19461949174607491727230613097ba64a975a8b9a697a687a6a9866074706460324031326021304310
private theorem box12076_3_gram27_checked : box12076_3_gram27.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram25_right = true :=
  Tree.checkToFrom_close_eq box12076_3_gram27_run (by decide +kernel)

def box12076_3_gram25 : Tree 12 := .split 14 0x6032403132604310607440314310403143a672a6a37676ba64a9a986 8 10 (-82090393066412) box12076_3_gram26 box12076_3_gram27
private theorem box12076_3_gram25_checked : box12076_3_gram25.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram23_right = true :=
  Tree.checkToFrom_split_eq box12076_3_gram25_run box12076_3_gram25_left_eq box12076_3_gram25_right_eq box12076_3_gram26_checked box12076_3_gram27_checked

def box12076_3_gram23 : Tree 12 := .split 1 0x87ba 6 10 (-40382935357843) box12076_3_gram24 box12076_3_gram25
private theorem box12076_3_gram23_checked : box12076_3_gram23.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram22_left = true :=
  Tree.checkToFrom_split_eq box12076_3_gram23_run box12076_3_gram23_left_eq box12076_3_gram23_right_eq box12076_3_gram24_checked box12076_3_gram25_checked

private def box12076_3_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_3_gram22_right.bind (run row12076Orientation.signs 10 0x729597ba64a975a8a96487ba64a9b9a6a98687a3))).map Grid.toRows)
private def box12076_3_gram28_run0 : Option (Grid 12) := box12076_3_gram28_run0Rows.map Grid.ofRows
private theorem box12076_3_gram28_run0_eq : (box12076_3_gram22_right.bind (run row12076Orientation.signs 10 0x729597ba64a975a8a96487ba64a9b9a6a98687a3)) = box12076_3_gram28_run0 := by decide +kernel

private theorem box12076_3_gram28_run : box12076_3_gram22_right.bind (run row12076Orientation.signs 10 0x729597ba64a975a8a96487ba64a9b9a6a98687a3) = box12076_3_gram28_run0 :=
  box12076_3_gram28_run0_eq

private def box12076_3_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram28_run0 0 0 6 10 (-40382935357843) false).map Grid.toRows)
private def box12076_3_gram28_left : Option (Grid 12) := box12076_3_gram28_leftRows.map Grid.ofRows
private theorem box12076_3_gram28_left_eq : splitChild? row12076Orientation.signs box12076_3_gram28_run0 0 0 6 10 (-40382935357843) false = box12076_3_gram28_left := by decide +kernel

private def box12076_3_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_3_gram28_run0 0 0 6 10 (-40382935357843) true).map Grid.toRows)
private def box12076_3_gram28_right : Option (Grid 12) := box12076_3_gram28_rightRows.map Grid.ofRows
private theorem box12076_3_gram28_right_eq : splitChild? row12076Orientation.signs box12076_3_gram28_run0 0 0 6 10 (-40382935357843) true = box12076_3_gram28_right := by decide +kernel

private def box12076_3_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_3_gram28_left.bind (run row12076Orientation.signs 5 0x304143a6a37676ba64a9))).map Grid.toRows)
private def box12076_3_gram29_run0 : Option (Grid 12) := box12076_3_gram29_run0Rows.map Grid.ofRows
private theorem box12076_3_gram29_run0_eq : (box12076_3_gram28_left.bind (run row12076Orientation.signs 5 0x304143a6a37676ba64a9)) = box12076_3_gram29_run0 := by decide +kernel

private theorem box12076_3_gram29_run : box12076_3_gram28_left.bind (run row12076Orientation.signs 5 0x304143a6a37676ba64a9) = box12076_3_gram29_run0 :=
  box12076_3_gram29_run0_eq

def box12076_3_gram29 : Tree 12 := .close 5 0x304143a6a37676ba64a9
private theorem box12076_3_gram29_checked : box12076_3_gram29.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram28_left = true :=
  Tree.checkToFrom_close_eq box12076_3_gram29_run (by decide +kernel)

private def box12076_3_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_3_gram28_right.bind (run row12076Orientation.signs 16 0xa176a194619491749172613097ba76ba64a963a8a387a8b6b9a687a6a986a964))).map Grid.toRows)
private def box12076_3_gram30_run0 : Option (Grid 12) := box12076_3_gram30_run0Rows.map Grid.ofRows
private theorem box12076_3_gram30_run0_eq : (box12076_3_gram28_right.bind (run row12076Orientation.signs 16 0xa176a194619491749172613097ba76ba64a963a8a387a8b6b9a687a6a986a964)) = box12076_3_gram30_run0 := by decide +kernel

private theorem box12076_3_gram30_run : box12076_3_gram28_right.bind (run row12076Orientation.signs 16 0xa176a194619491749172613097ba76ba64a963a8a387a8b6b9a687a6a986a964) = box12076_3_gram30_run0 :=
  box12076_3_gram30_run0_eq

def box12076_3_gram30 : Tree 12 := .close 16 0xa176a194619491749172613097ba76ba64a963a8a387a8b6b9a687a6a986a964
private theorem box12076_3_gram30_checked : box12076_3_gram30.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram28_right = true :=
  Tree.checkToFrom_close_eq box12076_3_gram30_run (by decide +kernel)

def box12076_3_gram28 : Tree 12 := .split 10 0x729597ba64a975a8a96487ba64a9b9a6a98687a3 6 10 (-40382935357843) box12076_3_gram29 box12076_3_gram30
private theorem box12076_3_gram28_checked : box12076_3_gram28.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram22_right = true :=
  Tree.checkToFrom_split_eq box12076_3_gram28_run box12076_3_gram28_left_eq box12076_3_gram28_right_eq box12076_3_gram29_checked box12076_3_gram30_checked

def box12076_3_gram22 : Tree 12 := .split 0 0x0 8 10 (-60336350429822) box12076_3_gram23 box12076_3_gram28
private theorem box12076_3_gram22_checked : box12076_3_gram22.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram14_right = true :=
  Tree.checkToFrom_split_eq box12076_3_gram22_run box12076_3_gram22_left_eq box12076_3_gram22_right_eq box12076_3_gram23_checked box12076_3_gram28_checked

def box12076_3_gram14 : Tree 12 := .split 0 0x0 6 10 (-63937605559043) box12076_3_gram15 box12076_3_gram22
private theorem box12076_3_gram14_checked : box12076_3_gram14.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram2_right = true :=
  Tree.checkToFrom_split_eq box12076_3_gram14_run box12076_3_gram14_left_eq box12076_3_gram14_right_eq box12076_3_gram15_checked box12076_3_gram22_checked

def box12076_3_gram2 : Tree 12 := .split 0 0x0 8 10 (-103844435703002) box12076_3_gram3 box12076_3_gram14
private theorem box12076_3_gram2_checked : box12076_3_gram2.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box12076_3_gram2_run box12076_3_gram2_left_eq box12076_3_gram2_right_eq box12076_3_gram3_checked box12076_3_gram14_checked

def box12076_3_gram0 : Tree 12 := .split 9 0x61302130a3b7b3a760323260a3b760327263 6 10 (-111046945961444) box12076_3_gram1 box12076_3_gram2
private theorem box12076_3_gram0_checked : box12076_3_gram0.checkToFrom row12076Orientation.signs (fun _ => false) box12076_3_start = true :=
  Tree.checkToFrom_split_eq box12076_3_gram0_run box12076_3_gram0_left_eq box12076_3_gram0_right_eq box12076_3_gram1_checked box12076_3_gram2_checked

def box12076_3 : CoherenceTree 12 := .box box12076_3_gram0

theorem box12076_3_checked : box12076_3.withAngles row12076Pattern row12076Orientation.signs row12076Cuts
    (fun _ _ => false) (204896190859312, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12076Pattern) (s := row12076Orientation.signs) (cuts := row12076Cuts)
    (finish := (fun _ _ => false)) (b := (204896190859312, 205265626766245)) (t := box12076_3_gram0)
    box12076_3_start_eq box12076_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
