module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12076Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12076 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12076_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12076Pattern row12076Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box12076_6_start : Option (Grid 12) := box12076_6_startRows.map Grid.ofRows
private theorem box12076_6_start_eq : (some (angleStart row12076Pattern row12076Cuts (206004498580110, 206373934487043))) = box12076_6_start := by decide +kernel

private def box12076_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_6_start.bind (run row12076Orientation.signs 10 0x2130a3b7b3a7603232606130a3b7b3a772636032))).map Grid.toRows)
private def box12076_6_gram0_run0 : Option (Grid 12) := box12076_6_gram0_run0Rows.map Grid.ofRows
private theorem box12076_6_gram0_run0_eq : (box12076_6_start.bind (run row12076Orientation.signs 10 0x2130a3b7b3a7603232606130a3b7b3a772636032)) = box12076_6_gram0_run0 := by decide +kernel

private theorem box12076_6_gram0_run : box12076_6_start.bind (run row12076Orientation.signs 10 0x2130a3b7b3a7603232606130a3b7b3a772636032) = box12076_6_gram0_run0 :=
  box12076_6_gram0_run0_eq

private def box12076_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram0_run0 0 0 6 10 (-113219021286511) false).map Grid.toRows)
private def box12076_6_gram0_left : Option (Grid 12) := box12076_6_gram0_leftRows.map Grid.ofRows
private theorem box12076_6_gram0_left_eq : splitChild? row12076Orientation.signs box12076_6_gram0_run0 0 0 6 10 (-113219021286511) false = box12076_6_gram0_left := by decide +kernel

private def box12076_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram0_run0 0 0 6 10 (-113219021286511) true).map Grid.toRows)
private def box12076_6_gram0_right : Option (Grid 12) := box12076_6_gram0_rightRows.map Grid.ofRows
private theorem box12076_6_gram0_right_eq : splitChild? row12076Orientation.signs box12076_6_gram0_run0 0 0 6 10 (-113219021286511) true = box12076_6_gram0_right := by decide +kernel

private def box12076_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_6_gram0_left.bind (run row12076Orientation.signs 5 0xa7b6a6b776baa6b776ba))).map Grid.toRows)
private def box12076_6_gram1_run0 : Option (Grid 12) := box12076_6_gram1_run0Rows.map Grid.ofRows
private theorem box12076_6_gram1_run0_eq : (box12076_6_gram0_left.bind (run row12076Orientation.signs 5 0xa7b6a6b776baa6b776ba)) = box12076_6_gram1_run0 := by decide +kernel

private theorem box12076_6_gram1_run : box12076_6_gram0_left.bind (run row12076Orientation.signs 5 0xa7b6a6b776baa6b776ba) = box12076_6_gram1_run0 :=
  box12076_6_gram1_run0_eq

def box12076_6_gram1 : Tree 12 := .close 5 0xa7b6a6b776baa6b776ba
private theorem box12076_6_gram1_checked : box12076_6_gram1.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box12076_6_gram1_run (by decide +kernel)

private theorem box12076_6_gram2_run : box12076_6_gram0_right.bind (run row12076Orientation.signs 0 0x0) = box12076_6_gram0_right :=
  run_from_zero row12076Orientation.signs 0 box12076_6_gram0_right

private def box12076_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram0_right 0 0 8 10 (-103378353052798) false).map Grid.toRows)
private def box12076_6_gram2_left : Option (Grid 12) := box12076_6_gram2_leftRows.map Grid.ofRows
private theorem box12076_6_gram2_left_eq : splitChild? row12076Orientation.signs box12076_6_gram0_right 0 0 8 10 (-103378353052798) false = box12076_6_gram2_left := by decide +kernel

private def box12076_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram0_right 0 0 8 10 (-103378353052798) true).map Grid.toRows)
private def box12076_6_gram2_right : Option (Grid 12) := box12076_6_gram2_rightRows.map Grid.ofRows
private theorem box12076_6_gram2_right_eq : splitChild? row12076Orientation.signs box12076_6_gram0_right 0 0 8 10 (-103378353052798) true = box12076_6_gram2_right := by decide +kernel

private theorem box12076_6_gram3_run : box12076_6_gram2_left.bind (run row12076Orientation.signs 0 0x0) = box12076_6_gram2_left :=
  run_from_zero row12076Orientation.signs 0 box12076_6_gram2_left

private def box12076_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram2_left 0 0 6 10 (-66641564686245) false).map Grid.toRows)
private def box12076_6_gram3_left : Option (Grid 12) := box12076_6_gram3_leftRows.map Grid.ofRows
private theorem box12076_6_gram3_left_eq : splitChild? row12076Orientation.signs box12076_6_gram2_left 0 0 6 10 (-66641564686245) false = box12076_6_gram3_left := by decide +kernel

private def box12076_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram2_left 0 0 6 10 (-66641564686245) true).map Grid.toRows)
private def box12076_6_gram3_right : Option (Grid 12) := box12076_6_gram3_rightRows.map Grid.ofRows
private theorem box12076_6_gram3_right_eq : splitChild? row12076Orientation.signs box12076_6_gram2_left 0 0 6 10 (-66641564686245) true = box12076_6_gram3_right := by decide +kernel

private def box12076_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_6_gram3_left.bind (run row12076Orientation.signs 4 0x63baa3b7b3a7a386))).map Grid.toRows)
private def box12076_6_gram4_run0 : Option (Grid 12) := box12076_6_gram4_run0Rows.map Grid.ofRows
private theorem box12076_6_gram4_run0_eq : (box12076_6_gram3_left.bind (run row12076Orientation.signs 4 0x63baa3b7b3a7a386)) = box12076_6_gram4_run0 := by decide +kernel

private theorem box12076_6_gram4_run : box12076_6_gram3_left.bind (run row12076Orientation.signs 4 0x63baa3b7b3a7a386) = box12076_6_gram4_run0 :=
  box12076_6_gram4_run0_eq

def box12076_6_gram4 : Tree 12 := .close 4 0x63baa3b7b3a7a386
private theorem box12076_6_gram4_checked : box12076_6_gram4.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box12076_6_gram4_run (by decide +kernel)

private def box12076_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_6_gram3_right.bind (run row12076Orientation.signs 2 0x76baa896))).map Grid.toRows)
private def box12076_6_gram5_run0 : Option (Grid 12) := box12076_6_gram5_run0Rows.map Grid.ofRows
private theorem box12076_6_gram5_run0_eq : (box12076_6_gram3_right.bind (run row12076Orientation.signs 2 0x76baa896)) = box12076_6_gram5_run0 := by decide +kernel

private theorem box12076_6_gram5_run : box12076_6_gram3_right.bind (run row12076Orientation.signs 2 0x76baa896) = box12076_6_gram5_run0 :=
  box12076_6_gram5_run0_eq

private def box12076_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram5_run0 0 0 8 10 (-137741263038735) false).map Grid.toRows)
private def box12076_6_gram5_left : Option (Grid 12) := box12076_6_gram5_leftRows.map Grid.ofRows
private theorem box12076_6_gram5_left_eq : splitChild? row12076Orientation.signs box12076_6_gram5_run0 0 0 8 10 (-137741263038735) false = box12076_6_gram5_left := by decide +kernel

private def box12076_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram5_run0 0 0 8 10 (-137741263038735) true).map Grid.toRows)
private def box12076_6_gram5_right : Option (Grid 12) := box12076_6_gram5_rightRows.map Grid.ofRows
private theorem box12076_6_gram5_right_eq : splitChild? row12076Orientation.signs box12076_6_gram5_run0 0 0 8 10 (-137741263038735) true = box12076_6_gram5_right := by decide +kernel

private def box12076_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_6_gram5_left.bind (run row12076Orientation.signs 23 0x632063a8a3b7b3a732a6a2856074706476a3a683403174ba43bab4a864a863a86498a3b7b3a782a6a38684a582a5))).map Grid.toRows)
private def box12076_6_gram6_run0 : Option (Grid 12) := box12076_6_gram6_run0Rows.map Grid.ofRows
private theorem box12076_6_gram6_run0_eq : (box12076_6_gram5_left.bind (run row12076Orientation.signs 23 0x632063a8a3b7b3a732a6a2856074706476a3a683403174ba43bab4a864a863a86498a3b7b3a782a6a38684a582a5)) = box12076_6_gram6_run0 := by decide +kernel

private theorem box12076_6_gram6_run : box12076_6_gram5_left.bind (run row12076Orientation.signs 23 0x632063a8a3b7b3a732a6a2856074706476a3a683403174ba43bab4a864a863a86498a3b7b3a782a6a38684a582a5) = box12076_6_gram6_run0 :=
  box12076_6_gram6_run0_eq

def box12076_6_gram6 : Tree 12 := .close 23 0x632063a8a3b7b3a732a6a2856074706476a3a683403174ba43bab4a864a863a86498a3b7b3a782a6a38684a582a5
private theorem box12076_6_gram6_checked : box12076_6_gram6.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box12076_6_gram6_run (by decide +kernel)

private theorem box12076_6_gram7_run : box12076_6_gram5_right.bind (run row12076Orientation.signs 0 0x0) = box12076_6_gram5_right :=
  run_from_zero row12076Orientation.signs 0 box12076_6_gram5_right

private def box12076_6_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram5_right 0 0 6 10 (-43352836386112) false).map Grid.toRows)
private def box12076_6_gram7_left : Option (Grid 12) := box12076_6_gram7_leftRows.map Grid.ofRows
private theorem box12076_6_gram7_left_eq : splitChild? row12076Orientation.signs box12076_6_gram5_right 0 0 6 10 (-43352836386112) false = box12076_6_gram7_left := by decide +kernel

private def box12076_6_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram5_right 0 0 6 10 (-43352836386112) true).map Grid.toRows)
private def box12076_6_gram7_right : Option (Grid 12) := box12076_6_gram7_rightRows.map Grid.ofRows
private theorem box12076_6_gram7_right_eq : splitChild? row12076Orientation.signs box12076_6_gram5_right 0 0 6 10 (-43352836386112) true = box12076_6_gram7_right := by decide +kernel

private def box12076_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_6_gram7_left.bind (run row12076Orientation.signs 8 0xa3b7b3a7b3a6a386a376a67376baa386))).map Grid.toRows)
private def box12076_6_gram8_run0 : Option (Grid 12) := box12076_6_gram8_run0Rows.map Grid.ofRows
private theorem box12076_6_gram8_run0_eq : (box12076_6_gram7_left.bind (run row12076Orientation.signs 8 0xa3b7b3a7b3a6a386a376a67376baa386)) = box12076_6_gram8_run0 := by decide +kernel

private theorem box12076_6_gram8_run : box12076_6_gram7_left.bind (run row12076Orientation.signs 8 0xa3b7b3a7b3a6a386a376a67376baa386) = box12076_6_gram8_run0 :=
  box12076_6_gram8_run0_eq

def box12076_6_gram8 : Tree 12 := .close 8 0xa3b7b3a7b3a6a386a376a67376baa386
private theorem box12076_6_gram8_checked : box12076_6_gram8.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram7_left = true :=
  Tree.checkToFrom_close_eq box12076_6_gram8_run (by decide +kernel)

private def box12076_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_6_gram7_right.bind (run row12076Orientation.signs 4 0xa28597a482a6a986))).map Grid.toRows)
private def box12076_6_gram9_run0 : Option (Grid 12) := box12076_6_gram9_run0Rows.map Grid.ofRows
private theorem box12076_6_gram9_run0_eq : (box12076_6_gram7_right.bind (run row12076Orientation.signs 4 0xa28597a482a6a986)) = box12076_6_gram9_run0 := by decide +kernel

private theorem box12076_6_gram9_run : box12076_6_gram7_right.bind (run row12076Orientation.signs 4 0xa28597a482a6a986) = box12076_6_gram9_run0 :=
  box12076_6_gram9_run0_eq

private def box12076_6_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram9_run0 0 0 8 10 (-120559808045767) false).map Grid.toRows)
private def box12076_6_gram9_left : Option (Grid 12) := box12076_6_gram9_leftRows.map Grid.ofRows
private theorem box12076_6_gram9_left_eq : splitChild? row12076Orientation.signs box12076_6_gram9_run0 0 0 8 10 (-120559808045767) false = box12076_6_gram9_left := by decide +kernel

private def box12076_6_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram9_run0 0 0 8 10 (-120559808045767) true).map Grid.toRows)
private def box12076_6_gram9_right : Option (Grid 12) := box12076_6_gram9_rightRows.map Grid.ofRows
private theorem box12076_6_gram9_right_eq : splitChild? row12076Orientation.signs box12076_6_gram9_run0 0 0 8 10 (-120559808045767) true = box12076_6_gram9_right := by decide +kernel

private def box12076_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_6_gram9_left.bind (run row12076Orientation.signs 17 0x21a661a4a19491a2a19261302130649892a632a6a28584baa3b7b3a782a6a986a386))).map Grid.toRows)
private def box12076_6_gram10_run0 : Option (Grid 12) := box12076_6_gram10_run0Rows.map Grid.ofRows
private theorem box12076_6_gram10_run0_eq : (box12076_6_gram9_left.bind (run row12076Orientation.signs 17 0x21a661a4a19491a2a19261302130649892a632a6a28584baa3b7b3a782a6a986a386)) = box12076_6_gram10_run0 := by decide +kernel

private theorem box12076_6_gram10_run : box12076_6_gram9_left.bind (run row12076Orientation.signs 17 0x21a661a4a19491a2a19261302130649892a632a6a28584baa3b7b3a782a6a986a386) = box12076_6_gram10_run0 :=
  box12076_6_gram10_run0_eq

def box12076_6_gram10 : Tree 12 := .close 17 0x21a661a4a19491a2a19261302130649892a632a6a28584baa3b7b3a782a6a986a386
private theorem box12076_6_gram10_checked : box12076_6_gram10.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram9_left = true :=
  Tree.checkToFrom_close_eq box12076_6_gram10_run (by decide +kernel)

private def box12076_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_6_gram9_right.bind (run row12076Orientation.signs 5 0x729575a887ba97a6a986))).map Grid.toRows)
private def box12076_6_gram11_run0 : Option (Grid 12) := box12076_6_gram11_run0Rows.map Grid.ofRows
private theorem box12076_6_gram11_run0_eq : (box12076_6_gram9_right.bind (run row12076Orientation.signs 5 0x729575a887ba97a6a986)) = box12076_6_gram11_run0 := by decide +kernel

private theorem box12076_6_gram11_run : box12076_6_gram9_right.bind (run row12076Orientation.signs 5 0x729575a887ba97a6a986) = box12076_6_gram11_run0 :=
  box12076_6_gram11_run0_eq

private def box12076_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram11_run0 0 0 6 10 (-31708472236045) false).map Grid.toRows)
private def box12076_6_gram11_left : Option (Grid 12) := box12076_6_gram11_leftRows.map Grid.ofRows
private theorem box12076_6_gram11_left_eq : splitChild? row12076Orientation.signs box12076_6_gram11_run0 0 0 6 10 (-31708472236045) false = box12076_6_gram11_left := by decide +kernel

private def box12076_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram11_run0 0 0 6 10 (-31708472236045) true).map Grid.toRows)
private def box12076_6_gram11_right : Option (Grid 12) := box12076_6_gram11_rightRows.map Grid.ofRows
private theorem box12076_6_gram11_right_eq : splitChild? row12076Orientation.signs box12076_6_gram11_run0 0 0 6 10 (-31708472236045) true = box12076_6_gram11_right := by decide +kernel

private def box12076_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_6_gram11_left.bind (run row12076Orientation.signs 13 0x3210219797a672a632a6a3769174978397ba76bab9a693a6a986))).map Grid.toRows)
private def box12076_6_gram12_run0 : Option (Grid 12) := box12076_6_gram12_run0Rows.map Grid.ofRows
private theorem box12076_6_gram12_run0_eq : (box12076_6_gram11_left.bind (run row12076Orientation.signs 13 0x3210219797a672a632a6a3769174978397ba76bab9a693a6a986)) = box12076_6_gram12_run0 := by decide +kernel

private theorem box12076_6_gram12_run : box12076_6_gram11_left.bind (run row12076Orientation.signs 13 0x3210219797a672a632a6a3769174978397ba76bab9a693a6a986) = box12076_6_gram12_run0 :=
  box12076_6_gram12_run0_eq

def box12076_6_gram12 : Tree 12 := .close 13 0x3210219797a672a632a6a3769174978397ba76bab9a693a6a986
private theorem box12076_6_gram12_checked : box12076_6_gram12.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box12076_6_gram12_run (by decide +kernel)

private def box12076_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_6_gram11_right.bind (run row12076Orientation.signs 24 0x21a6a176a28561a4a194917491a221303210219797a692a682a672a632a6a376a285a19491a276ba64a992a682a6a986))).map Grid.toRows)
private def box12076_6_gram13_run0 : Option (Grid 12) := box12076_6_gram13_run0Rows.map Grid.ofRows
private theorem box12076_6_gram13_run0_eq : (box12076_6_gram11_right.bind (run row12076Orientation.signs 24 0x21a6a176a28561a4a194917491a221303210219797a692a682a672a632a6a376a285a19491a276ba64a992a682a6a986)) = box12076_6_gram13_run0 := by decide +kernel

private theorem box12076_6_gram13_run : box12076_6_gram11_right.bind (run row12076Orientation.signs 24 0x21a6a176a28561a4a194917491a221303210219797a692a682a672a632a6a376a285a19491a276ba64a992a682a6a986) = box12076_6_gram13_run0 :=
  box12076_6_gram13_run0_eq

def box12076_6_gram13 : Tree 12 := .close 24 0x21a6a176a28561a4a194917491a221303210219797a692a682a672a632a6a376a285a19491a276ba64a992a682a6a986
private theorem box12076_6_gram13_checked : box12076_6_gram13.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box12076_6_gram13_run (by decide +kernel)

def box12076_6_gram11 : Tree 12 := .split 5 0x729575a887ba97a6a986 6 10 (-31708472236045) box12076_6_gram12 box12076_6_gram13
private theorem box12076_6_gram11_checked : box12076_6_gram11.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram9_right = true :=
  Tree.checkToFrom_split_eq box12076_6_gram11_run box12076_6_gram11_left_eq box12076_6_gram11_right_eq box12076_6_gram12_checked box12076_6_gram13_checked

def box12076_6_gram9 : Tree 12 := .split 4 0xa28597a482a6a986 8 10 (-120559808045767) box12076_6_gram10 box12076_6_gram11
private theorem box12076_6_gram9_checked : box12076_6_gram9.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram7_right = true :=
  Tree.checkToFrom_split_eq box12076_6_gram9_run box12076_6_gram9_left_eq box12076_6_gram9_right_eq box12076_6_gram10_checked box12076_6_gram11_checked

def box12076_6_gram7 : Tree 12 := .split 0 0x0 6 10 (-43352836386112) box12076_6_gram8 box12076_6_gram9
private theorem box12076_6_gram7_checked : box12076_6_gram7.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram5_right = true :=
  Tree.checkToFrom_split_eq box12076_6_gram7_run box12076_6_gram7_left_eq box12076_6_gram7_right_eq box12076_6_gram8_checked box12076_6_gram9_checked

def box12076_6_gram5 : Tree 12 := .split 2 0x76baa896 8 10 (-137741263038735) box12076_6_gram6 box12076_6_gram7
private theorem box12076_6_gram5_checked : box12076_6_gram5.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box12076_6_gram5_run box12076_6_gram5_left_eq box12076_6_gram5_right_eq box12076_6_gram6_checked box12076_6_gram7_checked

def box12076_6_gram3 : Tree 12 := .split 0 0x0 6 10 (-66641564686245) box12076_6_gram4 box12076_6_gram5
private theorem box12076_6_gram3_checked : box12076_6_gram3.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box12076_6_gram3_run box12076_6_gram3_left_eq box12076_6_gram3_right_eq box12076_6_gram4_checked box12076_6_gram5_checked

private theorem box12076_6_gram14_run : box12076_6_gram2_right.bind (run row12076Orientation.signs 0 0x0) = box12076_6_gram2_right :=
  run_from_zero row12076Orientation.signs 0 box12076_6_gram2_right

private def box12076_6_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram2_right 0 0 6 10 (-66641564686245) false).map Grid.toRows)
private def box12076_6_gram14_left : Option (Grid 12) := box12076_6_gram14_leftRows.map Grid.ofRows
private theorem box12076_6_gram14_left_eq : splitChild? row12076Orientation.signs box12076_6_gram2_right 0 0 6 10 (-66641564686245) false = box12076_6_gram14_left := by decide +kernel

private def box12076_6_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram2_right 0 0 6 10 (-66641564686245) true).map Grid.toRows)
private def box12076_6_gram14_right : Option (Grid 12) := box12076_6_gram14_rightRows.map Grid.ofRows
private theorem box12076_6_gram14_right_eq : splitChild? row12076Orientation.signs box12076_6_gram2_right 0 0 6 10 (-66641564686245) true = box12076_6_gram14_right := by decide +kernel

private def box12076_6_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_6_gram14_left.bind (run row12076Orientation.signs 3 0xa376437676ba))).map Grid.toRows)
private def box12076_6_gram15_run0 : Option (Grid 12) := box12076_6_gram15_run0Rows.map Grid.ofRows
private theorem box12076_6_gram15_run0_eq : (box12076_6_gram14_left.bind (run row12076Orientation.signs 3 0xa376437676ba)) = box12076_6_gram15_run0 := by decide +kernel

private theorem box12076_6_gram15_run : box12076_6_gram14_left.bind (run row12076Orientation.signs 3 0xa376437676ba) = box12076_6_gram15_run0 :=
  box12076_6_gram15_run0_eq

private def box12076_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram15_run0 0 0 8 10 (-61721230569388) false).map Grid.toRows)
private def box12076_6_gram15_left : Option (Grid 12) := box12076_6_gram15_leftRows.map Grid.ofRows
private theorem box12076_6_gram15_left_eq : splitChild? row12076Orientation.signs box12076_6_gram15_run0 0 0 8 10 (-61721230569388) false = box12076_6_gram15_left := by decide +kernel

private def box12076_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram15_run0 0 0 8 10 (-61721230569388) true).map Grid.toRows)
private def box12076_6_gram15_right : Option (Grid 12) := box12076_6_gram15_rightRows.map Grid.ofRows
private theorem box12076_6_gram15_right_eq : splitChild? row12076Orientation.signs box12076_6_gram15_run0 0 0 8 10 (-61721230569388) true = box12076_6_gram15_right := by decide +kernel

private theorem box12076_6_gram16_run : box12076_6_gram15_left.bind (run row12076Orientation.signs 0 0x0) = box12076_6_gram15_left :=
  run_from_zero row12076Orientation.signs 0 box12076_6_gram15_left

private def box12076_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram15_left 0 0 6 10 (-89930292986378) false).map Grid.toRows)
private def box12076_6_gram16_left : Option (Grid 12) := box12076_6_gram16_leftRows.map Grid.ofRows
private theorem box12076_6_gram16_left_eq : splitChild? row12076Orientation.signs box12076_6_gram15_left 0 0 6 10 (-89930292986378) false = box12076_6_gram16_left := by decide +kernel

private def box12076_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram15_left 0 0 6 10 (-89930292986378) true).map Grid.toRows)
private def box12076_6_gram16_right : Option (Grid 12) := box12076_6_gram16_rightRows.map Grid.ofRows
private theorem box12076_6_gram16_right_eq : splitChild? row12076Orientation.signs box12076_6_gram15_left 0 0 6 10 (-89930292986378) true = box12076_6_gram16_right := by decide +kernel

private def box12076_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_6_gram16_left.bind (run row12076Orientation.signs 3 0xa67376baa386))).map Grid.toRows)
private def box12076_6_gram17_run0 : Option (Grid 12) := box12076_6_gram17_run0Rows.map Grid.ofRows
private theorem box12076_6_gram17_run0_eq : (box12076_6_gram16_left.bind (run row12076Orientation.signs 3 0xa67376baa386)) = box12076_6_gram17_run0 := by decide +kernel

private theorem box12076_6_gram17_run : box12076_6_gram16_left.bind (run row12076Orientation.signs 3 0xa67376baa386) = box12076_6_gram17_run0 :=
  box12076_6_gram17_run0_eq

def box12076_6_gram17 : Tree 12 := .close 3 0xa67376baa386
private theorem box12076_6_gram17_checked : box12076_6_gram17.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box12076_6_gram17_run (by decide +kernel)

private def box12076_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_6_gram16_right.bind (run row12076Orientation.signs 17 0x97212130321021979174978397a687a693a672a6a37687a376ba97b6b9a6a986a376))).map Grid.toRows)
private def box12076_6_gram18_run0 : Option (Grid 12) := box12076_6_gram18_run0Rows.map Grid.ofRows
private theorem box12076_6_gram18_run0_eq : (box12076_6_gram16_right.bind (run row12076Orientation.signs 17 0x97212130321021979174978397a687a693a672a6a37687a376ba97b6b9a6a986a376)) = box12076_6_gram18_run0 := by decide +kernel

private theorem box12076_6_gram18_run : box12076_6_gram16_right.bind (run row12076Orientation.signs 17 0x97212130321021979174978397a687a693a672a6a37687a376ba97b6b9a6a986a376) = box12076_6_gram18_run0 :=
  box12076_6_gram18_run0_eq

def box12076_6_gram18 : Tree 12 := .close 17 0x97212130321021979174978397a687a693a672a6a37687a376ba97b6b9a6a986a376
private theorem box12076_6_gram18_checked : box12076_6_gram18.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box12076_6_gram18_run (by decide +kernel)

def box12076_6_gram16 : Tree 12 := .split 0 0x0 6 10 (-89930292986378) box12076_6_gram17 box12076_6_gram18
private theorem box12076_6_gram16_checked : box12076_6_gram16.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box12076_6_gram16_run box12076_6_gram16_left_eq box12076_6_gram16_right_eq box12076_6_gram17_checked box12076_6_gram18_checked

private def box12076_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_6_gram15_right.bind (run row12076Orientation.signs 7 0x403143104031431087ba87a34031))).map Grid.toRows)
private def box12076_6_gram19_run0 : Option (Grid 12) := box12076_6_gram19_run0Rows.map Grid.ofRows
private theorem box12076_6_gram19_run0_eq : (box12076_6_gram15_right.bind (run row12076Orientation.signs 7 0x403143104031431087ba87a34031)) = box12076_6_gram19_run0 := by decide +kernel

private theorem box12076_6_gram19_run : box12076_6_gram15_right.bind (run row12076Orientation.signs 7 0x403143104031431087ba87a34031) = box12076_6_gram19_run0 :=
  box12076_6_gram19_run0_eq

private def box12076_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram19_run0 0 0 6 10 (-89930292986378) false).map Grid.toRows)
private def box12076_6_gram19_left : Option (Grid 12) := box12076_6_gram19_leftRows.map Grid.ofRows
private theorem box12076_6_gram19_left_eq : splitChild? row12076Orientation.signs box12076_6_gram19_run0 0 0 6 10 (-89930292986378) false = box12076_6_gram19_left := by decide +kernel

private def box12076_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram19_run0 0 0 6 10 (-89930292986378) true).map Grid.toRows)
private def box12076_6_gram19_right : Option (Grid 12) := box12076_6_gram19_rightRows.map Grid.ofRows
private theorem box12076_6_gram19_right_eq : splitChild? row12076Orientation.signs box12076_6_gram19_run0 0 0 6 10 (-89930292986378) true = box12076_6_gram19_right := by decide +kernel

private def box12076_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_6_gram19_left.bind (run row12076Orientation.signs 30 0x10a3a063a062603232a1a041a231403121303210a3b7b3a7219797a6b3a672a6a3764376a1949783917276ba97b6b9a697a693a672a6a986a376a263))).map Grid.toRows)
private def box12076_6_gram20_run0 : Option (Grid 12) := box12076_6_gram20_run0Rows.map Grid.ofRows
private theorem box12076_6_gram20_run0_eq : (box12076_6_gram19_left.bind (run row12076Orientation.signs 30 0x10a3a063a062603232a1a041a231403121303210a3b7b3a7219797a6b3a672a6a3764376a1949783917276ba97b6b9a697a693a672a6a986a376a263)) = box12076_6_gram20_run0 := by decide +kernel

private theorem box12076_6_gram20_run : box12076_6_gram19_left.bind (run row12076Orientation.signs 30 0x10a3a063a062603232a1a041a231403121303210a3b7b3a7219797a6b3a672a6a3764376a1949783917276ba97b6b9a697a693a672a6a986a376a263) = box12076_6_gram20_run0 :=
  box12076_6_gram20_run0_eq

def box12076_6_gram20 : Tree 12 := .close 30 0x10a3a063a062603232a1a041a231403121303210a3b7b3a7219797a6b3a672a6a3764376a1949783917276ba97b6b9a697a693a672a6a986a376a263
private theorem box12076_6_gram20_checked : box12076_6_gram20.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box12076_6_gram20_run (by decide +kernel)

private def box12076_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_6_gram19_right.bind (run row12076Orientation.signs 10 0x617461726471723072a661a4706476ba64a9a986))).map Grid.toRows)
private def box12076_6_gram21_run0 : Option (Grid 12) := box12076_6_gram21_run0Rows.map Grid.ofRows
private theorem box12076_6_gram21_run0_eq : (box12076_6_gram19_right.bind (run row12076Orientation.signs 10 0x617461726471723072a661a4706476ba64a9a986)) = box12076_6_gram21_run0 := by decide +kernel

private theorem box12076_6_gram21_run : box12076_6_gram19_right.bind (run row12076Orientation.signs 10 0x617461726471723072a661a4706476ba64a9a986) = box12076_6_gram21_run0 :=
  box12076_6_gram21_run0_eq

def box12076_6_gram21 : Tree 12 := .close 10 0x617461726471723072a661a4706476ba64a9a986
private theorem box12076_6_gram21_checked : box12076_6_gram21.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box12076_6_gram21_run (by decide +kernel)

def box12076_6_gram19 : Tree 12 := .split 7 0x403143104031431087ba87a34031 6 10 (-89930292986378) box12076_6_gram20 box12076_6_gram21
private theorem box12076_6_gram19_checked : box12076_6_gram19.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box12076_6_gram19_run box12076_6_gram19_left_eq box12076_6_gram19_right_eq box12076_6_gram20_checked box12076_6_gram21_checked

def box12076_6_gram15 : Tree 12 := .split 3 0xa376437676ba 8 10 (-61721230569388) box12076_6_gram16 box12076_6_gram19
private theorem box12076_6_gram15_checked : box12076_6_gram15.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram14_left = true :=
  Tree.checkToFrom_split_eq box12076_6_gram15_run box12076_6_gram15_left_eq box12076_6_gram15_right_eq box12076_6_gram16_checked box12076_6_gram19_checked

private theorem box12076_6_gram22_run : box12076_6_gram14_right.bind (run row12076Orientation.signs 0 0x0) = box12076_6_gram14_right :=
  run_from_zero row12076Orientation.signs 0 box12076_6_gram14_right

private def box12076_6_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram14_right 0 0 8 10 (-61721230569388) false).map Grid.toRows)
private def box12076_6_gram22_left : Option (Grid 12) := box12076_6_gram22_leftRows.map Grid.ofRows
private theorem box12076_6_gram22_left_eq : splitChild? row12076Orientation.signs box12076_6_gram14_right 0 0 8 10 (-61721230569388) false = box12076_6_gram22_left := by decide +kernel

private def box12076_6_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram14_right 0 0 8 10 (-61721230569388) true).map Grid.toRows)
private def box12076_6_gram22_right : Option (Grid 12) := box12076_6_gram22_rightRows.map Grid.ofRows
private theorem box12076_6_gram22_right_eq : splitChild? row12076Orientation.signs box12076_6_gram14_right 0 0 8 10 (-61721230569388) true = box12076_6_gram22_right := by decide +kernel

private theorem box12076_6_gram23_run : box12076_6_gram22_left.bind (run row12076Orientation.signs 0 0x0) = box12076_6_gram22_left :=
  run_from_zero row12076Orientation.signs 0 box12076_6_gram22_left

private def box12076_6_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram22_left 0 0 6 10 (-43352836386112) false).map Grid.toRows)
private def box12076_6_gram23_left : Option (Grid 12) := box12076_6_gram23_leftRows.map Grid.ofRows
private theorem box12076_6_gram23_left_eq : splitChild? row12076Orientation.signs box12076_6_gram22_left 0 0 6 10 (-43352836386112) false = box12076_6_gram23_left := by decide +kernel

private def box12076_6_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram22_left 0 0 6 10 (-43352836386112) true).map Grid.toRows)
private def box12076_6_gram23_right : Option (Grid 12) := box12076_6_gram23_rightRows.map Grid.ofRows
private theorem box12076_6_gram23_right_eq : splitChild? row12076Orientation.signs box12076_6_gram22_left 0 0 6 10 (-43352836386112) true = box12076_6_gram23_right := by decide +kernel

private def box12076_6_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_6_gram23_left.bind (run row12076Orientation.signs 15 0xa69464a364704310706440314310403143104031a376437676ba64a9a986))).map Grid.toRows)
private def box12076_6_gram24_run0 : Option (Grid 12) := box12076_6_gram24_run0Rows.map Grid.ofRows
private theorem box12076_6_gram24_run0_eq : (box12076_6_gram23_left.bind (run row12076Orientation.signs 15 0xa69464a364704310706440314310403143104031a376437676ba64a9a986)) = box12076_6_gram24_run0 := by decide +kernel

private theorem box12076_6_gram24_run : box12076_6_gram23_left.bind (run row12076Orientation.signs 15 0xa69464a364704310706440314310403143104031a376437676ba64a9a986) = box12076_6_gram24_run0 :=
  box12076_6_gram24_run0_eq

def box12076_6_gram24 : Tree 12 := .close 15 0xa69464a364704310706440314310403143104031a376437676ba64a9a986
private theorem box12076_6_gram24_checked : box12076_6_gram24.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram23_left = true :=
  Tree.checkToFrom_close_eq box12076_6_gram24_run (by decide +kernel)

private theorem box12076_6_gram25_run : box12076_6_gram23_right.bind (run row12076Orientation.signs 0 0x0) = box12076_6_gram23_right :=
  run_from_zero row12076Orientation.signs 0 box12076_6_gram23_right

private def box12076_6_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram23_right 0 0 8 10 (-82549791811093) false).map Grid.toRows)
private def box12076_6_gram25_left : Option (Grid 12) := box12076_6_gram25_leftRows.map Grid.ofRows
private theorem box12076_6_gram25_left_eq : splitChild? row12076Orientation.signs box12076_6_gram23_right 0 0 8 10 (-82549791811093) false = box12076_6_gram25_left := by decide +kernel

private def box12076_6_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram23_right 0 0 8 10 (-82549791811093) true).map Grid.toRows)
private def box12076_6_gram25_right : Option (Grid 12) := box12076_6_gram25_rightRows.map Grid.ofRows
private theorem box12076_6_gram25_right_eq : splitChild? row12076Orientation.signs box12076_6_gram23_right 0 0 8 10 (-82549791811093) true = box12076_6_gram25_right := by decide +kernel

private def box12076_6_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_6_gram25_left.bind (run row12076Orientation.signs 4 0x75a887ba64a9a986))).map Grid.toRows)
private def box12076_6_gram26_run0 : Option (Grid 12) := box12076_6_gram26_run0Rows.map Grid.ofRows
private theorem box12076_6_gram26_run0_eq : (box12076_6_gram25_left.bind (run row12076Orientation.signs 4 0x75a887ba64a9a986)) = box12076_6_gram26_run0 := by decide +kernel

private theorem box12076_6_gram26_run : box12076_6_gram25_left.bind (run row12076Orientation.signs 4 0x75a887ba64a9a986) = box12076_6_gram26_run0 :=
  box12076_6_gram26_run0_eq

private def box12076_6_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram26_run0 0 0 6 10 (-31708472236045) false).map Grid.toRows)
private def box12076_6_gram26_left : Option (Grid 12) := box12076_6_gram26_leftRows.map Grid.ofRows
private theorem box12076_6_gram26_left_eq : splitChild? row12076Orientation.signs box12076_6_gram26_run0 0 0 6 10 (-31708472236045) false = box12076_6_gram26_left := by decide +kernel

private def box12076_6_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram26_run0 0 0 6 10 (-31708472236045) true).map Grid.toRows)
private def box12076_6_gram26_right : Option (Grid 12) := box12076_6_gram26_rightRows.map Grid.ofRows
private theorem box12076_6_gram26_right_eq : splitChild? row12076Orientation.signs box12076_6_gram26_run0 0 0 6 10 (-31708472236045) true = box12076_6_gram26_right := by decide +kernel

private def box12076_6_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_6_gram26_left.bind (run row12076Orientation.signs 16 0x21a6a186a17621767295a28561749764647197ba76ba64a9b9a682a6a98661a4))).map Grid.toRows)
private def box12076_6_gram27_run0 : Option (Grid 12) := box12076_6_gram27_run0Rows.map Grid.ofRows
private theorem box12076_6_gram27_run0_eq : (box12076_6_gram26_left.bind (run row12076Orientation.signs 16 0x21a6a186a17621767295a28561749764647197ba76ba64a9b9a682a6a98661a4)) = box12076_6_gram27_run0 := by decide +kernel

private theorem box12076_6_gram27_run : box12076_6_gram26_left.bind (run row12076Orientation.signs 16 0x21a6a186a17621767295a28561749764647197ba76ba64a9b9a682a6a98661a4) = box12076_6_gram27_run0 :=
  box12076_6_gram27_run0_eq

def box12076_6_gram27 : Tree 12 := .close 16 0x21a6a186a17621767295a28561749764647197ba76ba64a9b9a682a6a98661a4
private theorem box12076_6_gram27_checked : box12076_6_gram27.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram26_left = true :=
  Tree.checkToFrom_close_eq box12076_6_gram27_run (by decide +kernel)

private def box12076_6_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_6_gram26_right.bind (run row12076Orientation.signs 10 0x3120219797a672a67295917497ba76bab9a6a986))).map Grid.toRows)
private def box12076_6_gram28_run0 : Option (Grid 12) := box12076_6_gram28_run0Rows.map Grid.ofRows
private theorem box12076_6_gram28_run0_eq : (box12076_6_gram26_right.bind (run row12076Orientation.signs 10 0x3120219797a672a67295917497ba76bab9a6a986)) = box12076_6_gram28_run0 := by decide +kernel

private theorem box12076_6_gram28_run : box12076_6_gram26_right.bind (run row12076Orientation.signs 10 0x3120219797a672a67295917497ba76bab9a6a986) = box12076_6_gram28_run0 :=
  box12076_6_gram28_run0_eq

def box12076_6_gram28 : Tree 12 := .close 10 0x3120219797a672a67295917497ba76bab9a6a986
private theorem box12076_6_gram28_checked : box12076_6_gram28.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram26_right = true :=
  Tree.checkToFrom_close_eq box12076_6_gram28_run (by decide +kernel)

def box12076_6_gram26 : Tree 12 := .split 4 0x75a887ba64a9a986 6 10 (-31708472236045) box12076_6_gram27 box12076_6_gram28
private theorem box12076_6_gram26_checked : box12076_6_gram26.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram25_left = true :=
  Tree.checkToFrom_split_eq box12076_6_gram26_run box12076_6_gram26_left_eq box12076_6_gram26_right_eq box12076_6_gram27_checked box12076_6_gram28_checked

private def box12076_6_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_6_gram25_right.bind (run row12076Orientation.signs 12 0x97212130321021977295917475a891a497ba87bab9a6a986))).map Grid.toRows)
private def box12076_6_gram29_run0 : Option (Grid 12) := box12076_6_gram29_run0Rows.map Grid.ofRows
private theorem box12076_6_gram29_run0_eq : (box12076_6_gram25_right.bind (run row12076Orientation.signs 12 0x97212130321021977295917475a891a497ba87bab9a6a986)) = box12076_6_gram29_run0 := by decide +kernel

private theorem box12076_6_gram29_run : box12076_6_gram25_right.bind (run row12076Orientation.signs 12 0x97212130321021977295917475a891a497ba87bab9a6a986) = box12076_6_gram29_run0 :=
  box12076_6_gram29_run0_eq

def box12076_6_gram29 : Tree 12 := .close 12 0x97212130321021977295917475a891a497ba87bab9a6a986
private theorem box12076_6_gram29_checked : box12076_6_gram29.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram25_right = true :=
  Tree.checkToFrom_close_eq box12076_6_gram29_run (by decide +kernel)

def box12076_6_gram25 : Tree 12 := .split 0 0x0 8 10 (-82549791811093) box12076_6_gram26 box12076_6_gram29
private theorem box12076_6_gram25_checked : box12076_6_gram25.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram23_right = true :=
  Tree.checkToFrom_split_eq box12076_6_gram25_run box12076_6_gram25_left_eq box12076_6_gram25_right_eq box12076_6_gram26_checked box12076_6_gram29_checked

def box12076_6_gram23 : Tree 12 := .split 0 0x0 6 10 (-43352836386112) box12076_6_gram24 box12076_6_gram25
private theorem box12076_6_gram23_checked : box12076_6_gram23.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram22_left = true :=
  Tree.checkToFrom_split_eq box12076_6_gram23_run box12076_6_gram23_left_eq box12076_6_gram23_right_eq box12076_6_gram24_checked box12076_6_gram25_checked

private def box12076_6_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_6_gram22_right.bind (run row12076Orientation.signs 10 0x97baa96464a975a8a96487ba64a9b9a6a98687a3))).map Grid.toRows)
private def box12076_6_gram30_run0 : Option (Grid 12) := box12076_6_gram30_run0Rows.map Grid.ofRows
private theorem box12076_6_gram30_run0_eq : (box12076_6_gram22_right.bind (run row12076Orientation.signs 10 0x97baa96464a975a8a96487ba64a9b9a6a98687a3)) = box12076_6_gram30_run0 := by decide +kernel

private theorem box12076_6_gram30_run : box12076_6_gram22_right.bind (run row12076Orientation.signs 10 0x97baa96464a975a8a96487ba64a9b9a6a98687a3) = box12076_6_gram30_run0 :=
  box12076_6_gram30_run0_eq

private def box12076_6_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram30_run0 0 0 6 10 (-43352836386112) false).map Grid.toRows)
private def box12076_6_gram30_left : Option (Grid 12) := box12076_6_gram30_leftRows.map Grid.ofRows
private theorem box12076_6_gram30_left_eq : splitChild? row12076Orientation.signs box12076_6_gram30_run0 0 0 6 10 (-43352836386112) false = box12076_6_gram30_left := by decide +kernel

private def box12076_6_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12076Orientation.signs box12076_6_gram30_run0 0 0 6 10 (-43352836386112) true).map Grid.toRows)
private def box12076_6_gram30_right : Option (Grid 12) := box12076_6_gram30_rightRows.map Grid.ofRows
private theorem box12076_6_gram30_right_eq : splitChild? row12076Orientation.signs box12076_6_gram30_run0 0 0 6 10 (-43352836386112) true = box12076_6_gram30_right := by decide +kernel

private def box12076_6_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_6_gram30_left.bind (run row12076Orientation.signs 6 0x304143a6a37676ba64a9a986))).map Grid.toRows)
private def box12076_6_gram31_run0 : Option (Grid 12) := box12076_6_gram31_run0Rows.map Grid.ofRows
private theorem box12076_6_gram31_run0_eq : (box12076_6_gram30_left.bind (run row12076Orientation.signs 6 0x304143a6a37676ba64a9a986)) = box12076_6_gram31_run0 := by decide +kernel

private theorem box12076_6_gram31_run : box12076_6_gram30_left.bind (run row12076Orientation.signs 6 0x304143a6a37676ba64a9a986) = box12076_6_gram31_run0 :=
  box12076_6_gram31_run0_eq

def box12076_6_gram31 : Tree 12 := .close 6 0x304143a6a37676ba64a9a986
private theorem box12076_6_gram31_checked : box12076_6_gram31.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram30_left = true :=
  Tree.checkToFrom_close_eq box12076_6_gram31_run (by decide +kernel)

private def box12076_6_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12076_6_gram30_right.bind (run row12076Orientation.signs 14 0x61a7619771a6a19461949174917297ba76ba64a9b9a6a9867295a964))).map Grid.toRows)
private def box12076_6_gram32_run0 : Option (Grid 12) := box12076_6_gram32_run0Rows.map Grid.ofRows
private theorem box12076_6_gram32_run0_eq : (box12076_6_gram30_right.bind (run row12076Orientation.signs 14 0x61a7619771a6a19461949174917297ba76ba64a9b9a6a9867295a964)) = box12076_6_gram32_run0 := by decide +kernel

private theorem box12076_6_gram32_run : box12076_6_gram30_right.bind (run row12076Orientation.signs 14 0x61a7619771a6a19461949174917297ba76ba64a9b9a6a9867295a964) = box12076_6_gram32_run0 :=
  box12076_6_gram32_run0_eq

def box12076_6_gram32 : Tree 12 := .close 14 0x61a7619771a6a19461949174917297ba76ba64a9b9a6a9867295a964
private theorem box12076_6_gram32_checked : box12076_6_gram32.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram30_right = true :=
  Tree.checkToFrom_close_eq box12076_6_gram32_run (by decide +kernel)

def box12076_6_gram30 : Tree 12 := .split 10 0x97baa96464a975a8a96487ba64a9b9a6a98687a3 6 10 (-43352836386112) box12076_6_gram31 box12076_6_gram32
private theorem box12076_6_gram30_checked : box12076_6_gram30.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram22_right = true :=
  Tree.checkToFrom_split_eq box12076_6_gram30_run box12076_6_gram30_left_eq box12076_6_gram30_right_eq box12076_6_gram31_checked box12076_6_gram32_checked

def box12076_6_gram22 : Tree 12 := .split 0 0x0 8 10 (-61721230569388) box12076_6_gram23 box12076_6_gram30
private theorem box12076_6_gram22_checked : box12076_6_gram22.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram14_right = true :=
  Tree.checkToFrom_split_eq box12076_6_gram22_run box12076_6_gram22_left_eq box12076_6_gram22_right_eq box12076_6_gram23_checked box12076_6_gram30_checked

def box12076_6_gram14 : Tree 12 := .split 0 0x0 6 10 (-66641564686245) box12076_6_gram15 box12076_6_gram22
private theorem box12076_6_gram14_checked : box12076_6_gram14.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box12076_6_gram14_run box12076_6_gram14_left_eq box12076_6_gram14_right_eq box12076_6_gram15_checked box12076_6_gram22_checked

def box12076_6_gram2 : Tree 12 := .split 0 0x0 8 10 (-103378353052798) box12076_6_gram3 box12076_6_gram14
private theorem box12076_6_gram2_checked : box12076_6_gram2.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box12076_6_gram2_run box12076_6_gram2_left_eq box12076_6_gram2_right_eq box12076_6_gram3_checked box12076_6_gram14_checked

def box12076_6_gram0 : Tree 12 := .split 10 0x2130a3b7b3a7603232606130a3b7b3a772636032 6 10 (-113219021286511) box12076_6_gram1 box12076_6_gram2
private theorem box12076_6_gram0_checked : box12076_6_gram0.checkToFrom row12076Orientation.signs (fun _ => false) box12076_6_start = true :=
  Tree.checkToFrom_split_eq box12076_6_gram0_run box12076_6_gram0_left_eq box12076_6_gram0_right_eq box12076_6_gram1_checked box12076_6_gram2_checked

def box12076_6 : CoherenceTree 12 := .box box12076_6_gram0

theorem box12076_6_checked : box12076_6.withAngles row12076Pattern row12076Orientation.signs row12076Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12076Pattern) (s := row12076Orientation.signs) (cuts := row12076Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box12076_6_gram0)
    box12076_6_start_eq box12076_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
