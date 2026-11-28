module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part22.Row11070Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11070 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11070_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11070Pattern row11070Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box11070_6_start : Option (Grid 12) := box11070_6_startRows.map Grid.ofRows
private theorem box11070_6_start_eq : (some (angleStart row11070Pattern row11070Cuts (206004498580110, 206373934487043))) = box11070_6_start := by decide +kernel

private def box11070_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_6_start.bind (run row11070Orientation.signs 2 0x2140a6b9))).map Grid.toRows)
private def box11070_6_gram0_run0 : Option (Grid 12) := box11070_6_gram0_run0Rows.map Grid.ofRows
private theorem box11070_6_gram0_run0_eq : (box11070_6_start.bind (run row11070Orientation.signs 2 0x2140a6b9)) = box11070_6_gram0_run0 := by decide +kernel

private theorem box11070_6_gram0_run : box11070_6_start.bind (run row11070Orientation.signs 2 0x2140a6b9) = box11070_6_gram0_run0 :=
  box11070_6_gram0_run0_eq

private def box11070_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_6_gram0_run0 0 0 4 5 (113219021286510) false).map Grid.toRows)
private def box11070_6_gram0_left : Option (Grid 12) := box11070_6_gram0_leftRows.map Grid.ofRows
private theorem box11070_6_gram0_left_eq : splitChild? row11070Orientation.signs box11070_6_gram0_run0 0 0 4 5 (113219021286510) false = box11070_6_gram0_left := by decide +kernel

private def box11070_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_6_gram0_run0 0 0 4 5 (113219021286510) true).map Grid.toRows)
private def box11070_6_gram0_right : Option (Grid 12) := box11070_6_gram0_rightRows.map Grid.ofRows
private theorem box11070_6_gram0_right_eq : splitChild? row11070Orientation.signs box11070_6_gram0_run0 0 0 4 5 (113219021286510) true = box11070_6_gram0_right := by decide +kernel

private theorem box11070_6_gram1_run : box11070_6_gram0_left.bind (run row11070Orientation.signs 0 0x0) = box11070_6_gram0_left :=
  run_from_zero row11070Orientation.signs 0 box11070_6_gram0_left

private def box11070_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_6_gram0_left 0 0 6 10 (-125815610414991) false).map Grid.toRows)
private def box11070_6_gram1_left : Option (Grid 12) := box11070_6_gram1_leftRows.map Grid.ofRows
private theorem box11070_6_gram1_left_eq : splitChild? row11070Orientation.signs box11070_6_gram0_left 0 0 6 10 (-125815610414991) false = box11070_6_gram1_left := by decide +kernel

private def box11070_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_6_gram0_left 0 0 6 10 (-125815610414991) true).map Grid.toRows)
private def box11070_6_gram1_right : Option (Grid 12) := box11070_6_gram1_rightRows.map Grid.ofRows
private theorem box11070_6_gram1_right_eq : splitChild? row11070Orientation.signs box11070_6_gram0_left 0 0 6 10 (-125815610414991) true = box11070_6_gram1_right := by decide +kernel

private theorem box11070_6_gram2_run : box11070_6_gram1_left.bind (run row11070Orientation.signs 0 0x0) = box11070_6_gram1_left :=
  run_from_zero row11070Orientation.signs 0 box11070_6_gram1_left

private def box11070_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_6_gram1_left 0 0 4 5 (66641564686244) false).map Grid.toRows)
private def box11070_6_gram2_left : Option (Grid 12) := box11070_6_gram2_leftRows.map Grid.ofRows
private theorem box11070_6_gram2_left_eq : splitChild? row11070Orientation.signs box11070_6_gram1_left 0 0 4 5 (66641564686244) false = box11070_6_gram2_left := by decide +kernel

private def box11070_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_6_gram1_left 0 0 4 5 (66641564686244) true).map Grid.toRows)
private def box11070_6_gram2_right : Option (Grid 12) := box11070_6_gram2_rightRows.map Grid.ofRows
private theorem box11070_6_gram2_right_eq : splitChild? row11070Orientation.signs box11070_6_gram1_left 0 0 4 5 (66641564686244) true = box11070_6_gram2_right := by decide +kernel

private def box11070_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_6_gram2_left.bind (run row11070Orientation.signs 1 0x65a4))).map Grid.toRows)
private def box11070_6_gram3_run0 : Option (Grid 12) := box11070_6_gram3_run0Rows.map Grid.ofRows
private theorem box11070_6_gram3_run0_eq : (box11070_6_gram2_left.bind (run row11070Orientation.signs 1 0x65a4)) = box11070_6_gram3_run0 := by decide +kernel

private theorem box11070_6_gram3_run : box11070_6_gram2_left.bind (run row11070Orientation.signs 1 0x65a4) = box11070_6_gram3_run0 :=
  box11070_6_gram3_run0_eq

private def box11070_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_6_gram3_run0 0 0 6 10 (-166094772451017) false).map Grid.toRows)
private def box11070_6_gram3_left : Option (Grid 12) := box11070_6_gram3_leftRows.map Grid.ofRows
private theorem box11070_6_gram3_left_eq : splitChild? row11070Orientation.signs box11070_6_gram3_run0 0 0 6 10 (-166094772451017) false = box11070_6_gram3_left := by decide +kernel

private def box11070_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_6_gram3_run0 0 0 6 10 (-166094772451017) true).map Grid.toRows)
private def box11070_6_gram3_right : Option (Grid 12) := box11070_6_gram3_rightRows.map Grid.ofRows
private theorem box11070_6_gram3_right_eq : splitChild? row11070Orientation.signs box11070_6_gram3_run0 0 0 6 10 (-166094772451017) true = box11070_6_gram3_right := by decide +kernel

private def box11070_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_6_gram3_left.bind (run row11070Orientation.signs 6 0x869484a2849686a582a5a264))).map Grid.toRows)
private def box11070_6_gram4_run0 : Option (Grid 12) := box11070_6_gram4_run0Rows.map Grid.ofRows
private theorem box11070_6_gram4_run0_eq : (box11070_6_gram3_left.bind (run row11070Orientation.signs 6 0x869484a2849686a582a5a264)) = box11070_6_gram4_run0 := by decide +kernel

private theorem box11070_6_gram4_run : box11070_6_gram3_left.bind (run row11070Orientation.signs 6 0x869484a2849686a582a5a264) = box11070_6_gram4_run0 :=
  box11070_6_gram4_run0_eq

def box11070_6_gram4 : Tree 12 := .close 6 0x869484a2849686a582a5a264
private theorem box11070_6_gram4_checked : box11070_6_gram4.checkToFrom row11070Orientation.signs (fun _ => false) box11070_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box11070_6_gram4_run (by decide +kernel)

private def box11070_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_6_gram3_right.bind (run row11070Orientation.signs 5 0x8694b4a984a992a6a964))).map Grid.toRows)
private def box11070_6_gram5_run0 : Option (Grid 12) := box11070_6_gram5_run0Rows.map Grid.ofRows
private theorem box11070_6_gram5_run0_eq : (box11070_6_gram3_right.bind (run row11070Orientation.signs 5 0x8694b4a984a992a6a964)) = box11070_6_gram5_run0 := by decide +kernel

private theorem box11070_6_gram5_run : box11070_6_gram3_right.bind (run row11070Orientation.signs 5 0x8694b4a984a992a6a964) = box11070_6_gram5_run0 :=
  box11070_6_gram5_run0_eq

private def box11070_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_6_gram5_run0 0 0 4 5 (43352836386111) false).map Grid.toRows)
private def box11070_6_gram5_left : Option (Grid 12) := box11070_6_gram5_leftRows.map Grid.ofRows
private theorem box11070_6_gram5_left_eq : splitChild? row11070Orientation.signs box11070_6_gram5_run0 0 0 4 5 (43352836386111) false = box11070_6_gram5_left := by decide +kernel

private def box11070_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_6_gram5_run0 0 0 4 5 (43352836386111) true).map Grid.toRows)
private def box11070_6_gram5_right : Option (Grid 12) := box11070_6_gram5_rightRows.map Grid.ofRows
private theorem box11070_6_gram5_right_eq : splitChild? row11070Orientation.signs box11070_6_gram5_run0 0 0 4 5 (43352836386111) true = box11070_6_gram5_right := by decide +kernel

private def box11070_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_6_gram5_left.bind (run row11070Orientation.signs 5 0x975474baa76565a49564))).map Grid.toRows)
private def box11070_6_gram6_run0 : Option (Grid 12) := box11070_6_gram6_run0Rows.map Grid.ofRows
private theorem box11070_6_gram6_run0_eq : (box11070_6_gram5_left.bind (run row11070Orientation.signs 5 0x975474baa76565a49564)) = box11070_6_gram6_run0 := by decide +kernel

private theorem box11070_6_gram6_run : box11070_6_gram5_left.bind (run row11070Orientation.signs 5 0x975474baa76565a49564) = box11070_6_gram6_run0 :=
  box11070_6_gram6_run0_eq

private def box11070_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_6_gram6_run0 0 0 6 10 (-145955191433004) false).map Grid.toRows)
private def box11070_6_gram6_left : Option (Grid 12) := box11070_6_gram6_leftRows.map Grid.ofRows
private theorem box11070_6_gram6_left_eq : splitChild? row11070Orientation.signs box11070_6_gram6_run0 0 0 6 10 (-145955191433004) false = box11070_6_gram6_left := by decide +kernel

private def box11070_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_6_gram6_run0 0 0 6 10 (-145955191433004) true).map Grid.toRows)
private def box11070_6_gram6_right : Option (Grid 12) := box11070_6_gram6_rightRows.map Grid.ofRows
private theorem box11070_6_gram6_right_eq : splitChild? row11070Orientation.signs box11070_6_gram6_run0 0 0 6 10 (-145955191433004) true = box11070_6_gram6_right := by decide +kernel

private def box11070_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_6_gram6_left.bind (run row11070Orientation.signs 13 0x97859564874297ba74bab4a9b9a6b4a6849686a5a76565a4a964))).map Grid.toRows)
private def box11070_6_gram7_run0 : Option (Grid 12) := box11070_6_gram7_run0Rows.map Grid.ofRows
private theorem box11070_6_gram7_run0_eq : (box11070_6_gram6_left.bind (run row11070Orientation.signs 13 0x97859564874297ba74bab4a9b9a6b4a6849686a5a76565a4a964)) = box11070_6_gram7_run0 := by decide +kernel

private theorem box11070_6_gram7_run : box11070_6_gram6_left.bind (run row11070Orientation.signs 13 0x97859564874297ba74bab4a9b9a6b4a6849686a5a76565a4a964) = box11070_6_gram7_run0 :=
  box11070_6_gram7_run0_eq

def box11070_6_gram7 : Tree 12 := .close 13 0x97859564874297ba74bab4a9b9a6b4a6849686a5a76565a4a964
private theorem box11070_6_gram7_checked : box11070_6_gram7.checkToFrom row11070Orientation.signs (fun _ => false) box11070_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box11070_6_gram7_run (by decide +kernel)

private def box11070_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_6_gram6_right.bind (run row11070Orientation.signs 16 0xa897a8b6a7b6b89697857685b875b5a4b564876197ba76ba86a9b9a6b4a6a964))).map Grid.toRows)
private def box11070_6_gram8_run0 : Option (Grid 12) := box11070_6_gram8_run0Rows.map Grid.ofRows
private theorem box11070_6_gram8_run0_eq : (box11070_6_gram6_right.bind (run row11070Orientation.signs 16 0xa897a8b6a7b6b89697857685b875b5a4b564876197ba76ba86a9b9a6b4a6a964)) = box11070_6_gram8_run0 := by decide +kernel

private theorem box11070_6_gram8_run : box11070_6_gram6_right.bind (run row11070Orientation.signs 16 0xa897a8b6a7b6b89697857685b875b5a4b564876197ba76ba86a9b9a6b4a6a964) = box11070_6_gram8_run0 :=
  box11070_6_gram8_run0_eq

def box11070_6_gram8 : Tree 12 := .close 16 0xa897a8b6a7b6b89697857685b875b5a4b564876197ba76ba86a9b9a6b4a6a964
private theorem box11070_6_gram8_checked : box11070_6_gram8.checkToFrom row11070Orientation.signs (fun _ => false) box11070_6_gram6_right = true :=
  Tree.checkToFrom_close_eq box11070_6_gram8_run (by decide +kernel)

def box11070_6_gram6 : Tree 12 := .split 5 0x975474baa76565a49564 6 10 (-145955191433004) box11070_6_gram7 box11070_6_gram8
private theorem box11070_6_gram6_checked : box11070_6_gram6.checkToFrom row11070Orientation.signs (fun _ => false) box11070_6_gram5_left = true :=
  Tree.checkToFrom_split_eq box11070_6_gram6_run box11070_6_gram6_left_eq box11070_6_gram6_right_eq box11070_6_gram7_checked box11070_6_gram8_checked

private def box11070_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_6_gram5_right.bind (run row11070Orientation.signs 32 0xa27121303210a7b972a9a297a7b697857685a254a154a74251427432876143212130321097ba76ba86a9429686942174a742743243212130321092a874a582a584752174a25487a2a7427421213043103210429674a52174a752742140212130321092a882a5a25421303210429621749564975492a874a582a5a765746565a4a254))).map Grid.toRows)
private def box11070_6_gram9_run0 : Option (Grid 12) := box11070_6_gram9_run0Rows.map Grid.ofRows
private theorem box11070_6_gram9_run0_eq : (box11070_6_gram5_right.bind (run row11070Orientation.signs 32 0xa27121303210a7b972a9a297a7b697857685a254a154a74251427432876143212130321097ba76ba86a9429686942174a742743243212130321092a874a582a584752174a25487a2a7427421213043103210429674a52174a752742140212130321092a882a5a25421303210429621749564975492a874a582a5a765746565a4a254)) = box11070_6_gram9_run0 := by decide +kernel

private def box11070_6_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_6_gram9_run0.bind (run row11070Orientation.signs 32 0xa27121303210a7b972a9a297a7b697857685a254a154a74251427432876143212130321097ba76ba86a9429686942174a742743243212130321092a874a582a58475))).map Grid.toRows)
private def box11070_6_gram9_run32 : Option (Grid 12) := box11070_6_gram9_run32Rows.map Grid.ofRows
private theorem box11070_6_gram9_run32_eq : (box11070_6_gram9_run0.bind (run row11070Orientation.signs 32 0xa27121303210a7b972a9a297a7b697857685a254a154a74251427432876143212130321097ba76ba86a9429686942174a742743243212130321092a874a582a58475)) = box11070_6_gram9_run32 := by decide +kernel

private def box11070_6_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_6_gram9_run32.bind (run row11070Orientation.signs 1 0xa271))).map Grid.toRows)
private def box11070_6_gram9_run64 : Option (Grid 12) := box11070_6_gram9_run64Rows.map Grid.ofRows
private theorem box11070_6_gram9_run64_eq : (box11070_6_gram9_run32.bind (run row11070Orientation.signs 1 0xa271)) = box11070_6_gram9_run64 := by decide +kernel

private theorem box11070_6_gram9_run : box11070_6_gram5_right.bind (run row11070Orientation.signs 65 0xa27121303210a7b972a9a297a7b697857685a254a154a74251427432876143212130321097ba76ba86a9429686942174a742743243212130321092a874a582a584752174a25487a2a7427421213043103210429674a52174a752742140212130321092a882a5a25421303210429621749564975492a874a582a5a765746565a4a254) = box11070_6_gram9_run64 :=
  run_from_eq row11070Orientation.signs 32 33 0xa27121303210a7b972a9a297a7b697857685a254a154a74251427432876143212130321097ba76ba86a9429686942174a742743243212130321092a874a582a584752174a25487a2a7427421213043103210429674a52174a752742140212130321092a882a5a25421303210429621749564975492a874a582a5a765746565a4a254 box11070_6_gram9_run0_eq (run_from_eq row11070Orientation.signs 32 1 0xa27121303210a7b972a9a297a7b697857685a254a154a74251427432876143212130321097ba76ba86a9429686942174a742743243212130321092a874a582a58475 box11070_6_gram9_run32_eq (box11070_6_gram9_run64_eq))

def box11070_6_gram9 : Tree 12 := .close 65 0xa27121303210a7b972a9a297a7b697857685a254a154a74251427432876143212130321097ba76ba86a9429686942174a742743243212130321092a874a582a584752174a25487a2a7427421213043103210429674a52174a752742140212130321092a882a5a25421303210429621749564975492a874a582a5a765746565a4a254
private theorem box11070_6_gram9_checked : box11070_6_gram9.checkToFrom row11070Orientation.signs (fun _ => false) box11070_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box11070_6_gram9_run (by decide +kernel)

def box11070_6_gram5 : Tree 12 := .split 5 0x8694b4a984a992a6a964 4 5 (43352836386111) box11070_6_gram6 box11070_6_gram9
private theorem box11070_6_gram5_checked : box11070_6_gram5.checkToFrom row11070Orientation.signs (fun _ => false) box11070_6_gram3_right = true :=
  Tree.checkToFrom_split_eq box11070_6_gram5_run box11070_6_gram5_left_eq box11070_6_gram5_right_eq box11070_6_gram6_checked box11070_6_gram9_checked

def box11070_6_gram3 : Tree 12 := .split 1 0x65a4 6 10 (-166094772451017) box11070_6_gram4 box11070_6_gram5
private theorem box11070_6_gram3_checked : box11070_6_gram3.checkToFrom row11070Orientation.signs (fun _ => false) box11070_6_gram2_left = true :=
  Tree.checkToFrom_split_eq box11070_6_gram3_run box11070_6_gram3_left_eq box11070_6_gram3_right_eq box11070_6_gram4_checked box11070_6_gram5_checked

private def box11070_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_6_gram2_right.bind (run row11070Orientation.signs 3 0x74a5a76565a4))).map Grid.toRows)
private def box11070_6_gram10_run0 : Option (Grid 12) := box11070_6_gram10_run0Rows.map Grid.ofRows
private theorem box11070_6_gram10_run0_eq : (box11070_6_gram2_right.bind (run row11070Orientation.signs 3 0x74a5a76565a4)) = box11070_6_gram10_run0 := by decide +kernel

private theorem box11070_6_gram10_run : box11070_6_gram2_right.bind (run row11070Orientation.signs 3 0x74a5a76565a4) = box11070_6_gram10_run0 :=
  box11070_6_gram10_run0_eq

private def box11070_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_6_gram10_run0 0 0 6 10 (-166094772451017) false).map Grid.toRows)
private def box11070_6_gram10_left : Option (Grid 12) := box11070_6_gram10_leftRows.map Grid.ofRows
private theorem box11070_6_gram10_left_eq : splitChild? row11070Orientation.signs box11070_6_gram10_run0 0 0 6 10 (-166094772451017) false = box11070_6_gram10_left := by decide +kernel

private def box11070_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_6_gram10_run0 0 0 6 10 (-166094772451017) true).map Grid.toRows)
private def box11070_6_gram10_right : Option (Grid 12) := box11070_6_gram10_rightRows.map Grid.ofRows
private theorem box11070_6_gram10_right_eq : splitChild? row11070Orientation.signs box11070_6_gram10_run0 0 0 6 10 (-166094772451017) true = box11070_6_gram10_right := by decide +kernel

private def box11070_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_6_gram10_left.bind (run row11070Orientation.signs 6 0x869484a2849686a582a5a264))).map Grid.toRows)
private def box11070_6_gram11_run0 : Option (Grid 12) := box11070_6_gram11_run0Rows.map Grid.ofRows
private theorem box11070_6_gram11_run0_eq : (box11070_6_gram10_left.bind (run row11070Orientation.signs 6 0x869484a2849686a582a5a264)) = box11070_6_gram11_run0 := by decide +kernel

private theorem box11070_6_gram11_run : box11070_6_gram10_left.bind (run row11070Orientation.signs 6 0x869484a2849686a582a5a264) = box11070_6_gram11_run0 :=
  box11070_6_gram11_run0_eq

def box11070_6_gram11 : Tree 12 := .close 6 0x869484a2849686a582a5a264
private theorem box11070_6_gram11_checked : box11070_6_gram11.checkToFrom row11070Orientation.signs (fun _ => false) box11070_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box11070_6_gram11_run (by decide +kernel)

private def box11070_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_6_gram10_right.bind (run row11070Orientation.signs 2 0x92a6a964))).map Grid.toRows)
private def box11070_6_gram12_run0 : Option (Grid 12) := box11070_6_gram12_run0Rows.map Grid.ofRows
private theorem box11070_6_gram12_run0_eq : (box11070_6_gram10_right.bind (run row11070Orientation.signs 2 0x92a6a964)) = box11070_6_gram12_run0 := by decide +kernel

private theorem box11070_6_gram12_run : box11070_6_gram10_right.bind (run row11070Orientation.signs 2 0x92a6a964) = box11070_6_gram12_run0 :=
  box11070_6_gram12_run0_eq

private def box11070_6_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_6_gram12_run0 0 0 4 5 (89930292986377) false).map Grid.toRows)
private def box11070_6_gram12_left : Option (Grid 12) := box11070_6_gram12_leftRows.map Grid.ofRows
private theorem box11070_6_gram12_left_eq : splitChild? row11070Orientation.signs box11070_6_gram12_run0 0 0 4 5 (89930292986377) false = box11070_6_gram12_left := by decide +kernel

private def box11070_6_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_6_gram12_run0 0 0 4 5 (89930292986377) true).map Grid.toRows)
private def box11070_6_gram12_right : Option (Grid 12) := box11070_6_gram12_rightRows.map Grid.ofRows
private theorem box11070_6_gram12_right_eq : splitChild? row11070Orientation.signs box11070_6_gram12_run0 0 0 4 5 (89930292986377) true = box11070_6_gram12_right := by decide +kernel

private def box11070_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_6_gram12_left.bind (run row11070Orientation.signs 5 0x812082a992a882a5a254))).map Grid.toRows)
private def box11070_6_gram13_run0 : Option (Grid 12) := box11070_6_gram13_run0Rows.map Grid.ofRows
private theorem box11070_6_gram13_run0_eq : (box11070_6_gram12_left.bind (run row11070Orientation.signs 5 0x812082a992a882a5a254)) = box11070_6_gram13_run0 := by decide +kernel

private theorem box11070_6_gram13_run : box11070_6_gram12_left.bind (run row11070Orientation.signs 5 0x812082a992a882a5a254) = box11070_6_gram13_run0 :=
  box11070_6_gram13_run0_eq

def box11070_6_gram13 : Tree 12 := .close 5 0x812082a992a882a5a254
private theorem box11070_6_gram13_checked : box11070_6_gram13.checkToFrom row11070Orientation.signs (fun _ => false) box11070_6_gram12_left = true :=
  Tree.checkToFrom_close_eq box11070_6_gram13_run (by decide +kernel)

private def box11070_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_6_gram12_right.bind (run row11070Orientation.signs 15 0x8496867586946574765484a2874274a582a542a58475a7647654a2547452))).map Grid.toRows)
private def box11070_6_gram14_run0 : Option (Grid 12) := box11070_6_gram14_run0Rows.map Grid.ofRows
private theorem box11070_6_gram14_run0_eq : (box11070_6_gram12_right.bind (run row11070Orientation.signs 15 0x8496867586946574765484a2874274a582a542a58475a7647654a2547452)) = box11070_6_gram14_run0 := by decide +kernel

private theorem box11070_6_gram14_run : box11070_6_gram12_right.bind (run row11070Orientation.signs 15 0x8496867586946574765484a2874274a582a542a58475a7647654a2547452) = box11070_6_gram14_run0 :=
  box11070_6_gram14_run0_eq

def box11070_6_gram14 : Tree 12 := .close 15 0x8496867586946574765484a2874274a582a542a58475a7647654a2547452
private theorem box11070_6_gram14_checked : box11070_6_gram14.checkToFrom row11070Orientation.signs (fun _ => false) box11070_6_gram12_right = true :=
  Tree.checkToFrom_close_eq box11070_6_gram14_run (by decide +kernel)

def box11070_6_gram12 : Tree 12 := .split 2 0x92a6a964 4 5 (89930292986377) box11070_6_gram13 box11070_6_gram14
private theorem box11070_6_gram12_checked : box11070_6_gram12.checkToFrom row11070Orientation.signs (fun _ => false) box11070_6_gram10_right = true :=
  Tree.checkToFrom_split_eq box11070_6_gram12_run box11070_6_gram12_left_eq box11070_6_gram12_right_eq box11070_6_gram13_checked box11070_6_gram14_checked

def box11070_6_gram10 : Tree 12 := .split 3 0x74a5a76565a4 6 10 (-166094772451017) box11070_6_gram11 box11070_6_gram12
private theorem box11070_6_gram10_checked : box11070_6_gram10.checkToFrom row11070Orientation.signs (fun _ => false) box11070_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box11070_6_gram10_run box11070_6_gram10_left_eq box11070_6_gram10_right_eq box11070_6_gram11_checked box11070_6_gram12_checked

def box11070_6_gram2 : Tree 12 := .split 0 0x0 4 5 (66641564686244) box11070_6_gram3 box11070_6_gram10
private theorem box11070_6_gram2_checked : box11070_6_gram2.checkToFrom row11070Orientation.signs (fun _ => false) box11070_6_gram1_left = true :=
  Tree.checkToFrom_split_eq box11070_6_gram2_run box11070_6_gram2_left_eq box11070_6_gram2_right_eq box11070_6_gram3_checked box11070_6_gram10_checked

private theorem box11070_6_gram15_run : box11070_6_gram1_right.bind (run row11070Orientation.signs 0 0x0) = box11070_6_gram1_right :=
  run_from_zero row11070Orientation.signs 0 box11070_6_gram1_right

private def box11070_6_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_6_gram1_right 0 0 4 5 (66641564686244) false).map Grid.toRows)
private def box11070_6_gram15_left : Option (Grid 12) := box11070_6_gram15_leftRows.map Grid.ofRows
private theorem box11070_6_gram15_left_eq : splitChild? row11070Orientation.signs box11070_6_gram1_right 0 0 4 5 (66641564686244) false = box11070_6_gram15_left := by decide +kernel

private def box11070_6_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_6_gram1_right 0 0 4 5 (66641564686244) true).map Grid.toRows)
private def box11070_6_gram15_right : Option (Grid 12) := box11070_6_gram15_rightRows.map Grid.ofRows
private theorem box11070_6_gram15_right_eq : splitChild? row11070Orientation.signs box11070_6_gram1_right 0 0 4 5 (66641564686244) true = box11070_6_gram15_right := by decide +kernel

private def box11070_6_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_6_gram15_left.bind (run row11070Orientation.signs 3 0x74a582a5a254))).map Grid.toRows)
private def box11070_6_gram16_run0 : Option (Grid 12) := box11070_6_gram16_run0Rows.map Grid.ofRows
private theorem box11070_6_gram16_run0_eq : (box11070_6_gram15_left.bind (run row11070Orientation.signs 3 0x74a582a5a254)) = box11070_6_gram16_run0 := by decide +kernel

private theorem box11070_6_gram16_run : box11070_6_gram15_left.bind (run row11070Orientation.signs 3 0x74a582a5a254) = box11070_6_gram16_run0 :=
  box11070_6_gram16_run0_eq

private def box11070_6_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_6_gram16_run0 0 0 6 10 (-85536448378965) false).map Grid.toRows)
private def box11070_6_gram16_left : Option (Grid 12) := box11070_6_gram16_leftRows.map Grid.ofRows
private theorem box11070_6_gram16_left_eq : splitChild? row11070Orientation.signs box11070_6_gram16_run0 0 0 6 10 (-85536448378965) false = box11070_6_gram16_left := by decide +kernel

private def box11070_6_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_6_gram16_run0 0 0 6 10 (-85536448378965) true).map Grid.toRows)
private def box11070_6_gram16_right : Option (Grid 12) := box11070_6_gram16_rightRows.map Grid.ofRows
private theorem box11070_6_gram16_right_eq : splitChild? row11070Orientation.signs box11070_6_gram16_run0 0 0 6 10 (-85536448378965) true = box11070_6_gram16_right := by decide +kernel

private def box11070_6_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_6_gram16_left.bind (run row11070Orientation.signs 32 0xa9b8b875b5a487baa8b9b5a8b486b875b5a4a8b9b9a8b5a8b486b875b5a4b5a8b486b875b5a4b5a8b486b875a765b5a87685b8758742b5a8b875746582658761b8a9b5a865a8b8a6b896849686a9869484a9b4a6a964))).map Grid.toRows)
private def box11070_6_gram17_run0 : Option (Grid 12) := box11070_6_gram17_run0Rows.map Grid.ofRows
private theorem box11070_6_gram17_run0_eq : (box11070_6_gram16_left.bind (run row11070Orientation.signs 32 0xa9b8b875b5a487baa8b9b5a8b486b875b5a4a8b9b9a8b5a8b486b875b5a4b5a8b486b875b5a4b5a8b486b875a765b5a87685b8758742b5a8b875746582658761b8a9b5a865a8b8a6b896849686a9869484a9b4a6a964)) = box11070_6_gram17_run0 := by decide +kernel

private def box11070_6_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_6_gram17_run0.bind (run row11070Orientation.signs 11 0xa9b8b875b5a487baa8b9b5a8b486b875b5a4a8b9b9a8))).map Grid.toRows)
private def box11070_6_gram17_run32 : Option (Grid 12) := box11070_6_gram17_run32Rows.map Grid.ofRows
private theorem box11070_6_gram17_run32_eq : (box11070_6_gram17_run0.bind (run row11070Orientation.signs 11 0xa9b8b875b5a487baa8b9b5a8b486b875b5a4a8b9b9a8)) = box11070_6_gram17_run32 := by decide +kernel

private theorem box11070_6_gram17_run : box11070_6_gram16_left.bind (run row11070Orientation.signs 43 0xa9b8b875b5a487baa8b9b5a8b486b875b5a4a8b9b9a8b5a8b486b875b5a4b5a8b486b875b5a4b5a8b486b875a765b5a87685b8758742b5a8b875746582658761b8a9b5a865a8b8a6b896849686a9869484a9b4a6a964) = box11070_6_gram17_run32 :=
  run_from_eq row11070Orientation.signs 32 11 0xa9b8b875b5a487baa8b9b5a8b486b875b5a4a8b9b9a8b5a8b486b875b5a4b5a8b486b875b5a4b5a8b486b875a765b5a87685b8758742b5a8b875746582658761b8a9b5a865a8b8a6b896849686a9869484a9b4a6a964 box11070_6_gram17_run0_eq (box11070_6_gram17_run32_eq)

def box11070_6_gram17 : Tree 12 := .close 43 0xa9b8b875b5a487baa8b9b5a8b486b875b5a4a8b9b9a8b5a8b486b875b5a4b5a8b486b875b5a4b5a8b486b875a765b5a87685b8758742b5a8b875746582658761b8a9b5a865a8b8a6b896849686a9869484a9b4a6a964
private theorem box11070_6_gram17_checked : box11070_6_gram17.checkToFrom row11070Orientation.signs (fun _ => false) box11070_6_gram16_left = true :=
  Tree.checkToFrom_close_eq box11070_6_gram17_run (by decide +kernel)

private def box11070_6_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_6_gram16_right.bind (run row11070Orientation.signs 32 0x8765658476b187ba84baa8b9b8a986a9a9b8b1867685b875b5a465a4b1a4a7b2874274b154ba86a9b5a865a8b4a68496b8758265b5a4b1a4a9648761a6b9b8a986a9b5a865a8b9a6b8a6b4a681a6b896a9647654a6b986a9b9a665a4a964a164))).map Grid.toRows)
private def box11070_6_gram18_run0 : Option (Grid 12) := box11070_6_gram18_run0Rows.map Grid.ofRows
private theorem box11070_6_gram18_run0_eq : (box11070_6_gram16_right.bind (run row11070Orientation.signs 32 0x8765658476b187ba84baa8b9b8a986a9a9b8b1867685b875b5a465a4b1a4a7b2874274b154ba86a9b5a865a8b4a68496b8758265b5a4b1a4a9648761a6b9b8a986a9b5a865a8b9a6b8a6b4a681a6b896a9647654a6b986a9b9a665a4a964a164)) = box11070_6_gram18_run0 := by decide +kernel

private def box11070_6_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_6_gram18_run0.bind (run row11070Orientation.signs 16 0x8765658476b187ba84baa8b9b8a986a9a9b8b1867685b875b5a465a4b1a4a7b2))).map Grid.toRows)
private def box11070_6_gram18_run32 : Option (Grid 12) := box11070_6_gram18_run32Rows.map Grid.ofRows
private theorem box11070_6_gram18_run32_eq : (box11070_6_gram18_run0.bind (run row11070Orientation.signs 16 0x8765658476b187ba84baa8b9b8a986a9a9b8b1867685b875b5a465a4b1a4a7b2)) = box11070_6_gram18_run32 := by decide +kernel

private theorem box11070_6_gram18_run : box11070_6_gram16_right.bind (run row11070Orientation.signs 48 0x8765658476b187ba84baa8b9b8a986a9a9b8b1867685b875b5a465a4b1a4a7b2874274b154ba86a9b5a865a8b4a68496b8758265b5a4b1a4a9648761a6b9b8a986a9b5a865a8b9a6b8a6b4a681a6b896a9647654a6b986a9b9a665a4a964a164) = box11070_6_gram18_run32 :=
  run_from_eq row11070Orientation.signs 32 16 0x8765658476b187ba84baa8b9b8a986a9a9b8b1867685b875b5a465a4b1a4a7b2874274b154ba86a9b5a865a8b4a68496b8758265b5a4b1a4a9648761a6b9b8a986a9b5a865a8b9a6b8a6b4a681a6b896a9647654a6b986a9b9a665a4a964a164 box11070_6_gram18_run0_eq (box11070_6_gram18_run32_eq)

def box11070_6_gram18 : Tree 12 := .close 48 0x8765658476b187ba84baa8b9b8a986a9a9b8b1867685b875b5a465a4b1a4a7b2874274b154ba86a9b5a865a8b4a68496b8758265b5a4b1a4a9648761a6b9b8a986a9b5a865a8b9a6b8a6b4a681a6b896a9647654a6b986a9b9a665a4a964a164
private theorem box11070_6_gram18_checked : box11070_6_gram18.checkToFrom row11070Orientation.signs (fun _ => false) box11070_6_gram16_right = true :=
  Tree.checkToFrom_close_eq box11070_6_gram18_run (by decide +kernel)

def box11070_6_gram16 : Tree 12 := .split 3 0x74a582a5a254 6 10 (-85536448378965) box11070_6_gram17 box11070_6_gram18
private theorem box11070_6_gram16_checked : box11070_6_gram16.checkToFrom row11070Orientation.signs (fun _ => false) box11070_6_gram15_left = true :=
  Tree.checkToFrom_split_eq box11070_6_gram16_run box11070_6_gram16_left_eq box11070_6_gram16_right_eq box11070_6_gram17_checked box11070_6_gram18_checked

private def box11070_6_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_6_gram15_right.bind (run row11070Orientation.signs 1 0x74a5))).map Grid.toRows)
private def box11070_6_gram19_run0 : Option (Grid 12) := box11070_6_gram19_run0Rows.map Grid.ofRows
private theorem box11070_6_gram19_run0_eq : (box11070_6_gram15_right.bind (run row11070Orientation.signs 1 0x74a5)) = box11070_6_gram19_run0 := by decide +kernel

private theorem box11070_6_gram19_run : box11070_6_gram15_right.bind (run row11070Orientation.signs 1 0x74a5) = box11070_6_gram19_run0 :=
  box11070_6_gram19_run0_eq

private def box11070_6_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_6_gram19_run0 0 0 6 10 (-85536448378965) false).map Grid.toRows)
private def box11070_6_gram19_left : Option (Grid 12) := box11070_6_gram19_leftRows.map Grid.ofRows
private theorem box11070_6_gram19_left_eq : splitChild? row11070Orientation.signs box11070_6_gram19_run0 0 0 6 10 (-85536448378965) false = box11070_6_gram19_left := by decide +kernel

private def box11070_6_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11070Orientation.signs box11070_6_gram19_run0 0 0 6 10 (-85536448378965) true).map Grid.toRows)
private def box11070_6_gram19_right : Option (Grid 12) := box11070_6_gram19_rightRows.map Grid.ofRows
private theorem box11070_6_gram19_right_eq : splitChild? row11070Orientation.signs box11070_6_gram19_run0 0 0 6 10 (-85536448378965) true = box11070_6_gram19_right := by decide +kernel

private def box11070_6_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_6_gram19_left.bind (run row11070Orientation.signs 18 0xb875b5a487ba54bab8a9b5a8b8a6b896876186a9a7b5b8a5b5a48694765484a9b4a6a964))).map Grid.toRows)
private def box11070_6_gram20_run0 : Option (Grid 12) := box11070_6_gram20_run0Rows.map Grid.ofRows
private theorem box11070_6_gram20_run0_eq : (box11070_6_gram19_left.bind (run row11070Orientation.signs 18 0xb875b5a487ba54bab8a9b5a8b8a6b896876186a9a7b5b8a5b5a48694765484a9b4a6a964)) = box11070_6_gram20_run0 := by decide +kernel

private theorem box11070_6_gram20_run : box11070_6_gram19_left.bind (run row11070Orientation.signs 18 0xb875b5a487ba54bab8a9b5a8b8a6b896876186a9a7b5b8a5b5a48694765484a9b4a6a964) = box11070_6_gram20_run0 :=
  box11070_6_gram20_run0_eq

def box11070_6_gram20 : Tree 12 := .close 18 0xb875b5a487ba54bab8a9b5a8b8a6b896876186a9a7b5b8a5b5a48694765484a9b4a6a964
private theorem box11070_6_gram20_checked : box11070_6_gram20.checkToFrom row11070Orientation.signs (fun _ => false) box11070_6_gram19_left = true :=
  Tree.checkToFrom_close_eq box11070_6_gram20_run (by decide +kernel)

private def box11070_6_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_6_gram19_right.bind (run row11070Orientation.signs 7 0xb9a8b896b8a5b5a486a9b4a6a964))).map Grid.toRows)
private def box11070_6_gram21_run0 : Option (Grid 12) := box11070_6_gram21_run0Rows.map Grid.ofRows
private theorem box11070_6_gram21_run0_eq : (box11070_6_gram19_right.bind (run row11070Orientation.signs 7 0xb9a8b896b8a5b5a486a9b4a6a964)) = box11070_6_gram21_run0 := by decide +kernel

private theorem box11070_6_gram21_run : box11070_6_gram19_right.bind (run row11070Orientation.signs 7 0xb9a8b896b8a5b5a486a9b4a6a964) = box11070_6_gram21_run0 :=
  box11070_6_gram21_run0_eq

def box11070_6_gram21 : Tree 12 := .close 7 0xb9a8b896b8a5b5a486a9b4a6a964
private theorem box11070_6_gram21_checked : box11070_6_gram21.checkToFrom row11070Orientation.signs (fun _ => false) box11070_6_gram19_right = true :=
  Tree.checkToFrom_close_eq box11070_6_gram21_run (by decide +kernel)

def box11070_6_gram19 : Tree 12 := .split 1 0x74a5 6 10 (-85536448378965) box11070_6_gram20 box11070_6_gram21
private theorem box11070_6_gram19_checked : box11070_6_gram19.checkToFrom row11070Orientation.signs (fun _ => false) box11070_6_gram15_right = true :=
  Tree.checkToFrom_split_eq box11070_6_gram19_run box11070_6_gram19_left_eq box11070_6_gram19_right_eq box11070_6_gram20_checked box11070_6_gram21_checked

def box11070_6_gram15 : Tree 12 := .split 0 0x0 4 5 (66641564686244) box11070_6_gram16 box11070_6_gram19
private theorem box11070_6_gram15_checked : box11070_6_gram15.checkToFrom row11070Orientation.signs (fun _ => false) box11070_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box11070_6_gram15_run box11070_6_gram15_left_eq box11070_6_gram15_right_eq box11070_6_gram16_checked box11070_6_gram19_checked

def box11070_6_gram1 : Tree 12 := .split 0 0x0 6 10 (-125815610414991) box11070_6_gram2 box11070_6_gram15
private theorem box11070_6_gram1_checked : box11070_6_gram1.checkToFrom row11070Orientation.signs (fun _ => false) box11070_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box11070_6_gram1_run box11070_6_gram1_left_eq box11070_6_gram1_right_eq box11070_6_gram2_checked box11070_6_gram15_checked

private def box11070_6_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11070_6_gram0_right.bind (run row11070Orientation.signs 1 0x42a5))).map Grid.toRows)
private def box11070_6_gram22_run0 : Option (Grid 12) := box11070_6_gram22_run0Rows.map Grid.ofRows
private theorem box11070_6_gram22_run0_eq : (box11070_6_gram0_right.bind (run row11070Orientation.signs 1 0x42a5)) = box11070_6_gram22_run0 := by decide +kernel

private theorem box11070_6_gram22_run : box11070_6_gram0_right.bind (run row11070Orientation.signs 1 0x42a5) = box11070_6_gram22_run0 :=
  box11070_6_gram22_run0_eq

def box11070_6_gram22 : Tree 12 := .close 1 0x42a5
private theorem box11070_6_gram22_checked : box11070_6_gram22.checkToFrom row11070Orientation.signs (fun _ => false) box11070_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box11070_6_gram22_run (by decide +kernel)

def box11070_6_gram0 : Tree 12 := .split 2 0x2140a6b9 4 5 (113219021286510) box11070_6_gram1 box11070_6_gram22
private theorem box11070_6_gram0_checked : box11070_6_gram0.checkToFrom row11070Orientation.signs (fun _ => false) box11070_6_start = true :=
  Tree.checkToFrom_split_eq box11070_6_gram0_run box11070_6_gram0_left_eq box11070_6_gram0_right_eq box11070_6_gram1_checked box11070_6_gram22_checked

def box11070_6 : CoherenceTree 12 := .box box11070_6_gram0

theorem box11070_6_checked : box11070_6.withAngles row11070Pattern row11070Orientation.signs row11070Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11070Pattern) (s := row11070Orientation.signs) (cuts := row11070Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box11070_6_gram0)
    box11070_6_start_eq box11070_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
