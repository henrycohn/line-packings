module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box10.Bounds

/-! # Gram checks for row 27686 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_10_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram307_left.bind (run row27686Orientation.signs 6 0x91409541a931403191434371))).map Grid.toRows)
private def box27686_10_gram308_run0 : Option (Grid 12) := box27686_10_gram308_run0Rows.map Grid.ofRows
private theorem box27686_10_gram308_run0_eq : (box27686_10_gram307_left.bind (run row27686Orientation.signs 6 0x91409541a931403191434371)) = box27686_10_gram308_run0 := by decide +kernel

private theorem box27686_10_gram308_run : box27686_10_gram307_left.bind (run row27686Orientation.signs 6 0x91409541a931403191434371) = box27686_10_gram308_run0 :=
  box27686_10_gram308_run0_eq

private def box27686_10_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram308_run0 0 0 1 10 (135756195730783) false).map Grid.toRows)
private def box27686_10_gram308_left : Option (Grid 12) := box27686_10_gram308_leftRows.map Grid.ofRows
private theorem box27686_10_gram308_left_eq : splitChild? row27686Orientation.signs box27686_10_gram308_run0 0 0 1 10 (135756195730783) false = box27686_10_gram308_left := by decide +kernel

private def box27686_10_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram308_run0 0 0 1 10 (135756195730783) true).map Grid.toRows)
private def box27686_10_gram308_right : Option (Grid 12) := box27686_10_gram308_rightRows.map Grid.ofRows
private theorem box27686_10_gram308_right_eq : splitChild? row27686Orientation.signs box27686_10_gram308_run0 0 0 1 10 (135756195730783) true = box27686_10_gram308_right := by decide +kernel

private theorem box27686_10_gram309_run : box27686_10_gram308_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram308_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram308_left

private def box27686_10_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram308_left 0 0 3 7 (1451272805532) false).map Grid.toRows)
private def box27686_10_gram309_left : Option (Grid 12) := box27686_10_gram309_leftRows.map Grid.ofRows
private theorem box27686_10_gram309_left_eq : splitChild? row27686Orientation.signs box27686_10_gram308_left 0 0 3 7 (1451272805532) false = box27686_10_gram309_left := by decide +kernel

private def box27686_10_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram308_left 0 0 3 7 (1451272805532) true).map Grid.toRows)
private def box27686_10_gram309_right : Option (Grid 12) := box27686_10_gram309_rightRows.map Grid.ofRows
private theorem box27686_10_gram309_right_eq : splitChild? row27686Orientation.signs box27686_10_gram308_left 0 0 3 7 (1451272805532) true = box27686_10_gram309_right := by decide +kernel

private def box27686_10_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram309_left.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_10_gram310_run0 : Option (Grid 12) := box27686_10_gram310_run0Rows.map Grid.ofRows
private theorem box27686_10_gram310_run0_eq : (box27686_10_gram309_left.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_10_gram310_run0 := by decide +kernel

private theorem box27686_10_gram310_run : box27686_10_gram309_left.bind (run row27686Orientation.signs 2 0x91434371) = box27686_10_gram310_run0 :=
  box27686_10_gram310_run0_eq

private def box27686_10_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram310_run0 0 0 1 7 (-100724403282856) false).map Grid.toRows)
private def box27686_10_gram310_left : Option (Grid 12) := box27686_10_gram310_leftRows.map Grid.ofRows
private theorem box27686_10_gram310_left_eq : splitChild? row27686Orientation.signs box27686_10_gram310_run0 0 0 1 7 (-100724403282856) false = box27686_10_gram310_left := by decide +kernel

private def box27686_10_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram310_run0 0 0 1 7 (-100724403282856) true).map Grid.toRows)
private def box27686_10_gram310_right : Option (Grid 12) := box27686_10_gram310_rightRows.map Grid.ofRows
private theorem box27686_10_gram310_right_eq : splitChild? row27686Orientation.signs box27686_10_gram310_run0 0 0 1 7 (-100724403282856) true = box27686_10_gram310_right := by decide +kernel

private def box27686_10_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram310_left.bind (run row27686Orientation.signs 17 0x40a880a7a09487938493a983987380739870974087a380a3a073a471a37197417031))).map Grid.toRows)
private def box27686_10_gram311_run0 : Option (Grid 12) := box27686_10_gram311_run0Rows.map Grid.ofRows
private theorem box27686_10_gram311_run0_eq : (box27686_10_gram310_left.bind (run row27686Orientation.signs 17 0x40a880a7a09487938493a983987380739870974087a380a3a073a471a37197417031)) = box27686_10_gram311_run0 := by decide +kernel

private theorem box27686_10_gram311_run : box27686_10_gram310_left.bind (run row27686Orientation.signs 17 0x40a880a7a09487938493a983987380739870974087a380a3a073a471a37197417031) = box27686_10_gram311_run0 :=
  box27686_10_gram311_run0_eq

def box27686_10_gram311 : Tree 12 := .close 17 0x40a880a7a09487938493a983987380739870974087a380a3a073a471a37197417031
private theorem box27686_10_gram311_checked : box27686_10_gram311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram310_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram311_run (by decide +kernel)

private def box27686_10_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram310_right.bind (run row27686Orientation.signs 32 0x21b8b2a8b1a5b265b573a27382735273817387a1ba81b78153718741b198b1938173b398b794917475a38793849397839873217398713270974087a375a1a3715371437197417031))).map Grid.toRows)
private def box27686_10_gram312_run0 : Option (Grid 12) := box27686_10_gram312_run0Rows.map Grid.ofRows
private theorem box27686_10_gram312_run0_eq : (box27686_10_gram310_right.bind (run row27686Orientation.signs 32 0x21b8b2a8b1a5b265b573a27382735273817387a1ba81b78153718741b198b1938173b398b794917475a38793849397839873217398713270974087a375a1a3715371437197417031)) = box27686_10_gram312_run0 := by decide +kernel

private def box27686_10_gram312_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram312_run0.bind (run row27686Orientation.signs 4 0x21b8b2a8b1a5b265))).map Grid.toRows)
private def box27686_10_gram312_run32 : Option (Grid 12) := box27686_10_gram312_run32Rows.map Grid.ofRows
private theorem box27686_10_gram312_run32_eq : (box27686_10_gram312_run0.bind (run row27686Orientation.signs 4 0x21b8b2a8b1a5b265)) = box27686_10_gram312_run32 := by decide +kernel

private theorem box27686_10_gram312_run : box27686_10_gram310_right.bind (run row27686Orientation.signs 36 0x21b8b2a8b1a5b265b573a27382735273817387a1ba81b78153718741b198b1938173b398b794917475a38793849397839873217398713270974087a375a1a3715371437197417031) = box27686_10_gram312_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x21b8b2a8b1a5b265b573a27382735273817387a1ba81b78153718741b198b1938173b398b794917475a38793849397839873217398713270974087a375a1a3715371437197417031 box27686_10_gram312_run0_eq (box27686_10_gram312_run32_eq)

def box27686_10_gram312 : Tree 12 := .close 36 0x21b8b2a8b1a5b265b573a27382735273817387a1ba81b78153718741b198b1938173b398b794917475a38793849397839873217398713270974087a375a1a3715371437197417031
private theorem box27686_10_gram312_checked : box27686_10_gram312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram310_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram312_run (by decide +kernel)

def box27686_10_gram310 : Tree 12 := .split 2 0x91434371 1 7 (-100724403282856) box27686_10_gram311 box27686_10_gram312
private theorem box27686_10_gram310_checked : box27686_10_gram310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram309_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram310_run box27686_10_gram310_left_eq box27686_10_gram310_right_eq box27686_10_gram311_checked box27686_10_gram312_checked

private theorem box27686_10_gram313_run : box27686_10_gram309_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram309_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram309_right

private def box27686_10_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram309_right 0 0 1 7 (-100724403282856) false).map Grid.toRows)
private def box27686_10_gram313_left : Option (Grid 12) := box27686_10_gram313_leftRows.map Grid.ofRows
private theorem box27686_10_gram313_left_eq : splitChild? row27686Orientation.signs box27686_10_gram309_right 0 0 1 7 (-100724403282856) false = box27686_10_gram313_left := by decide +kernel

private def box27686_10_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram309_right 0 0 1 7 (-100724403282856) true).map Grid.toRows)
private def box27686_10_gram313_right : Option (Grid 12) := box27686_10_gram313_rightRows.map Grid.ofRows
private theorem box27686_10_gram313_right_eq : splitChild? row27686Orientation.signs box27686_10_gram309_right 0 0 1 7 (-100724403282856) true = box27686_10_gram313_right := by decide +kernel

private def box27686_10_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram313_left.bind (run row27686Orientation.signs 15 0x80a7a0948793a983a073807398714031974087a3a471a371437197417031))).map Grid.toRows)
private def box27686_10_gram314_run0 : Option (Grid 12) := box27686_10_gram314_run0Rows.map Grid.ofRows
private theorem box27686_10_gram314_run0_eq : (box27686_10_gram313_left.bind (run row27686Orientation.signs 15 0x80a7a0948793a983a073807398714031974087a3a471a371437197417031)) = box27686_10_gram314_run0 := by decide +kernel

private theorem box27686_10_gram314_run : box27686_10_gram313_left.bind (run row27686Orientation.signs 15 0x80a7a0948793a983a073807398714031974087a3a471a371437197417031) = box27686_10_gram314_run0 :=
  box27686_10_gram314_run0_eq

def box27686_10_gram314 : Tree 12 := .close 15 0x80a7a0948793a983a073807398714031974087a3a471a371437197417031
private theorem box27686_10_gram314_checked : box27686_10_gram314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram313_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram314_run (by decide +kernel)

private def box27686_10_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram313_right.bind (run row27686Orientation.signs 32 0xa094a084a983807387a180918471a490a387917487a3a983978390838173a07387a180918741a341a490a09491748493a983978390839873817380918741974091748493978380739871847197314031a940843087a380a3a07380739143a471a37143717031))).map Grid.toRows)
private def box27686_10_gram315_run0 : Option (Grid 12) := box27686_10_gram315_run0Rows.map Grid.ofRows
private theorem box27686_10_gram315_run0_eq : (box27686_10_gram313_right.bind (run row27686Orientation.signs 32 0xa094a084a983807387a180918471a490a387917487a3a983978390838173a07387a180918741a341a490a09491748493a983978390839873817380918741974091748493978380739871847197314031a940843087a380a3a07380739143a471a37143717031)) = box27686_10_gram315_run0 := by decide +kernel

private def box27686_10_gram315_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram315_run0.bind (run row27686Orientation.signs 19 0xa094a084a983807387a180918471a490a387917487a3a983978390838173a07387a180918741))).map Grid.toRows)
private def box27686_10_gram315_run32 : Option (Grid 12) := box27686_10_gram315_run32Rows.map Grid.ofRows
private theorem box27686_10_gram315_run32_eq : (box27686_10_gram315_run0.bind (run row27686Orientation.signs 19 0xa094a084a983807387a180918471a490a387917487a3a983978390838173a07387a180918741)) = box27686_10_gram315_run32 := by decide +kernel

private theorem box27686_10_gram315_run : box27686_10_gram313_right.bind (run row27686Orientation.signs 51 0xa094a084a983807387a180918471a490a387917487a3a983978390838173a07387a180918741a341a490a09491748493a983978390839873817380918741974091748493978380739871847197314031a940843087a380a3a07380739143a471a37143717031) = box27686_10_gram315_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xa094a084a983807387a180918471a490a387917487a3a983978390838173a07387a180918741a341a490a09491748493a983978390839873817380918741974091748493978380739871847197314031a940843087a380a3a07380739143a471a37143717031 box27686_10_gram315_run0_eq (box27686_10_gram315_run32_eq)

def box27686_10_gram315 : Tree 12 := .close 51 0xa094a084a983807387a180918471a490a387917487a3a983978390838173a07387a180918741a341a490a09491748493a983978390839873817380918741974091748493978380739871847197314031a940843087a380a3a07380739143a471a37143717031
private theorem box27686_10_gram315_checked : box27686_10_gram315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram313_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram315_run (by decide +kernel)

def box27686_10_gram313 : Tree 12 := .split 0 0x0 1 7 (-100724403282856) box27686_10_gram314 box27686_10_gram315
private theorem box27686_10_gram313_checked : box27686_10_gram313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram309_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram313_run box27686_10_gram313_left_eq box27686_10_gram313_right_eq box27686_10_gram314_checked box27686_10_gram315_checked

def box27686_10_gram309 : Tree 12 := .split 0 0x0 3 7 (1451272805532) box27686_10_gram310 box27686_10_gram313
private theorem box27686_10_gram309_checked : box27686_10_gram309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram308_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram309_run box27686_10_gram309_left_eq box27686_10_gram309_right_eq box27686_10_gram310_checked box27686_10_gram313_checked

private def box27686_10_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram308_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_10_gram316_run0 : Option (Grid 12) := box27686_10_gram316_run0Rows.map Grid.ofRows
private theorem box27686_10_gram316_run0_eq : (box27686_10_gram308_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_10_gram316_run0 := by decide +kernel

private theorem box27686_10_gram316_run : box27686_10_gram308_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_10_gram316_run0 :=
  box27686_10_gram316_run0_eq

private def box27686_10_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram316_run0 0 0 3 7 (1451272805532) false).map Grid.toRows)
private def box27686_10_gram316_left : Option (Grid 12) := box27686_10_gram316_leftRows.map Grid.ofRows
private theorem box27686_10_gram316_left_eq : splitChild? row27686Orientation.signs box27686_10_gram316_run0 0 0 3 7 (1451272805532) false = box27686_10_gram316_left := by decide +kernel

private def box27686_10_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram316_run0 0 0 3 7 (1451272805532) true).map Grid.toRows)
private def box27686_10_gram316_right : Option (Grid 12) := box27686_10_gram316_rightRows.map Grid.ofRows
private theorem box27686_10_gram316_right_eq : splitChild? row27686Orientation.signs box27686_10_gram316_run0 0 0 3 7 (1451272805532) true = box27686_10_gram316_right := by decide +kernel

private def box27686_10_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram316_left.bind (run row27686Orientation.signs 6 0x983140313270914343717031))).map Grid.toRows)
private def box27686_10_gram317_run0 : Option (Grid 12) := box27686_10_gram317_run0Rows.map Grid.ofRows
private theorem box27686_10_gram317_run0_eq : (box27686_10_gram316_left.bind (run row27686Orientation.signs 6 0x983140313270914343717031)) = box27686_10_gram317_run0 := by decide +kernel

private theorem box27686_10_gram317_run : box27686_10_gram316_left.bind (run row27686Orientation.signs 6 0x983140313270914343717031) = box27686_10_gram317_run0 :=
  box27686_10_gram317_run0_eq

private def box27686_10_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram317_run0 0 0 1 10 (147433459880093) false).map Grid.toRows)
private def box27686_10_gram317_left : Option (Grid 12) := box27686_10_gram317_leftRows.map Grid.ofRows
private theorem box27686_10_gram317_left_eq : splitChild? row27686Orientation.signs box27686_10_gram317_run0 0 0 1 10 (147433459880093) false = box27686_10_gram317_left := by decide +kernel

private def box27686_10_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram317_run0 0 0 1 10 (147433459880093) true).map Grid.toRows)
private def box27686_10_gram317_right : Option (Grid 12) := box27686_10_gram317_rightRows.map Grid.ofRows
private theorem box27686_10_gram317_right_eq : splitChild? row27686Orientation.signs box27686_10_gram317_run0 0 0 1 10 (147433459880093) true = box27686_10_gram317_right := by decide +kernel

private def box27686_10_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram317_left.bind (run row27686Orientation.signs 2 0x75a3a341))).map Grid.toRows)
private def box27686_10_gram318_run0 : Option (Grid 12) := box27686_10_gram318_run0Rows.map Grid.ofRows
private theorem box27686_10_gram318_run0_eq : (box27686_10_gram317_left.bind (run row27686Orientation.signs 2 0x75a3a341)) = box27686_10_gram318_run0 := by decide +kernel

private theorem box27686_10_gram318_run : box27686_10_gram317_left.bind (run row27686Orientation.signs 2 0x75a3a341) = box27686_10_gram318_run0 :=
  box27686_10_gram318_run0_eq

private def box27686_10_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram318_run0 0 0 1 7 (-100724403282856) false).map Grid.toRows)
private def box27686_10_gram318_left : Option (Grid 12) := box27686_10_gram318_leftRows.map Grid.ofRows
private theorem box27686_10_gram318_left_eq : splitChild? row27686Orientation.signs box27686_10_gram318_run0 0 0 1 7 (-100724403282856) false = box27686_10_gram318_left := by decide +kernel

private def box27686_10_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram318_run0 0 0 1 7 (-100724403282856) true).map Grid.toRows)
private def box27686_10_gram318_right : Option (Grid 12) := box27686_10_gram318_rightRows.map Grid.ofRows
private theorem box27686_10_gram318_right_eq : splitChild? row27686Orientation.signs box27686_10_gram318_run0 0 0 1 7 (-100724403282856) true = box27686_10_gram318_right := by decide +kernel

private def box27686_10_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram318_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273b781a341a490b3a9b398b79490a38793b193a9839783987398715371a341a0413270a940974087a35273a07375a1a471a371437197417031))).map Grid.toRows)
private def box27686_10_gram319_run0 : Option (Grid 12) := box27686_10_gram319_run0Rows.map Grid.ofRows
private theorem box27686_10_gram319_run0_eq : (box27686_10_gram318_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273b781a341a490b3a9b398b79490a38793b193a9839783987398715371a341a0413270a940974087a35273a07375a1a471a371437197417031)) = box27686_10_gram319_run0 := by decide +kernel

private theorem box27686_10_gram319_run : box27686_10_gram318_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573a273b781a341a490b3a9b398b79490a38793b193a9839783987398715371a341a0413270a940974087a35273a07375a1a471a371437197417031) = box27686_10_gram319_run0 :=
  box27686_10_gram319_run0_eq

def box27686_10_gram319 : Tree 12 := .close 32 0x52b6b2a3b573a273b781a341a490b3a9b398b79490a38793b193a9839783987398715371a341a0413270a940974087a35273a07375a1a471a371437197417031
private theorem box27686_10_gram319_checked : box27686_10_gram319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram318_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram319_run (by decide +kernel)

private def box27686_10_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram318_right.bind (run row27686Orientation.signs 32 0x529696a5a693a983a38296718261a621632186b996b895b661a5b573b7929671a621862161a582737692a62192a0a9409610b39861a5b79497a392a390a38793a983987395739173a65363526052a05150319740632097a387a390a38793a983a273927352732173605298715371a341a0415041503140313270a940974087a35273a073914375a1a4715471a37163715371437197417031))).map Grid.toRows)
private def box27686_10_gram320_run0 : Option (Grid 12) := box27686_10_gram320_run0Rows.map Grid.ofRows
private theorem box27686_10_gram320_run0_eq : (box27686_10_gram318_right.bind (run row27686Orientation.signs 32 0x529696a5a693a983a38296718261a621632186b996b895b661a5b573b7929671a621862161a582737692a62192a0a9409610b39861a5b79497a392a390a38793a983987395739173a65363526052a05150319740632097a387a390a38793a983a273927352732173605298715371a341a0415041503140313270a940974087a35273a073914375a1a4715471a37163715371437197417031)) = box27686_10_gram320_run0 := by decide +kernel

private def box27686_10_gram320_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram320_run0.bind (run row27686Orientation.signs 32 0x529696a5a693a983a38296718261a621632186b996b895b661a5b573b7929671a621862161a582737692a62192a0a9409610b39861a5b79497a392a390a38793a983987395739173a65363526052a05150319740632097a3))).map Grid.toRows)
private def box27686_10_gram320_run32 : Option (Grid 12) := box27686_10_gram320_run32Rows.map Grid.ofRows
private theorem box27686_10_gram320_run32_eq : (box27686_10_gram320_run0.bind (run row27686Orientation.signs 32 0x529696a5a693a983a38296718261a621632186b996b895b661a5b573b7929671a621862161a582737692a62192a0a9409610b39861a5b79497a392a390a38793a983987395739173a65363526052a05150319740632097a3)) = box27686_10_gram320_run32 := by decide +kernel

private def box27686_10_gram320_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram320_run32.bind (run row27686Orientation.signs 12 0x529696a5a693a983a38296718261a621632186b996b895b6))).map Grid.toRows)
private def box27686_10_gram320_run64 : Option (Grid 12) := box27686_10_gram320_run64Rows.map Grid.ofRows
private theorem box27686_10_gram320_run64_eq : (box27686_10_gram320_run32.bind (run row27686Orientation.signs 12 0x529696a5a693a983a38296718261a621632186b996b895b6)) = box27686_10_gram320_run64 := by decide +kernel

private theorem box27686_10_gram320_run : box27686_10_gram318_right.bind (run row27686Orientation.signs 76 0x529696a5a693a983a38296718261a621632186b996b895b661a5b573b7929671a621862161a582737692a62192a0a9409610b39861a5b79497a392a390a38793a983987395739173a65363526052a05150319740632097a387a390a38793a983a273927352732173605298715371a341a0415041503140313270a940974087a35273a073914375a1a4715471a37163715371437197417031) = box27686_10_gram320_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x529696a5a693a983a38296718261a621632186b996b895b661a5b573b7929671a621862161a582737692a62192a0a9409610b39861a5b79497a392a390a38793a983987395739173a65363526052a05150319740632097a387a390a38793a983a273927352732173605298715371a341a0415041503140313270a940974087a35273a073914375a1a4715471a37163715371437197417031 box27686_10_gram320_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x529696a5a693a983a38296718261a621632186b996b895b661a5b573b7929671a621862161a582737692a62192a0a9409610b39861a5b79497a392a390a38793a983987395739173a65363526052a05150319740632097a3 box27686_10_gram320_run32_eq (box27686_10_gram320_run64_eq))

def box27686_10_gram320 : Tree 12 := .close 76 0x529696a5a693a983a38296718261a621632186b996b895b661a5b573b7929671a621862161a582737692a62192a0a9409610b39861a5b79497a392a390a38793a983987395739173a65363526052a05150319740632097a387a390a38793a983a273927352732173605298715371a341a0415041503140313270a940974087a35273a073914375a1a4715471a37163715371437197417031
private theorem box27686_10_gram320_checked : box27686_10_gram320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram318_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram320_run (by decide +kernel)

def box27686_10_gram318 : Tree 12 := .split 2 0x75a3a341 1 7 (-100724403282856) box27686_10_gram319 box27686_10_gram320
private theorem box27686_10_gram318_checked : box27686_10_gram318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram317_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram318_run box27686_10_gram318_left_eq box27686_10_gram318_right_eq box27686_10_gram319_checked box27686_10_gram320_checked

private def box27686_10_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram317_right.bind (run row27686Orientation.signs 26 0x9840807387418493978398408493804198408493984087a375a380a384938471a051a341504184a787a387a175a154a1a471a341))).map Grid.toRows)
private def box27686_10_gram321_run0 : Option (Grid 12) := box27686_10_gram321_run0Rows.map Grid.ofRows
private theorem box27686_10_gram321_run0_eq : (box27686_10_gram317_right.bind (run row27686Orientation.signs 26 0x9840807387418493978398408493804198408493984087a375a380a384938471a051a341504184a787a387a175a154a1a471a341)) = box27686_10_gram321_run0 := by decide +kernel

private theorem box27686_10_gram321_run : box27686_10_gram317_right.bind (run row27686Orientation.signs 26 0x9840807387418493978398408493804198408493984087a375a380a384938471a051a341504184a787a387a175a154a1a471a341) = box27686_10_gram321_run0 :=
  box27686_10_gram321_run0_eq

private def box27686_10_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram321_run0 0 0 1 7 (-100724403282856) false).map Grid.toRows)
private def box27686_10_gram321_left : Option (Grid 12) := box27686_10_gram321_leftRows.map Grid.ofRows
private theorem box27686_10_gram321_left_eq : splitChild? row27686Orientation.signs box27686_10_gram321_run0 0 0 1 7 (-100724403282856) false = box27686_10_gram321_left := by decide +kernel

private def box27686_10_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram321_run0 0 0 1 7 (-100724403282856) true).map Grid.toRows)
private def box27686_10_gram321_right : Option (Grid 12) := box27686_10_gram321_rightRows.map Grid.ofRows
private theorem box27686_10_gram321_right_eq : splitChild? row27686Orientation.signs box27686_10_gram321_run0 0 0 1 7 (-100724403282856) true = box27686_10_gram321_right := by decide +kernel

private def box27686_10_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram321_left.bind (run row27686Orientation.signs 32 0x52b6b573b79292a0a9b8b7a8b2a8b265b573ba81b781a940b7a8b198b19381739073ba32b398b375b2658793b78397839873b5738273527391739740b398b79487a375a38793b78397839873a273927353718741a341a04140313270974087a375a3849375a1a4718471a3715371437197417031))).map Grid.toRows)
private def box27686_10_gram322_run0 : Option (Grid 12) := box27686_10_gram322_run0Rows.map Grid.ofRows
private theorem box27686_10_gram322_run0_eq : (box27686_10_gram321_left.bind (run row27686Orientation.signs 32 0x52b6b573b79292a0a9b8b7a8b2a8b265b573ba81b781a940b7a8b198b19381739073ba32b398b375b2658793b78397839873b5738273527391739740b398b79487a375a38793b78397839873a273927353718741a341a04140313270974087a375a3849375a1a4718471a3715371437197417031)) = box27686_10_gram322_run0 := by decide +kernel

private def box27686_10_gram322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram322_run0.bind (run row27686Orientation.signs 26 0x52b6b573b79292a0a9b8b7a8b2a8b265b573ba81b781a940b7a8b198b19381739073ba32b398b375b2658793b78397839873b573))).map Grid.toRows)
private def box27686_10_gram322_run32 : Option (Grid 12) := box27686_10_gram322_run32Rows.map Grid.ofRows
private theorem box27686_10_gram322_run32_eq : (box27686_10_gram322_run0.bind (run row27686Orientation.signs 26 0x52b6b573b79292a0a9b8b7a8b2a8b265b573ba81b781a940b7a8b198b19381739073ba32b398b375b2658793b78397839873b573)) = box27686_10_gram322_run32 := by decide +kernel

private theorem box27686_10_gram322_run : box27686_10_gram321_left.bind (run row27686Orientation.signs 58 0x52b6b573b79292a0a9b8b7a8b2a8b265b573ba81b781a940b7a8b198b19381739073ba32b398b375b2658793b78397839873b5738273527391739740b398b79487a375a38793b78397839873a273927353718741a341a04140313270974087a375a3849375a1a4718471a3715371437197417031) = box27686_10_gram322_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x52b6b573b79292a0a9b8b7a8b2a8b265b573ba81b781a940b7a8b198b19381739073ba32b398b375b2658793b78397839873b5738273527391739740b398b79487a375a38793b78397839873a273927353718741a341a04140313270974087a375a3849375a1a4718471a3715371437197417031 box27686_10_gram322_run0_eq (box27686_10_gram322_run32_eq)

def box27686_10_gram322 : Tree 12 := .close 58 0x52b6b573b79292a0a9b8b7a8b2a8b265b573ba81b781a940b7a8b198b19381739073ba32b398b375b2658793b78397839873b5738273527391739740b398b79487a375a38793b78397839873a273927353718741a341a04140313270974087a375a3849375a1a4718471a3715371437197417031
private theorem box27686_10_gram322_checked : box27686_10_gram322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram321_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram322_run (by decide +kernel)

private def box27686_10_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram321_right.bind (run row27686Orientation.signs 32 0x76a3a6937693967376926372976276919681862192a0a94086b996b861a5a651a051a6218621961086b961a59873917360525031a62197409140961061a5a6759783908398738273527391738073a65363526052537150319740632087a375a392a38793a983928390839873a27352732173807360525371a341a0418041503140313270a940974087a375a38493527375a1a4718471a37163715371437197417031))).map Grid.toRows)
private def box27686_10_gram323_run0 : Option (Grid 12) := box27686_10_gram323_run0Rows.map Grid.ofRows
private theorem box27686_10_gram323_run0_eq : (box27686_10_gram321_right.bind (run row27686Orientation.signs 32 0x76a3a6937693967376926372976276919681862192a0a94086b996b861a5a651a051a6218621961086b961a59873917360525031a62197409140961061a5a6759783908398738273527391738073a65363526052537150319740632087a375a392a38793a983928390839873a27352732173807360525371a341a0418041503140313270a940974087a375a38493527375a1a4718471a37163715371437197417031)) = box27686_10_gram323_run0 := by decide +kernel

private def box27686_10_gram323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram323_run0.bind (run row27686Orientation.signs 32 0x76a3a6937693967376926372976276919681862192a0a94086b996b861a5a651a051a6218621961086b961a59873917360525031a62197409140961061a5a6759783908398738273527391738073a65363526052537150319740632087a375a392a3))).map Grid.toRows)
private def box27686_10_gram323_run32 : Option (Grid 12) := box27686_10_gram323_run32Rows.map Grid.ofRows
private theorem box27686_10_gram323_run32_eq : (box27686_10_gram323_run0.bind (run row27686Orientation.signs 32 0x76a3a6937693967376926372976276919681862192a0a94086b996b861a5a651a051a6218621961086b961a59873917360525031a62197409140961061a5a6759783908398738273527391738073a65363526052537150319740632087a375a392a3)) = box27686_10_gram323_run32 := by decide +kernel

private def box27686_10_gram323_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram323_run32.bind (run row27686Orientation.signs 17 0x76a3a6937693967376926372976276919681862192a0a94086b996b861a5a651a051))).map Grid.toRows)
private def box27686_10_gram323_run64 : Option (Grid 12) := box27686_10_gram323_run64Rows.map Grid.ofRows
private theorem box27686_10_gram323_run64_eq : (box27686_10_gram323_run32.bind (run row27686Orientation.signs 17 0x76a3a6937693967376926372976276919681862192a0a94086b996b861a5a651a051)) = box27686_10_gram323_run64 := by decide +kernel

private theorem box27686_10_gram323_run : box27686_10_gram321_right.bind (run row27686Orientation.signs 81 0x76a3a6937693967376926372976276919681862192a0a94086b996b861a5a651a051a6218621961086b961a59873917360525031a62197409140961061a5a6759783908398738273527391738073a65363526052537150319740632087a375a392a38793a983928390839873a27352732173807360525371a341a0418041503140313270a940974087a375a38493527375a1a4718471a37163715371437197417031) = box27686_10_gram323_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x76a3a6937693967376926372976276919681862192a0a94086b996b861a5a651a051a6218621961086b961a59873917360525031a62197409140961061a5a6759783908398738273527391738073a65363526052537150319740632087a375a392a38793a983928390839873a27352732173807360525371a341a0418041503140313270a940974087a375a38493527375a1a4718471a37163715371437197417031 box27686_10_gram323_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x76a3a6937693967376926372976276919681862192a0a94086b996b861a5a651a051a6218621961086b961a59873917360525031a62197409140961061a5a6759783908398738273527391738073a65363526052537150319740632087a375a392a3 box27686_10_gram323_run32_eq (box27686_10_gram323_run64_eq))

def box27686_10_gram323 : Tree 12 := .close 81 0x76a3a6937693967376926372976276919681862192a0a94086b996b861a5a651a051a6218621961086b961a59873917360525031a62197409140961061a5a6759783908398738273527391738073a65363526052537150319740632087a375a392a38793a983928390839873a27352732173807360525371a341a0418041503140313270a940974087a375a38493527375a1a4718471a37163715371437197417031
private theorem box27686_10_gram323_checked : box27686_10_gram323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram321_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram323_run (by decide +kernel)

def box27686_10_gram321 : Tree 12 := .split 26 0x9840807387418493978398408493804198408493984087a375a380a384938471a051a341504184a787a387a175a154a1a471a341 1 7 (-100724403282856) box27686_10_gram322 box27686_10_gram323
private theorem box27686_10_gram321_checked : box27686_10_gram321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram317_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram321_run box27686_10_gram321_left_eq box27686_10_gram321_right_eq box27686_10_gram322_checked box27686_10_gram323_checked

def box27686_10_gram317 : Tree 12 := .split 6 0x983140313270914343717031 1 10 (147433459880093) box27686_10_gram318 box27686_10_gram321
private theorem box27686_10_gram317_checked : box27686_10_gram317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram316_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram317_run box27686_10_gram317_left_eq box27686_10_gram317_right_eq box27686_10_gram318_checked box27686_10_gram321_checked

private def box27686_10_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram316_right.bind (run row27686Orientation.signs 1 0xa051))).map Grid.toRows)
private def box27686_10_gram324_run0 : Option (Grid 12) := box27686_10_gram324_run0Rows.map Grid.ofRows
private theorem box27686_10_gram324_run0_eq : (box27686_10_gram316_right.bind (run row27686Orientation.signs 1 0xa051)) = box27686_10_gram324_run0 := by decide +kernel

private theorem box27686_10_gram324_run : box27686_10_gram316_right.bind (run row27686Orientation.signs 1 0xa051) = box27686_10_gram324_run0 :=
  box27686_10_gram324_run0_eq

private def box27686_10_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram324_run0 0 0 1 10 (147433459880093) false).map Grid.toRows)
private def box27686_10_gram324_left : Option (Grid 12) := box27686_10_gram324_leftRows.map Grid.ofRows
private theorem box27686_10_gram324_left_eq : splitChild? row27686Orientation.signs box27686_10_gram324_run0 0 0 1 10 (147433459880093) false = box27686_10_gram324_left := by decide +kernel

private def box27686_10_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram324_run0 0 0 1 10 (147433459880093) true).map Grid.toRows)
private def box27686_10_gram324_right : Option (Grid 12) := box27686_10_gram324_rightRows.map Grid.ofRows
private theorem box27686_10_gram324_right_eq : splitChild? row27686Orientation.signs box27686_10_gram324_run0 0 0 1 10 (147433459880093) true = box27686_10_gram324_right := by decide +kernel

private def box27686_10_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram324_left.bind (run row27686Orientation.signs 3 0x857387a3a341))).map Grid.toRows)
private def box27686_10_gram325_run0 : Option (Grid 12) := box27686_10_gram325_run0Rows.map Grid.ofRows
private theorem box27686_10_gram325_run0_eq : (box27686_10_gram324_left.bind (run row27686Orientation.signs 3 0x857387a3a341)) = box27686_10_gram325_run0 := by decide +kernel

private theorem box27686_10_gram325_run : box27686_10_gram324_left.bind (run row27686Orientation.signs 3 0x857387a3a341) = box27686_10_gram325_run0 :=
  box27686_10_gram325_run0_eq

private def box27686_10_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram325_run0 0 0 1 7 (-100724403282856) false).map Grid.toRows)
private def box27686_10_gram325_left : Option (Grid 12) := box27686_10_gram325_leftRows.map Grid.ofRows
private theorem box27686_10_gram325_left_eq : splitChild? row27686Orientation.signs box27686_10_gram325_run0 0 0 1 7 (-100724403282856) false = box27686_10_gram325_left := by decide +kernel

private def box27686_10_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram325_run0 0 0 1 7 (-100724403282856) true).map Grid.toRows)
private def box27686_10_gram325_right : Option (Grid 12) := box27686_10_gram325_rightRows.map Grid.ofRows
private theorem box27686_10_gram325_right_eq : splitChild? row27686Orientation.signs box27686_10_gram325_run0 0 0 1 7 (-100724403282856) true = box27686_10_gram325_right := by decide +kernel

private def box27686_10_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram325_left.bind (run row27686Orientation.signs 18 0xa983a370a940a09490a3a9839871a3414031a940974087a3a073a471a371437197417031))).map Grid.toRows)
private def box27686_10_gram326_run0 : Option (Grid 12) := box27686_10_gram326_run0Rows.map Grid.ofRows
private theorem box27686_10_gram326_run0_eq : (box27686_10_gram325_left.bind (run row27686Orientation.signs 18 0xa983a370a940a09490a3a9839871a3414031a940974087a3a073a471a371437197417031)) = box27686_10_gram326_run0 := by decide +kernel

private theorem box27686_10_gram326_run : box27686_10_gram325_left.bind (run row27686Orientation.signs 18 0xa983a370a940a09490a3a9839871a3414031a940974087a3a073a471a371437197417031) = box27686_10_gram326_run0 :=
  box27686_10_gram326_run0_eq

def box27686_10_gram326 : Tree 12 := .close 18 0xa983a370a940a09490a3a9839871a3414031a940974087a3a073a471a371437197417031
private theorem box27686_10_gram326_checked : box27686_10_gram326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram325_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram326_run (by decide +kernel)

private def box27686_10_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram325_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b3a9b398b794b78398738741a940974097a387a390a38493a983a273527384715371a341a04140313270a940984084a787a380a38493a07380739853954387a175a154a1a471a371537143717031))).map Grid.toRows)
private def box27686_10_gram327_run0 : Option (Grid 12) := box27686_10_gram327_run0Rows.map Grid.ofRows
private theorem box27686_10_gram327_run0_eq : (box27686_10_gram325_right.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b3a9b398b794b78398738741a940974097a387a390a38493a983a273527384715371a341a04140313270a940984084a787a380a38493a07380739853954387a175a154a1a471a371537143717031)) = box27686_10_gram327_run0 := by decide +kernel

private def box27686_10_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram327_run0.bind (run row27686Orientation.signs 10 0x52b6b2a3b573b3a9b398b794b78398738741a940))).map Grid.toRows)
private def box27686_10_gram327_run32 : Option (Grid 12) := box27686_10_gram327_run32Rows.map Grid.ofRows
private theorem box27686_10_gram327_run32_eq : (box27686_10_gram327_run0.bind (run row27686Orientation.signs 10 0x52b6b2a3b573b3a9b398b794b78398738741a940)) = box27686_10_gram327_run32 := by decide +kernel

private theorem box27686_10_gram327_run : box27686_10_gram325_right.bind (run row27686Orientation.signs 42 0x52b6b2a3b573b3a9b398b794b78398738741a940974097a387a390a38493a983a273527384715371a341a04140313270a940984084a787a380a38493a07380739853954387a175a154a1a471a371537143717031) = box27686_10_gram327_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x52b6b2a3b573b3a9b398b794b78398738741a940974097a387a390a38493a983a273527384715371a341a04140313270a940984084a787a380a38493a07380739853954387a175a154a1a471a371537143717031 box27686_10_gram327_run0_eq (box27686_10_gram327_run32_eq)

def box27686_10_gram327 : Tree 12 := .close 42 0x52b6b2a3b573b3a9b398b794b78398738741a940974097a387a390a38493a983a273527384715371a341a04140313270a940984084a787a380a38493a07380739853954387a175a154a1a471a371537143717031
private theorem box27686_10_gram327_checked : box27686_10_gram327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram325_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram327_run (by decide +kernel)

def box27686_10_gram325 : Tree 12 := .split 3 0x857387a3a341 1 7 (-100724403282856) box27686_10_gram326 box27686_10_gram327
private theorem box27686_10_gram325_checked : box27686_10_gram325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram324_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram325_run box27686_10_gram325_left_eq box27686_10_gram325_right_eq box27686_10_gram326_checked box27686_10_gram327_checked

private def box27686_10_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram324_right.bind (run row27686Orientation.signs 8 0x84a798a387a3a341a94087a1a471a041))).map Grid.toRows)
private def box27686_10_gram328_run0 : Option (Grid 12) := box27686_10_gram328_run0Rows.map Grid.ofRows
private theorem box27686_10_gram328_run0_eq : (box27686_10_gram324_right.bind (run row27686Orientation.signs 8 0x84a798a387a3a341a94087a1a471a041)) = box27686_10_gram328_run0 := by decide +kernel

private theorem box27686_10_gram328_run : box27686_10_gram324_right.bind (run row27686Orientation.signs 8 0x84a798a387a3a341a94087a1a471a041) = box27686_10_gram328_run0 :=
  box27686_10_gram328_run0_eq

private def box27686_10_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram328_run0 0 0 1 7 (-100724403282856) false).map Grid.toRows)
private def box27686_10_gram328_left : Option (Grid 12) := box27686_10_gram328_leftRows.map Grid.ofRows
private theorem box27686_10_gram328_left_eq : splitChild? row27686Orientation.signs box27686_10_gram328_run0 0 0 1 7 (-100724403282856) false = box27686_10_gram328_left := by decide +kernel

private def box27686_10_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram328_run0 0 0 1 7 (-100724403282856) true).map Grid.toRows)
private def box27686_10_gram328_right : Option (Grid 12) := box27686_10_gram328_rightRows.map Grid.ofRows
private theorem box27686_10_gram328_right_eq : splitChild? row27686Orientation.signs box27686_10_gram328_run0 0 0 1 7 (-100724403282856) true = box27686_10_gram328_right := by decide +kernel

private def box27686_10_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram328_left.bind (run row27686Orientation.signs 32 0xb783a9409740b398b7948793978398739073a0515031974087a390a3a98392735371a051a341a04140313270a940984084938073507375a1a4718471437197417031))).map Grid.toRows)
private def box27686_10_gram329_run0 : Option (Grid 12) := box27686_10_gram329_run0Rows.map Grid.ofRows
private theorem box27686_10_gram329_run0_eq : (box27686_10_gram328_left.bind (run row27686Orientation.signs 32 0xb783a9409740b398b7948793978398739073a0515031974087a390a3a98392735371a051a341a04140313270a940984084938073507375a1a4718471437197417031)) = box27686_10_gram329_run0 := by decide +kernel

private def box27686_10_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram329_run0.bind (run row27686Orientation.signs 1 0xb783))).map Grid.toRows)
private def box27686_10_gram329_run32 : Option (Grid 12) := box27686_10_gram329_run32Rows.map Grid.ofRows
private theorem box27686_10_gram329_run32_eq : (box27686_10_gram329_run0.bind (run row27686Orientation.signs 1 0xb783)) = box27686_10_gram329_run32 := by decide +kernel

private theorem box27686_10_gram329_run : box27686_10_gram328_left.bind (run row27686Orientation.signs 33 0xb783a9409740b398b7948793978398739073a0515031974087a390a3a98392735371a051a341a04140313270a940984084938073507375a1a4718471437197417031) = box27686_10_gram329_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb783a9409740b398b7948793978398739073a0515031974087a390a3a98392735371a051a341a04140313270a940984084938073507375a1a4718471437197417031 box27686_10_gram329_run0_eq (box27686_10_gram329_run32_eq)

private def box27686_10_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram329_run32 0 0 3 7 (7462111270859) false).map Grid.toRows)
private def box27686_10_gram329_left : Option (Grid 12) := box27686_10_gram329_leftRows.map Grid.ofRows
private theorem box27686_10_gram329_left_eq : splitChild? row27686Orientation.signs box27686_10_gram329_run32 0 0 3 7 (7462111270859) false = box27686_10_gram329_left := by decide +kernel

private def box27686_10_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram329_run32 0 0 3 7 (7462111270859) true).map Grid.toRows)
private def box27686_10_gram329_right : Option (Grid 12) := box27686_10_gram329_rightRows.map Grid.ofRows
private theorem box27686_10_gram329_right_eq : splitChild? row27686Orientation.signs box27686_10_gram329_run32 0 0 3 7 (7462111270859) true = box27686_10_gram329_right := by decide +kernel

private def box27686_10_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram329_left.bind (run row27686Orientation.signs 32 0xb1626152b132b3a9a9b8b2a852b6b265b2a39873b573a273827352732173b792ba32a34192a03270a9409740b398b375b265b79497a387a392a38793b193a983b7839873b573a273527391739073a371437170313270))).map Grid.toRows)
private def box27686_10_gram330_run0 : Option (Grid 12) := box27686_10_gram330_run0Rows.map Grid.ofRows
private theorem box27686_10_gram330_run0_eq : (box27686_10_gram329_left.bind (run row27686Orientation.signs 32 0xb1626152b132b3a9a9b8b2a852b6b265b2a39873b573a273827352732173b792ba32a34192a03270a9409740b398b375b265b79497a387a392a38793b193a983b7839873b573a273527391739073a371437170313270)) = box27686_10_gram330_run0 := by decide +kernel

private def box27686_10_gram330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram330_run0.bind (run row27686Orientation.signs 11 0xb1626152b132b3a9a9b8b2a852b6b265b2a39873b573))).map Grid.toRows)
private def box27686_10_gram330_run32 : Option (Grid 12) := box27686_10_gram330_run32Rows.map Grid.ofRows
private theorem box27686_10_gram330_run32_eq : (box27686_10_gram330_run0.bind (run row27686Orientation.signs 11 0xb1626152b132b3a9a9b8b2a852b6b265b2a39873b573)) = box27686_10_gram330_run32 := by decide +kernel

private theorem box27686_10_gram330_run : box27686_10_gram329_left.bind (run row27686Orientation.signs 43 0xb1626152b132b3a9a9b8b2a852b6b265b2a39873b573a273827352732173b792ba32a34192a03270a9409740b398b375b265b79497a387a392a38793b193a983b7839873b573a273527391739073a371437170313270) = box27686_10_gram330_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xb1626152b132b3a9a9b8b2a852b6b265b2a39873b573a273827352732173b792ba32a34192a03270a9409740b398b375b265b79497a387a392a38793b193a983b7839873b573a273527391739073a371437170313270 box27686_10_gram330_run0_eq (box27686_10_gram330_run32_eq)

def box27686_10_gram330 : Tree 12 := .close 43 0xb1626152b132b3a9a9b8b2a852b6b265b2a39873b573a273827352732173b792ba32a34192a03270a9409740b398b375b265b79497a387a392a38793b193a983b7839873b573a273527391739073a371437170313270
private theorem box27686_10_gram330_checked : box27686_10_gram330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram329_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram330_run (by decide +kernel)

private def box27686_10_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram329_right.bind (run row27686Orientation.signs 10 0x52b6b2a3b3a9b398a9839873b573a2735273a371))).map Grid.toRows)
private def box27686_10_gram331_run0 : Option (Grid 12) := box27686_10_gram331_run0Rows.map Grid.ofRows
private theorem box27686_10_gram331_run0_eq : (box27686_10_gram329_right.bind (run row27686Orientation.signs 10 0x52b6b2a3b3a9b398a9839873b573a2735273a371)) = box27686_10_gram331_run0 := by decide +kernel

private theorem box27686_10_gram331_run : box27686_10_gram329_right.bind (run row27686Orientation.signs 10 0x52b6b2a3b3a9b398a9839873b573a2735273a371) = box27686_10_gram331_run0 :=
  box27686_10_gram331_run0_eq

def box27686_10_gram331 : Tree 12 := .close 10 0x52b6b2a3b3a9b398a9839873b573a2735273a371
private theorem box27686_10_gram331_checked : box27686_10_gram331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram329_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram331_run (by decide +kernel)

def box27686_10_gram329 : Tree 12 := .split 33 0xb783a9409740b398b7948793978398739073a0515031974087a390a3a98392735371a051a341a04140313270a940984084938073507375a1a4718471437197417031 3 7 (7462111270859) box27686_10_gram330 box27686_10_gram331
private theorem box27686_10_gram329_checked : box27686_10_gram329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram328_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram329_run box27686_10_gram329_left_eq box27686_10_gram329_right_eq box27686_10_gram330_checked box27686_10_gram331_checked

private def box27686_10_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram328_right.bind (run row27686Orientation.signs 32 0x631063b960a996b8b39898b661a5a675607276919671a621862186b996b861a576a29671a651a621862161a5827376a2a62161a58793978398738741a621a9409740914087a38493a2732173a34140313270984061a5a67597a384938073914375a1a4718471a37143717031))).map Grid.toRows)
private def box27686_10_gram332_run0 : Option (Grid 12) := box27686_10_gram332_run0Rows.map Grid.ofRows
private theorem box27686_10_gram332_run0_eq : (box27686_10_gram328_right.bind (run row27686Orientation.signs 32 0x631063b960a996b8b39898b661a5a675607276919671a621862186b996b861a576a29671a651a621862161a5827376a2a62161a58793978398738741a621a9409740914087a38493a2732173a34140313270984061a5a67597a384938073914375a1a4718471a37143717031)) = box27686_10_gram332_run0 := by decide +kernel

private def box27686_10_gram332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram332_run0.bind (run row27686Orientation.signs 22 0x631063b960a996b8b39898b661a5a675607276919671a621862186b996b861a576a29671a651a621862161a5))).map Grid.toRows)
private def box27686_10_gram332_run32 : Option (Grid 12) := box27686_10_gram332_run32Rows.map Grid.ofRows
private theorem box27686_10_gram332_run32_eq : (box27686_10_gram332_run0.bind (run row27686Orientation.signs 22 0x631063b960a996b8b39898b661a5a675607276919671a621862186b996b861a576a29671a651a621862161a5)) = box27686_10_gram332_run32 := by decide +kernel

private theorem box27686_10_gram332_run : box27686_10_gram328_right.bind (run row27686Orientation.signs 54 0x631063b960a996b8b39898b661a5a675607276919671a621862186b996b861a576a29671a651a621862161a5827376a2a62161a58793978398738741a621a9409740914087a38493a2732173a34140313270984061a5a67597a384938073914375a1a4718471a37143717031) = box27686_10_gram332_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x631063b960a996b8b39898b661a5a675607276919671a621862186b996b861a576a29671a651a621862161a5827376a2a62161a58793978398738741a621a9409740914087a38493a2732173a34140313270984061a5a67597a384938073914375a1a4718471a37143717031 box27686_10_gram332_run0_eq (box27686_10_gram332_run32_eq)

def box27686_10_gram332 : Tree 12 := .close 54 0x631063b960a996b8b39898b661a5a675607276919671a621862186b996b861a576a29671a651a621862161a5827376a2a62161a58793978398738741a621a9409740914087a38493a2732173a34140313270984061a5a67597a384938073914375a1a4718471a37143717031
private theorem box27686_10_gram332_checked : box27686_10_gram332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram328_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram332_run (by decide +kernel)

def box27686_10_gram328 : Tree 12 := .split 8 0x84a798a387a3a341a94087a1a471a041 1 7 (-100724403282856) box27686_10_gram329 box27686_10_gram332
private theorem box27686_10_gram328_checked : box27686_10_gram328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram324_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram328_run box27686_10_gram328_left_eq box27686_10_gram328_right_eq box27686_10_gram329_checked box27686_10_gram332_checked

def box27686_10_gram324 : Tree 12 := .split 1 0xa051 1 10 (147433459880093) box27686_10_gram325 box27686_10_gram328
private theorem box27686_10_gram324_checked : box27686_10_gram324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram316_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram324_run box27686_10_gram324_left_eq box27686_10_gram324_right_eq box27686_10_gram325_checked box27686_10_gram328_checked

def box27686_10_gram316 : Tree 12 := .split 1 0xa471 3 7 (1451272805532) box27686_10_gram317 box27686_10_gram324
private theorem box27686_10_gram316_checked : box27686_10_gram316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram308_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram316_run box27686_10_gram316_left_eq box27686_10_gram316_right_eq box27686_10_gram317_checked box27686_10_gram324_checked

def box27686_10_gram308 : Tree 12 := .split 6 0x91409541a931403191434371 1 10 (135756195730783) box27686_10_gram309 box27686_10_gram316
theorem box27686_10_gram308_checked : box27686_10_gram308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram307_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram308_run box27686_10_gram308_left_eq box27686_10_gram308_right_eq box27686_10_gram309_checked box27686_10_gram316_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
