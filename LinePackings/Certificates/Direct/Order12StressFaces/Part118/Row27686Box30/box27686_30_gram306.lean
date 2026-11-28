module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram306_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram298_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_30_gram306_run0 : Option (Grid 12) := box27686_30_gram306_run0Rows.map Grid.ofRows
private theorem box27686_30_gram306_run0_eq : (box27686_30_gram298_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_30_gram306_run0 := by decide +kernel

private theorem box27686_30_gram306_run : box27686_30_gram298_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_30_gram306_run0 :=
  box27686_30_gram306_run0_eq

private def box27686_30_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram306_run0 0 0 1 7 (-97240534856991) false).map Grid.toRows)
private def box27686_30_gram306_left : Option (Grid 12) := box27686_30_gram306_leftRows.map Grid.ofRows
private theorem box27686_30_gram306_left_eq : splitChild? row27686Orientation.signs box27686_30_gram306_run0 0 0 1 7 (-97240534856991) false = box27686_30_gram306_left := by decide +kernel

private def box27686_30_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram306_run0 0 0 1 7 (-97240534856991) true).map Grid.toRows)
private def box27686_30_gram306_right : Option (Grid 12) := box27686_30_gram306_rightRows.map Grid.ofRows
private theorem box27686_30_gram306_right_eq : splitChild? row27686Orientation.signs box27686_30_gram306_run0 0 0 1 7 (-97240534856991) true = box27686_30_gram306_right := by decide +kernel

private def box27686_30_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram306_left.bind (run row27686Orientation.signs 5 0x97419140403191434371))).map Grid.toRows)
private def box27686_30_gram307_run0 : Option (Grid 12) := box27686_30_gram307_run0Rows.map Grid.ofRows
private theorem box27686_30_gram307_run0_eq : (box27686_30_gram306_left.bind (run row27686Orientation.signs 5 0x97419140403191434371)) = box27686_30_gram307_run0 := by decide +kernel

private theorem box27686_30_gram307_run : box27686_30_gram306_left.bind (run row27686Orientation.signs 5 0x97419140403191434371) = box27686_30_gram307_run0 :=
  box27686_30_gram307_run0_eq

private def box27686_30_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram307_run0 0 0 3 7 (-36461464810817) false).map Grid.toRows)
private def box27686_30_gram307_left : Option (Grid 12) := box27686_30_gram307_leftRows.map Grid.ofRows
private theorem box27686_30_gram307_left_eq : splitChild? row27686Orientation.signs box27686_30_gram307_run0 0 0 3 7 (-36461464810817) false = box27686_30_gram307_left := by decide +kernel

private def box27686_30_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram307_run0 0 0 3 7 (-36461464810817) true).map Grid.toRows)
private def box27686_30_gram307_right : Option (Grid 12) := box27686_30_gram307_rightRows.map Grid.ofRows
private theorem box27686_30_gram307_right_eq : splitChild? row27686Orientation.signs box27686_30_gram307_run0 0 0 3 7 (-36461464810817) true = box27686_30_gram307_right := by decide +kernel

private def box27686_30_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram307_left.bind (run row27686Orientation.signs 5 0x974087a3a37143717031))).map Grid.toRows)
private def box27686_30_gram308_run0 : Option (Grid 12) := box27686_30_gram308_run0Rows.map Grid.ofRows
private theorem box27686_30_gram308_run0_eq : (box27686_30_gram307_left.bind (run row27686Orientation.signs 5 0x974087a3a37143717031)) = box27686_30_gram308_run0 := by decide +kernel

private theorem box27686_30_gram308_run : box27686_30_gram307_left.bind (run row27686Orientation.signs 5 0x974087a3a37143717031) = box27686_30_gram308_run0 :=
  box27686_30_gram308_run0_eq

private def box27686_30_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram308_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram308_left : Option (Grid 12) := box27686_30_gram308_leftRows.map Grid.ofRows
private theorem box27686_30_gram308_left_eq : splitChild? row27686Orientation.signs box27686_30_gram308_run0 0 0 1 10 (108467895340888) false = box27686_30_gram308_left := by decide +kernel

private def box27686_30_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram308_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram308_right : Option (Grid 12) := box27686_30_gram308_rightRows.map Grid.ofRows
private theorem box27686_30_gram308_right_eq : splitChild? row27686Orientation.signs box27686_30_gram308_run0 0 0 1 10 (108467895340888) true = box27686_30_gram308_right := by decide +kernel

private def box27686_30_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram308_left.bind (run row27686Orientation.signs 9 0x4173714373a8879398739871a34187a1a471))).map Grid.toRows)
private def box27686_30_gram309_run0 : Option (Grid 12) := box27686_30_gram309_run0Rows.map Grid.ofRows
private theorem box27686_30_gram309_run0_eq : (box27686_30_gram308_left.bind (run row27686Orientation.signs 9 0x4173714373a8879398739871a34187a1a471)) = box27686_30_gram309_run0 := by decide +kernel

private theorem box27686_30_gram309_run : box27686_30_gram308_left.bind (run row27686Orientation.signs 9 0x4173714373a8879398739871a34187a1a471) = box27686_30_gram309_run0 :=
  box27686_30_gram309_run0_eq

def box27686_30_gram309 : Tree 12 := .close 9 0x4173714373a8879398739871a34187a1a471
private theorem box27686_30_gram309_checked : box27686_30_gram309.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram308_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram309_run (by decide +kernel)

private theorem box27686_30_gram310_run : box27686_30_gram308_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram308_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram308_right

private def box27686_30_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram308_right 0 0 1 7 (-108467895340889) false).map Grid.toRows)
private def box27686_30_gram310_left : Option (Grid 12) := box27686_30_gram310_leftRows.map Grid.ofRows
private theorem box27686_30_gram310_left_eq : splitChild? row27686Orientation.signs box27686_30_gram308_right 0 0 1 7 (-108467895340889) false = box27686_30_gram310_left := by decide +kernel

private def box27686_30_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram308_right 0 0 1 7 (-108467895340889) true).map Grid.toRows)
private def box27686_30_gram310_right : Option (Grid 12) := box27686_30_gram310_rightRows.map Grid.ofRows
private theorem box27686_30_gram310_right_eq : splitChild? row27686Orientation.signs box27686_30_gram308_right 0 0 1 7 (-108467895340889) true = box27686_30_gram310_right := by decide +kernel

private def box27686_30_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram310_left.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_30_gram311_run0 : Option (Grid 12) := box27686_30_gram311_run0Rows.map Grid.ofRows
private theorem box27686_30_gram311_run0_eq : (box27686_30_gram310_left.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_30_gram311_run0 := by decide +kernel

private theorem box27686_30_gram311_run : box27686_30_gram310_left.bind (run row27686Orientation.signs 2 0x71434371) = box27686_30_gram311_run0 :=
  box27686_30_gram311_run0_eq

def box27686_30_gram311 : Tree 12 := .close 2 0x71434371
private theorem box27686_30_gram311_checked : box27686_30_gram311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram310_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram311_run (by decide +kernel)

private def box27686_30_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram310_right.bind (run row27686Orientation.signs 2 0x71434371))).map Grid.toRows)
private def box27686_30_gram312_run0 : Option (Grid 12) := box27686_30_gram312_run0Rows.map Grid.ofRows
private theorem box27686_30_gram312_run0_eq : (box27686_30_gram310_right.bind (run row27686Orientation.signs 2 0x71434371)) = box27686_30_gram312_run0 := by decide +kernel

private theorem box27686_30_gram312_run : box27686_30_gram310_right.bind (run row27686Orientation.signs 2 0x71434371) = box27686_30_gram312_run0 :=
  box27686_30_gram312_run0_eq

def box27686_30_gram312 : Tree 12 := .close 2 0x71434371
private theorem box27686_30_gram312_checked : box27686_30_gram312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram310_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram312_run (by decide +kernel)

def box27686_30_gram310 : Tree 12 := .split 0 0x0 1 7 (-108467895340889) box27686_30_gram311 box27686_30_gram312
private theorem box27686_30_gram310_checked : box27686_30_gram310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram308_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram310_run box27686_30_gram310_left_eq box27686_30_gram310_right_eq box27686_30_gram311_checked box27686_30_gram312_checked

def box27686_30_gram308 : Tree 12 := .split 5 0x974087a3a37143717031 1 10 (108467895340888) box27686_30_gram309 box27686_30_gram310
private theorem box27686_30_gram308_checked : box27686_30_gram308.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram307_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram308_run box27686_30_gram308_left_eq box27686_30_gram308_right_eq box27686_30_gram309_checked box27686_30_gram310_checked

private def box27686_30_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram307_right.bind (run row27686Orientation.signs 4 0x974087a3a3717031))).map Grid.toRows)
private def box27686_30_gram313_run0 : Option (Grid 12) := box27686_30_gram313_run0Rows.map Grid.ofRows
private theorem box27686_30_gram313_run0_eq : (box27686_30_gram307_right.bind (run row27686Orientation.signs 4 0x974087a3a3717031)) = box27686_30_gram313_run0 := by decide +kernel

private theorem box27686_30_gram313_run : box27686_30_gram307_right.bind (run row27686Orientation.signs 4 0x974087a3a3717031) = box27686_30_gram313_run0 :=
  box27686_30_gram313_run0_eq

private def box27686_30_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram313_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram313_left : Option (Grid 12) := box27686_30_gram313_leftRows.map Grid.ofRows
private theorem box27686_30_gram313_left_eq : splitChild? row27686Orientation.signs box27686_30_gram313_run0 0 0 1 10 (108467895340888) false = box27686_30_gram313_left := by decide +kernel

private def box27686_30_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram313_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram313_right : Option (Grid 12) := box27686_30_gram313_rightRows.map Grid.ofRows
private theorem box27686_30_gram313_right_eq : splitChild? row27686Orientation.signs box27686_30_gram313_run0 0 0 1 10 (108467895340888) true = box27686_30_gram313_right := by decide +kernel

private def box27686_30_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram313_left.bind (run row27686Orientation.signs 23 0x8174849387a143717184817487a1817387a18741817387a184a18471879384939873817387a19871817387a1a471))).map Grid.toRows)
private def box27686_30_gram314_run0 : Option (Grid 12) := box27686_30_gram314_run0Rows.map Grid.ofRows
private theorem box27686_30_gram314_run0_eq : (box27686_30_gram313_left.bind (run row27686Orientation.signs 23 0x8174849387a143717184817487a1817387a18741817387a184a18471879384939873817387a19871817387a1a471)) = box27686_30_gram314_run0 := by decide +kernel

private theorem box27686_30_gram314_run : box27686_30_gram313_left.bind (run row27686Orientation.signs 23 0x8174849387a143717184817487a1817387a18741817387a184a18471879384939873817387a19871817387a1a471) = box27686_30_gram314_run0 :=
  box27686_30_gram314_run0_eq

def box27686_30_gram314 : Tree 12 := .close 23 0x8174849387a143717184817487a1817387a18741817387a184a18471879384939873817387a19871817387a1a471
private theorem box27686_30_gram314_checked : box27686_30_gram314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram313_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram314_run (by decide +kernel)

private theorem box27686_30_gram315_run : box27686_30_gram313_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram313_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram313_right

private def box27686_30_gram315_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram313_right 0 0 1 7 (-108467895340889) false).map Grid.toRows)
private def box27686_30_gram315_left : Option (Grid 12) := box27686_30_gram315_leftRows.map Grid.ofRows
private theorem box27686_30_gram315_left_eq : splitChild? row27686Orientation.signs box27686_30_gram313_right 0 0 1 7 (-108467895340889) false = box27686_30_gram315_left := by decide +kernel

private def box27686_30_gram315_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram313_right 0 0 1 7 (-108467895340889) true).map Grid.toRows)
private def box27686_30_gram315_right : Option (Grid 12) := box27686_30_gram315_rightRows.map Grid.ofRows
private theorem box27686_30_gram315_right_eq : splitChild? row27686Orientation.signs box27686_30_gram313_right 0 0 1 7 (-108467895340889) true = box27686_30_gram315_right := by decide +kernel

private def box27686_30_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram315_left.bind (run row27686Orientation.signs 15 0xa094a08480a38493a98380919871a341a04187a3a0739143a471a3714371))).map Grid.toRows)
private def box27686_30_gram316_run0 : Option (Grid 12) := box27686_30_gram316_run0Rows.map Grid.ofRows
private theorem box27686_30_gram316_run0_eq : (box27686_30_gram315_left.bind (run row27686Orientation.signs 15 0xa094a08480a38493a98380919871a341a04187a3a0739143a471a3714371)) = box27686_30_gram316_run0 := by decide +kernel

private theorem box27686_30_gram316_run : box27686_30_gram315_left.bind (run row27686Orientation.signs 15 0xa094a08480a38493a98380919871a341a04187a3a0739143a471a3714371) = box27686_30_gram316_run0 :=
  box27686_30_gram316_run0_eq

def box27686_30_gram316 : Tree 12 := .close 15 0xa094a08480a38493a98380919871a341a04187a3a0739143a471a3714371
private theorem box27686_30_gram316_checked : box27686_30_gram316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram315_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram316_run (by decide +kernel)

private def box27686_30_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram315_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b7a8b3989873b57387a1ba81b781b198b7948793b1939873917381739740b39887a3879397839873527398715371a34140313270974087a375a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram317_run0 : Option (Grid 12) := box27686_30_gram317_run0Rows.map Grid.ofRows
private theorem box27686_30_gram317_run0_eq : (box27686_30_gram315_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b7a8b3989873b57387a1ba81b781b198b7948793b1939873917381739740b39887a3879397839873527398715371a34140313270974087a375a1a471a37143717031)) = box27686_30_gram317_run0 := by decide +kernel

private def box27686_30_gram317_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram317_run0.bind (run row27686Orientation.signs 6 0x52b6b265b573b273b753b7a8))).map Grid.toRows)
private def box27686_30_gram317_run32 : Option (Grid 12) := box27686_30_gram317_run32Rows.map Grid.ofRows
private theorem box27686_30_gram317_run32_eq : (box27686_30_gram317_run0.bind (run row27686Orientation.signs 6 0x52b6b265b573b273b753b7a8)) = box27686_30_gram317_run32 := by decide +kernel

private theorem box27686_30_gram317_run : box27686_30_gram315_right.bind (run row27686Orientation.signs 38 0x52b6b265b573b273b753b7a8b3989873b57387a1ba81b781b198b7948793b1939873917381739740b39887a3879397839873527398715371a34140313270974087a375a1a471a37143717031) = box27686_30_gram317_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x52b6b265b573b273b753b7a8b3989873b57387a1ba81b781b198b7948793b1939873917381739740b39887a3879397839873527398715371a34140313270974087a375a1a471a37143717031 box27686_30_gram317_run0_eq (box27686_30_gram317_run32_eq)

def box27686_30_gram317 : Tree 12 := .close 38 0x52b6b265b573b273b753b7a8b3989873b57387a1ba81b781b198b7948793b1939873917381739740b39887a3879397839873527398715371a34140313270974087a375a1a471a37143717031
private theorem box27686_30_gram317_checked : box27686_30_gram317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram315_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram317_run (by decide +kernel)

def box27686_30_gram315 : Tree 12 := .split 0 0x0 1 7 (-108467895340889) box27686_30_gram316 box27686_30_gram317
private theorem box27686_30_gram315_checked : box27686_30_gram315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram313_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram315_run box27686_30_gram315_left_eq box27686_30_gram315_right_eq box27686_30_gram316_checked box27686_30_gram317_checked

def box27686_30_gram313 : Tree 12 := .split 4 0x974087a3a3717031 1 10 (108467895340888) box27686_30_gram314 box27686_30_gram315
private theorem box27686_30_gram313_checked : box27686_30_gram313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram307_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram313_run box27686_30_gram313_left_eq box27686_30_gram313_right_eq box27686_30_gram314_checked box27686_30_gram315_checked

def box27686_30_gram307 : Tree 12 := .split 5 0x97419140403191434371 3 7 (-36461464810817) box27686_30_gram308 box27686_30_gram313
private theorem box27686_30_gram307_checked : box27686_30_gram307.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram306_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram307_run box27686_30_gram307_left_eq box27686_30_gram307_right_eq box27686_30_gram308_checked box27686_30_gram313_checked

private def box27686_30_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram306_right.bind (run row27686Orientation.signs 6 0x923040313270957443719731))).map Grid.toRows)
private def box27686_30_gram318_run0 : Option (Grid 12) := box27686_30_gram318_run0Rows.map Grid.ofRows
private theorem box27686_30_gram318_run0_eq : (box27686_30_gram306_right.bind (run row27686Orientation.signs 6 0x923040313270957443719731)) = box27686_30_gram318_run0 := by decide +kernel

private theorem box27686_30_gram318_run : box27686_30_gram306_right.bind (run row27686Orientation.signs 6 0x923040313270957443719731) = box27686_30_gram318_run0 :=
  box27686_30_gram318_run0_eq

private def box27686_30_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram318_run0 0 0 3 7 (-36849439290305) false).map Grid.toRows)
private def box27686_30_gram318_left : Option (Grid 12) := box27686_30_gram318_leftRows.map Grid.ofRows
private theorem box27686_30_gram318_left_eq : splitChild? row27686Orientation.signs box27686_30_gram318_run0 0 0 3 7 (-36849439290305) false = box27686_30_gram318_left := by decide +kernel

private def box27686_30_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram318_run0 0 0 3 7 (-36849439290305) true).map Grid.toRows)
private def box27686_30_gram318_right : Option (Grid 12) := box27686_30_gram318_rightRows.map Grid.ofRows
private theorem box27686_30_gram318_right_eq : splitChild? row27686Orientation.signs box27686_30_gram318_run0 0 0 3 7 (-36849439290305) true = box27686_30_gram318_right := by decide +kernel

private def box27686_30_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram318_left.bind (run row27686Orientation.signs 2 0x31744371))).map Grid.toRows)
private def box27686_30_gram319_run0 : Option (Grid 12) := box27686_30_gram319_run0Rows.map Grid.ofRows
private theorem box27686_30_gram319_run0_eq : (box27686_30_gram318_left.bind (run row27686Orientation.signs 2 0x31744371)) = box27686_30_gram319_run0 := by decide +kernel

private theorem box27686_30_gram319_run : box27686_30_gram318_left.bind (run row27686Orientation.signs 2 0x31744371) = box27686_30_gram319_run0 :=
  box27686_30_gram319_run0_eq

def box27686_30_gram319 : Tree 12 := .close 2 0x31744371
private theorem box27686_30_gram319_checked : box27686_30_gram319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram318_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram319_run (by decide +kernel)

private def box27686_30_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram318_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031))).map Grid.toRows)
private def box27686_30_gram320_run0 : Option (Grid 12) := box27686_30_gram320_run0Rows.map Grid.ofRows
private theorem box27686_30_gram320_run0_eq : (box27686_30_gram318_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031)) = box27686_30_gram320_run0 := by decide +kernel

private theorem box27686_30_gram320_run : box27686_30_gram318_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031) = box27686_30_gram320_run0 :=
  box27686_30_gram320_run0_eq

private def box27686_30_gram320_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram320_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram320_left : Option (Grid 12) := box27686_30_gram320_leftRows.map Grid.ofRows
private theorem box27686_30_gram320_left_eq : splitChild? row27686Orientation.signs box27686_30_gram320_run0 0 0 1 10 (108467895340888) false = box27686_30_gram320_left := by decide +kernel

private def box27686_30_gram320_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram320_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram320_right : Option (Grid 12) := box27686_30_gram320_rightRows.map Grid.ofRows
private theorem box27686_30_gram320_right_eq : splitChild? row27686Orientation.signs box27686_30_gram320_run0 0 0 1 10 (108467895340888) true = box27686_30_gram320_right := by decide +kernel

private def box27686_30_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram320_left.bind (run row27686Orientation.signs 11 0x21733210a041213032108473217387a175a1a4712130))).map Grid.toRows)
private def box27686_30_gram321_run0 : Option (Grid 12) := box27686_30_gram321_run0Rows.map Grid.ofRows
private theorem box27686_30_gram321_run0_eq : (box27686_30_gram320_left.bind (run row27686Orientation.signs 11 0x21733210a041213032108473217387a175a1a4712130)) = box27686_30_gram321_run0 := by decide +kernel

private theorem box27686_30_gram321_run : box27686_30_gram320_left.bind (run row27686Orientation.signs 11 0x21733210a041213032108473217387a175a1a4712130) = box27686_30_gram321_run0 :=
  box27686_30_gram321_run0_eq

private def box27686_30_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram321_run0 0 0 1 7 (-86013174373093) false).map Grid.toRows)
private def box27686_30_gram321_left : Option (Grid 12) := box27686_30_gram321_leftRows.map Grid.ofRows
private theorem box27686_30_gram321_left_eq : splitChild? row27686Orientation.signs box27686_30_gram321_run0 0 0 1 7 (-86013174373093) false = box27686_30_gram321_left := by decide +kernel

private def box27686_30_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram321_run0 0 0 1 7 (-86013174373093) true).map Grid.toRows)
private def box27686_30_gram321_right : Option (Grid 12) := box27686_30_gram321_rightRows.map Grid.ofRows
private theorem box27686_30_gram321_right_eq : splitChild? row27686Orientation.signs box27686_30_gram321_run0 0 0 1 7 (-86013174373093) true = box27686_30_gram321_right := by decide +kernel

private def box27686_30_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram321_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b781b5718741b398b198b794b1849174b193b78397839873817387a1b3989873817387a184718741974084935273817353719741403132709840914087a380a38493a073985395439143904375a184715471a371537143717031))).map Grid.toRows)
private def box27686_30_gram322_run0 : Option (Grid 12) := box27686_30_gram322_run0Rows.map Grid.ofRows
private theorem box27686_30_gram322_run0_eq : (box27686_30_gram321_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b781b5718741b398b198b794b1849174b193b78397839873817387a1b3989873817387a184718741974084935273817353719741403132709840914087a380a38493a073985395439143904375a184715471a371537143717031)) = box27686_30_gram322_run0 := by decide +kernel

private def box27686_30_gram322_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram322_run0.bind (run row27686Orientation.signs 18 0x52b6b265b573b273b753b781b5718741b398b198b794b1849174b193b783978398738173))).map Grid.toRows)
private def box27686_30_gram322_run32 : Option (Grid 12) := box27686_30_gram322_run32Rows.map Grid.ofRows
private theorem box27686_30_gram322_run32_eq : (box27686_30_gram322_run0.bind (run row27686Orientation.signs 18 0x52b6b265b573b273b753b781b5718741b398b198b794b1849174b193b783978398738173)) = box27686_30_gram322_run32 := by decide +kernel

private theorem box27686_30_gram322_run : box27686_30_gram321_left.bind (run row27686Orientation.signs 50 0x52b6b265b573b273b753b781b5718741b398b198b794b1849174b193b78397839873817387a1b3989873817387a184718741974084935273817353719741403132709840914087a380a38493a073985395439143904375a184715471a371537143717031) = box27686_30_gram322_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x52b6b265b573b273b753b781b5718741b398b198b794b1849174b193b78397839873817387a1b3989873817387a184718741974084935273817353719741403132709840914087a380a38493a073985395439143904375a184715471a371537143717031 box27686_30_gram322_run0_eq (box27686_30_gram322_run32_eq)

def box27686_30_gram322 : Tree 12 := .close 50 0x52b6b265b573b273b753b781b5718741b398b198b794b1849174b193b78397839873817387a1b3989873817387a184718741974084935273817353719741403132709840914087a380a38493a073985395439143904375a184715471a371537143717031
private theorem box27686_30_gram322_checked : box27686_30_gram322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram321_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram322_run (by decide +kernel)

private def box27686_30_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram321_right.bind (run row27686Orientation.signs 32 0x95b6b5a6ba96ba8696a586a5a695a685a6939562635285a1321086b996b898735273817387a197418621965091402130321086b996b861a592a390839873a2738273817321738073a6536352605287a19741874180418621965091402130321086b996b861a59083987382735273817321738073a6536352605287a19571847187418041862196502130321086b996b861a5978398738273527381732173a6536352605287a184a195718741862196502130321061a597838273527381732173a65360726352605287a196a184a187412130321061a5a675527381732173a65376536352763287a184a1874121303210527381732173635287a184a1957197418741973191402130321090a3527381732173847187415041a9402130632032108493a983817321735073954390436052847154715371a041403198402130321087a380a3849352732173a0738073507398539543914375a184a18571a4718471a37153714371703121303210))).map Grid.toRows)
private def box27686_30_gram323_run0 : Option (Grid 12) := box27686_30_gram323_run0Rows.map Grid.ofRows
private theorem box27686_30_gram323_run0_eq : (box27686_30_gram321_right.bind (run row27686Orientation.signs 32 0x95b6b5a6ba96ba8696a586a5a695a685a6939562635285a1321086b996b898735273817387a197418621965091402130321086b996b861a592a390839873a2738273817321738073a6536352605287a19741874180418621965091402130321086b996b861a59083987382735273817321738073a6536352605287a19571847187418041862196502130321086b996b861a5978398738273527381732173a6536352605287a184a195718741862196502130321061a597838273527381732173a65360726352605287a196a184a187412130321061a5a675527381732173a65376536352763287a184a1874121303210527381732173635287a184a1957197418741973191402130321090a3527381732173847187415041a9402130632032108493a983817321735073954390436052847154715371a041403198402130321087a380a3849352732173a0738073507398539543914375a184a18571a4718471a37153714371703121303210)) = box27686_30_gram323_run0 := by decide +kernel

private def box27686_30_gram323_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram323_run0.bind (run row27686Orientation.signs 32 0x95b6b5a6ba96ba8696a586a5a695a685a6939562635285a1321086b996b898735273817387a197418621965091402130321086b996b861a592a390839873a2738273817321738073a6536352605287a19741874180418621965091402130321086b996b861a59083987382735273817321738073a6536352605287a19571847187418041862196502130321086b996b861a5978398738273527381732173a6536352605287a184a195718741862196502130321061a597838273527381732173a65360726352605287a196a184a187412130321061a5a675527381732173a65376536352763287a184a1874121303210527381732173635287a184a1957197418741973191402130321090a3527381732173847187415041a9402130632032108493a9838173217350739543))).map Grid.toRows)
private def box27686_30_gram323_run32 : Option (Grid 12) := box27686_30_gram323_run32Rows.map Grid.ofRows
private theorem box27686_30_gram323_run32_eq : (box27686_30_gram323_run0.bind (run row27686Orientation.signs 32 0x95b6b5a6ba96ba8696a586a5a695a685a6939562635285a1321086b996b898735273817387a197418621965091402130321086b996b861a592a390839873a2738273817321738073a6536352605287a19741874180418621965091402130321086b996b861a59083987382735273817321738073a6536352605287a19571847187418041862196502130321086b996b861a5978398738273527381732173a6536352605287a184a195718741862196502130321061a597838273527381732173a65360726352605287a196a184a187412130321061a5a675527381732173a65376536352763287a184a1874121303210527381732173635287a184a1957197418741973191402130321090a3527381732173847187415041a9402130632032108493a9838173217350739543)) = box27686_30_gram323_run32 := by decide +kernel

private def box27686_30_gram323_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram323_run32.bind (run row27686Orientation.signs 32 0x95b6b5a6ba96ba8696a586a5a695a685a6939562635285a1321086b996b898735273817387a197418621965091402130321086b996b861a592a390839873a2738273817321738073a6536352605287a19741874180418621965091402130321086b996b861a59083987382735273817321738073a6536352605287a19571847187418041862196502130321086b996b861a5978398738273527381732173a6536352605287a184a195718741862196502130321061a597838273527381732173a65360726352605287a196a184a187412130321061a5a675527381732173a65376536352763287a184a18741))).map Grid.toRows)
private def box27686_30_gram323_run64 : Option (Grid 12) := box27686_30_gram323_run64Rows.map Grid.ofRows
private theorem box27686_30_gram323_run64_eq : (box27686_30_gram323_run32.bind (run row27686Orientation.signs 32 0x95b6b5a6ba96ba8696a586a5a695a685a6939562635285a1321086b996b898735273817387a197418621965091402130321086b996b861a592a390839873a2738273817321738073a6536352605287a19741874180418621965091402130321086b996b861a59083987382735273817321738073a6536352605287a19571847187418041862196502130321086b996b861a5978398738273527381732173a6536352605287a184a195718741862196502130321061a597838273527381732173a65360726352605287a196a184a187412130321061a5a675527381732173a65376536352763287a184a18741)) = box27686_30_gram323_run64 := by decide +kernel

private def box27686_30_gram323_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram323_run64.bind (run row27686Orientation.signs 32 0x95b6b5a6ba96ba8696a586a5a695a685a6939562635285a1321086b996b898735273817387a197418621965091402130321086b996b861a592a390839873a2738273817321738073a6536352605287a19741874180418621965091402130321086b996b861a59083987382735273817321738073a6536352605287a19571847187418041862196502130321086b996b861a5978398738273527381732173a6536352605287a184a195718741))).map Grid.toRows)
private def box27686_30_gram323_run96 : Option (Grid 12) := box27686_30_gram323_run96Rows.map Grid.ofRows
private theorem box27686_30_gram323_run96_eq : (box27686_30_gram323_run64.bind (run row27686Orientation.signs 32 0x95b6b5a6ba96ba8696a586a5a695a685a6939562635285a1321086b996b898735273817387a197418621965091402130321086b996b861a592a390839873a2738273817321738073a6536352605287a19741874180418621965091402130321086b996b861a59083987382735273817321738073a6536352605287a19571847187418041862196502130321086b996b861a5978398738273527381732173a6536352605287a184a195718741)) = box27686_30_gram323_run96 := by decide +kernel

private def box27686_30_gram323_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram323_run96.bind (run row27686Orientation.signs 32 0x95b6b5a6ba96ba8696a586a5a695a685a6939562635285a1321086b996b898735273817387a197418621965091402130321086b996b861a592a390839873a2738273817321738073a6536352605287a19741874180418621965091402130321086b996b861a5908398738273))).map Grid.toRows)
private def box27686_30_gram323_run128 : Option (Grid 12) := box27686_30_gram323_run128Rows.map Grid.ofRows
private theorem box27686_30_gram323_run128_eq : (box27686_30_gram323_run96.bind (run row27686Orientation.signs 32 0x95b6b5a6ba96ba8696a586a5a695a685a6939562635285a1321086b996b898735273817387a197418621965091402130321086b996b861a592a390839873a2738273817321738073a6536352605287a19741874180418621965091402130321086b996b861a5908398738273)) = box27686_30_gram323_run128 := by decide +kernel

private def box27686_30_gram323_run160Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram323_run128.bind (run row27686Orientation.signs 22 0x95b6b5a6ba96ba8696a586a5a695a685a6939562635285a1321086b996b898735273817387a1974186219650))).map Grid.toRows)
private def box27686_30_gram323_run160 : Option (Grid 12) := box27686_30_gram323_run160Rows.map Grid.ofRows
private theorem box27686_30_gram323_run160_eq : (box27686_30_gram323_run128.bind (run row27686Orientation.signs 22 0x95b6b5a6ba96ba8696a586a5a695a685a6939562635285a1321086b996b898735273817387a1974186219650)) = box27686_30_gram323_run160 := by decide +kernel

private theorem box27686_30_gram323_run : box27686_30_gram321_right.bind (run row27686Orientation.signs 182 0x95b6b5a6ba96ba8696a586a5a695a685a6939562635285a1321086b996b898735273817387a197418621965091402130321086b996b861a592a390839873a2738273817321738073a6536352605287a19741874180418621965091402130321086b996b861a59083987382735273817321738073a6536352605287a19571847187418041862196502130321086b996b861a5978398738273527381732173a6536352605287a184a195718741862196502130321061a597838273527381732173a65360726352605287a196a184a187412130321061a5a675527381732173a65376536352763287a184a1874121303210527381732173635287a184a1957197418741973191402130321090a3527381732173847187415041a9402130632032108493a983817321735073954390436052847154715371a041403198402130321087a380a3849352732173a0738073507398539543914375a184a18571a4718471a37153714371703121303210) = box27686_30_gram323_run160 :=
  run_from_eq row27686Orientation.signs 32 150 0x95b6b5a6ba96ba8696a586a5a695a685a6939562635285a1321086b996b898735273817387a197418621965091402130321086b996b861a592a390839873a2738273817321738073a6536352605287a19741874180418621965091402130321086b996b861a59083987382735273817321738073a6536352605287a19571847187418041862196502130321086b996b861a5978398738273527381732173a6536352605287a184a195718741862196502130321061a597838273527381732173a65360726352605287a196a184a187412130321061a5a675527381732173a65376536352763287a184a1874121303210527381732173635287a184a1957197418741973191402130321090a3527381732173847187415041a9402130632032108493a983817321735073954390436052847154715371a041403198402130321087a380a3849352732173a0738073507398539543914375a184a18571a4718471a37153714371703121303210 box27686_30_gram323_run0_eq (run_from_eq row27686Orientation.signs 32 118 0x95b6b5a6ba96ba8696a586a5a695a685a6939562635285a1321086b996b898735273817387a197418621965091402130321086b996b861a592a390839873a2738273817321738073a6536352605287a19741874180418621965091402130321086b996b861a59083987382735273817321738073a6536352605287a19571847187418041862196502130321086b996b861a5978398738273527381732173a6536352605287a184a195718741862196502130321061a597838273527381732173a65360726352605287a196a184a187412130321061a5a675527381732173a65376536352763287a184a1874121303210527381732173635287a184a1957197418741973191402130321090a3527381732173847187415041a9402130632032108493a9838173217350739543 box27686_30_gram323_run32_eq (run_from_eq row27686Orientation.signs 32 86 0x95b6b5a6ba96ba8696a586a5a695a685a6939562635285a1321086b996b898735273817387a197418621965091402130321086b996b861a592a390839873a2738273817321738073a6536352605287a19741874180418621965091402130321086b996b861a59083987382735273817321738073a6536352605287a19571847187418041862196502130321086b996b861a5978398738273527381732173a6536352605287a184a195718741862196502130321061a597838273527381732173a65360726352605287a196a184a187412130321061a5a675527381732173a65376536352763287a184a18741 box27686_30_gram323_run64_eq (run_from_eq row27686Orientation.signs 32 54 0x95b6b5a6ba96ba8696a586a5a695a685a6939562635285a1321086b996b898735273817387a197418621965091402130321086b996b861a592a390839873a2738273817321738073a6536352605287a19741874180418621965091402130321086b996b861a59083987382735273817321738073a6536352605287a19571847187418041862196502130321086b996b861a5978398738273527381732173a6536352605287a184a195718741 box27686_30_gram323_run96_eq (run_from_eq row27686Orientation.signs 32 22 0x95b6b5a6ba96ba8696a586a5a695a685a6939562635285a1321086b996b898735273817387a197418621965091402130321086b996b861a592a390839873a2738273817321738073a6536352605287a19741874180418621965091402130321086b996b861a5908398738273 box27686_30_gram323_run128_eq (box27686_30_gram323_run160_eq)))))

def box27686_30_gram323 : Tree 12 := .close 182 0x95b6b5a6ba96ba8696a586a5a695a685a6939562635285a1321086b996b898735273817387a197418621965091402130321086b996b861a592a390839873a2738273817321738073a6536352605287a19741874180418621965091402130321086b996b861a59083987382735273817321738073a6536352605287a19571847187418041862196502130321086b996b861a5978398738273527381732173a6536352605287a184a195718741862196502130321061a597838273527381732173a65360726352605287a196a184a187412130321061a5a675527381732173a65376536352763287a184a1874121303210527381732173635287a184a1957197418741973191402130321090a3527381732173847187415041a9402130632032108493a983817321735073954390436052847154715371a041403198402130321087a380a3849352732173a0738073507398539543914375a184a18571a4718471a37153714371703121303210
private theorem box27686_30_gram323_checked : box27686_30_gram323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram321_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram323_run (by decide +kernel)

def box27686_30_gram321 : Tree 12 := .split 11 0x21733210a041213032108473217387a175a1a4712130 1 7 (-86013174373093) box27686_30_gram322 box27686_30_gram323
private theorem box27686_30_gram321_checked : box27686_30_gram321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram320_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram321_run box27686_30_gram321_left_eq box27686_30_gram321_right_eq box27686_30_gram322_checked box27686_30_gram323_checked

private def box27686_30_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram320_right.bind (run row27686Orientation.signs 2 0x21732130))).map Grid.toRows)
private def box27686_30_gram324_run0 : Option (Grid 12) := box27686_30_gram324_run0Rows.map Grid.ofRows
private theorem box27686_30_gram324_run0_eq : (box27686_30_gram320_right.bind (run row27686Orientation.signs 2 0x21732130)) = box27686_30_gram324_run0 := by decide +kernel

private theorem box27686_30_gram324_run : box27686_30_gram320_right.bind (run row27686Orientation.signs 2 0x21732130) = box27686_30_gram324_run0 :=
  box27686_30_gram324_run0_eq

private def box27686_30_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram324_run0 0 0 1 7 (-86013174373093) false).map Grid.toRows)
private def box27686_30_gram324_left : Option (Grid 12) := box27686_30_gram324_leftRows.map Grid.ofRows
private theorem box27686_30_gram324_left_eq : splitChild? row27686Orientation.signs box27686_30_gram324_run0 0 0 1 7 (-86013174373093) false = box27686_30_gram324_left := by decide +kernel

private def box27686_30_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram324_run0 0 0 1 7 (-86013174373093) true).map Grid.toRows)
private def box27686_30_gram324_right : Option (Grid 12) := box27686_30_gram324_rightRows.map Grid.ofRows
private theorem box27686_30_gram324_right_eq : splitChild? row27686Orientation.signs box27686_30_gram324_run0 0 0 1 7 (-86013174373093) true = box27686_30_gram324_right := by decide +kernel

private def box27686_30_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram324_left.bind (run row27686Orientation.signs 31 0x914063206052a9409840974080a38493a98352735073985395439043809185715371a04150419731a0314031327087a3914375a154a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram325_run0 : Option (Grid 12) := box27686_30_gram325_run0Rows.map Grid.ofRows
private theorem box27686_30_gram325_run0_eq : (box27686_30_gram324_left.bind (run row27686Orientation.signs 31 0x914063206052a9409840974080a38493a98352735073985395439043809185715371a04150419731a0314031327087a3914375a154a1a471a37143717031)) = box27686_30_gram325_run0 := by decide +kernel

private theorem box27686_30_gram325_run : box27686_30_gram324_left.bind (run row27686Orientation.signs 31 0x914063206052a9409840974080a38493a98352735073985395439043809185715371a04150419731a0314031327087a3914375a154a1a471a37143717031) = box27686_30_gram325_run0 :=
  box27686_30_gram325_run0_eq

private def box27686_30_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram325_run0 0 0 3 7 (-30983639790632) false).map Grid.toRows)
private def box27686_30_gram325_left : Option (Grid 12) := box27686_30_gram325_leftRows.map Grid.ofRows
private theorem box27686_30_gram325_left_eq : splitChild? row27686Orientation.signs box27686_30_gram325_run0 0 0 3 7 (-30983639790632) false = box27686_30_gram325_left := by decide +kernel

private def box27686_30_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram325_run0 0 0 3 7 (-30983639790632) true).map Grid.toRows)
private def box27686_30_gram325_right : Option (Grid 12) := box27686_30_gram325_rightRows.map Grid.ofRows
private theorem box27686_30_gram325_right_eq : splitChild? row27686Orientation.signs box27686_30_gram325_run0 0 0 3 7 (-30983639790632) true = box27686_30_gram325_right := by decide +kernel

private def box27686_30_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram325_left.bind (run row27686Orientation.signs 32 0x845185b995b69673b573b352b732965095b8b265b794b5739573857363526052763296a1b7818571874197319740914063b8b398b19861a590a38493b1939873527391738173a65376536352403132709740b398a675b79487a38793a983987352735073a37153714371973170313270))).map Grid.toRows)
private def box27686_30_gram326_run0 : Option (Grid 12) := box27686_30_gram326_run0Rows.map Grid.ofRows
private theorem box27686_30_gram326_run0_eq : (box27686_30_gram325_left.bind (run row27686Orientation.signs 32 0x845185b995b69673b573b352b732965095b8b265b794b5739573857363526052763296a1b7818571874197319740914063b8b398b19861a590a38493b1939873527391738173a65376536352403132709740b398a675b79487a38793a983987352735073a37153714371973170313270)) = box27686_30_gram326_run0 := by decide +kernel

private def box27686_30_gram326_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram326_run0.bind (run row27686Orientation.signs 24 0x845185b995b69673b573b352b732965095b8b265b794b5739573857363526052763296a1b78185718741973197409140))).map Grid.toRows)
private def box27686_30_gram326_run32 : Option (Grid 12) := box27686_30_gram326_run32Rows.map Grid.ofRows
private theorem box27686_30_gram326_run32_eq : (box27686_30_gram326_run0.bind (run row27686Orientation.signs 24 0x845185b995b69673b573b352b732965095b8b265b794b5739573857363526052763296a1b78185718741973197409140)) = box27686_30_gram326_run32 := by decide +kernel

private theorem box27686_30_gram326_run : box27686_30_gram325_left.bind (run row27686Orientation.signs 56 0x845185b995b69673b573b352b732965095b8b265b794b5739573857363526052763296a1b7818571874197319740914063b8b398b19861a590a38493b1939873527391738173a65376536352403132709740b398a675b79487a38793a983987352735073a37153714371973170313270) = box27686_30_gram326_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x845185b995b69673b573b352b732965095b8b265b794b5739573857363526052763296a1b7818571874197319740914063b8b398b19861a590a38493b1939873527391738173a65376536352403132709740b398a675b79487a38793a983987352735073a37153714371973170313270 box27686_30_gram326_run0_eq (box27686_30_gram326_run32_eq)

def box27686_30_gram326 : Tree 12 := .close 56 0x845185b995b69673b573b352b732965095b8b265b794b5739573857363526052763296a1b7818571874197319740914063b8b398b19861a590a38493b1939873527391738173a65376536352403132709740b398a675b79487a38793a983987352735073a37153714371973170313270
private theorem box27686_30_gram326_checked : box27686_30_gram326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram325_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram326_run (by decide +kernel)

private def box27686_30_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram325_right.bind (run row27686Orientation.signs 32 0x52b6b265b284b5738273b352b73287a18471b790b490b098b265b065b084b083b57381736052b781b481847187418041b398b19842a7b794b184b19397839873a273527381738073847132709740b39887a390a387938493a98398738173a3717031))).map Grid.toRows)
private def box27686_30_gram327_run0 : Option (Grid 12) := box27686_30_gram327_run0Rows.map Grid.ofRows
private theorem box27686_30_gram327_run0_eq : (box27686_30_gram325_right.bind (run row27686Orientation.signs 32 0x52b6b265b284b5738273b352b73287a18471b790b490b098b265b065b084b083b57381736052b781b481847187418041b398b19842a7b794b184b19397839873a273527381738073847132709740b39887a390a387938493a98398738173a3717031)) = box27686_30_gram327_run0 := by decide +kernel

private def box27686_30_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram327_run0.bind (run row27686Orientation.signs 17 0x52b6b265b284b5738273b352b73287a18471b790b490b098b265b065b084b083b573))).map Grid.toRows)
private def box27686_30_gram327_run32 : Option (Grid 12) := box27686_30_gram327_run32Rows.map Grid.ofRows
private theorem box27686_30_gram327_run32_eq : (box27686_30_gram327_run0.bind (run row27686Orientation.signs 17 0x52b6b265b284b5738273b352b73287a18471b790b490b098b265b065b084b083b573)) = box27686_30_gram327_run32 := by decide +kernel

private theorem box27686_30_gram327_run : box27686_30_gram325_right.bind (run row27686Orientation.signs 49 0x52b6b265b284b5738273b352b73287a18471b790b490b098b265b065b084b083b57381736052b781b481847187418041b398b19842a7b794b184b19397839873a273527381738073847132709740b39887a390a387938493a98398738173a3717031) = box27686_30_gram327_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x52b6b265b284b5738273b352b73287a18471b790b490b098b265b065b084b083b57381736052b781b481847187418041b398b19842a7b794b184b19397839873a273527381738073847132709740b39887a390a387938493a98398738173a3717031 box27686_30_gram327_run0_eq (box27686_30_gram327_run32_eq)

def box27686_30_gram327 : Tree 12 := .close 49 0x52b6b265b284b5738273b352b73287a18471b790b490b098b265b065b084b083b57381736052b781b481847187418041b398b19842a7b794b184b19397839873a273527381738073847132709740b39887a390a387938493a98398738173a3717031
private theorem box27686_30_gram327_checked : box27686_30_gram327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram325_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram327_run (by decide +kernel)

def box27686_30_gram325 : Tree 12 := .split 31 0x914063206052a9409840974080a38493a98352735073985395439043809185715371a04150419731a0314031327087a3914375a154a1a471a37143717031 3 7 (-30983639790632) box27686_30_gram326 box27686_30_gram327
private theorem box27686_30_gram325_checked : box27686_30_gram325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram324_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram325_run box27686_30_gram325_left_eq box27686_30_gram325_right_eq box27686_30_gram326_checked box27686_30_gram327_checked

private def box27686_30_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram324_right.bind (run row27686Orientation.signs 32 0x63523210527321732130321084932173984021303210849321739840213032102130321021736320321080a3849321739043605284715371a041504140312130321087a3847352732173807398539543914387a175a154a1a471a37153714371703121303210))).map Grid.toRows)
private def box27686_30_gram328_run0 : Option (Grid 12) := box27686_30_gram328_run0Rows.map Grid.ofRows
private theorem box27686_30_gram328_run0_eq : (box27686_30_gram324_right.bind (run row27686Orientation.signs 32 0x63523210527321732130321084932173984021303210849321739840213032102130321021736320321080a3849321739043605284715371a041504140312130321087a3847352732173807398539543914387a175a154a1a471a37153714371703121303210)) = box27686_30_gram328_run0 := by decide +kernel

private def box27686_30_gram328_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram328_run0.bind (run row27686Orientation.signs 19 0x6352321052732173213032108493217398402130321084932173984021303210213032102173))).map Grid.toRows)
private def box27686_30_gram328_run32 : Option (Grid 12) := box27686_30_gram328_run32Rows.map Grid.ofRows
private theorem box27686_30_gram328_run32_eq : (box27686_30_gram328_run0.bind (run row27686Orientation.signs 19 0x6352321052732173213032108493217398402130321084932173984021303210213032102173)) = box27686_30_gram328_run32 := by decide +kernel

private theorem box27686_30_gram328_run : box27686_30_gram324_right.bind (run row27686Orientation.signs 51 0x63523210527321732130321084932173984021303210849321739840213032102130321021736320321080a3849321739043605284715371a041504140312130321087a3847352732173807398539543914387a175a154a1a471a37153714371703121303210) = box27686_30_gram328_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x63523210527321732130321084932173984021303210849321739840213032102130321021736320321080a3849321739043605284715371a041504140312130321087a3847352732173807398539543914387a175a154a1a471a37153714371703121303210 box27686_30_gram328_run0_eq (box27686_30_gram328_run32_eq)

private def box27686_30_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram328_run32 0 0 3 7 (-30983639790632) false).map Grid.toRows)
private def box27686_30_gram328_left : Option (Grid 12) := box27686_30_gram328_leftRows.map Grid.ofRows
private theorem box27686_30_gram328_left_eq : splitChild? row27686Orientation.signs box27686_30_gram328_run32 0 0 3 7 (-30983639790632) false = box27686_30_gram328_left := by decide +kernel

private def box27686_30_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram328_run32 0 0 3 7 (-30983639790632) true).map Grid.toRows)
private def box27686_30_gram328_right : Option (Grid 12) := box27686_30_gram328_rightRows.map Grid.ofRows
private theorem box27686_30_gram328_right_eq : splitChild? row27686Orientation.signs box27686_30_gram328_run32 0 0 3 7 (-30983639790632) true = box27686_30_gram328_right := by decide +kernel

private def box27686_30_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram328_left.bind (run row27686Orientation.signs 32 0x9873a2735273217398402130321061a5849397419731a94098409140a98321738073a6539043635284715371a04140312130321087a375a32173a0739143a37143717031))).map Grid.toRows)
private def box27686_30_gram329_run0 : Option (Grid 12) := box27686_30_gram329_run0Rows.map Grid.ofRows
private theorem box27686_30_gram329_run0_eq : (box27686_30_gram328_left.bind (run row27686Orientation.signs 32 0x9873a2735273217398402130321061a5849397419731a94098409140a98321738073a6539043635284715371a04140312130321087a375a32173a0739143a37143717031)) = box27686_30_gram329_run0 := by decide +kernel

private def box27686_30_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram329_run0.bind (run row27686Orientation.signs 2 0x9873a273))).map Grid.toRows)
private def box27686_30_gram329_run32 : Option (Grid 12) := box27686_30_gram329_run32Rows.map Grid.ofRows
private theorem box27686_30_gram329_run32_eq : (box27686_30_gram329_run0.bind (run row27686Orientation.signs 2 0x9873a273)) = box27686_30_gram329_run32 := by decide +kernel

private theorem box27686_30_gram329_run : box27686_30_gram328_left.bind (run row27686Orientation.signs 34 0x9873a2735273217398402130321061a5849397419731a94098409140a98321738073a6539043635284715371a04140312130321087a375a32173a0739143a37143717031) = box27686_30_gram329_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x9873a2735273217398402130321061a5849397419731a94098409140a98321738073a6539043635284715371a04140312130321087a375a32173a0739143a37143717031 box27686_30_gram329_run0_eq (box27686_30_gram329_run32_eq)

private def box27686_30_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram329_run32 0 0 1 10 (114081575582837) false).map Grid.toRows)
private def box27686_30_gram329_left : Option (Grid 12) := box27686_30_gram329_leftRows.map Grid.ofRows
private theorem box27686_30_gram329_left_eq : splitChild? row27686Orientation.signs box27686_30_gram329_run32 0 0 1 10 (114081575582837) false = box27686_30_gram329_left := by decide +kernel

private def box27686_30_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram329_run32 0 0 1 10 (114081575582837) true).map Grid.toRows)
private def box27686_30_gram329_right : Option (Grid 12) := box27686_30_gram329_rightRows.map Grid.ofRows
private theorem box27686_30_gram329_right_eq : splitChild? row27686Orientation.signs box27686_30_gram329_run32 0 0 1 10 (114081575582837) true = box27686_30_gram329_right := by decide +kernel

private def box27686_30_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram329_left.bind (run row27686Orientation.signs 32 0x63b8b39898b686a585a398738573a6539652635296a153719741a6219140321086b961a5957487a396a392a390a3a983a27352732173a6539543635296a175a154a1a471a371a621632121303210))).map Grid.toRows)
private def box27686_30_gram330_run0 : Option (Grid 12) := box27686_30_gram330_run0Rows.map Grid.ofRows
private theorem box27686_30_gram330_run0_eq : (box27686_30_gram329_left.bind (run row27686Orientation.signs 32 0x63b8b39898b686a585a398738573a6539652635296a153719741a6219140321086b961a5957487a396a392a390a3a983a27352732173a6539543635296a175a154a1a471a371a621632121303210)) = box27686_30_gram330_run0 := by decide +kernel

private def box27686_30_gram330_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram330_run0.bind (run row27686Orientation.signs 7 0x63b8b39898b686a585a398738573))).map Grid.toRows)
private def box27686_30_gram330_run32 : Option (Grid 12) := box27686_30_gram330_run32Rows.map Grid.ofRows
private theorem box27686_30_gram330_run32_eq : (box27686_30_gram330_run0.bind (run row27686Orientation.signs 7 0x63b8b39898b686a585a398738573)) = box27686_30_gram330_run32 := by decide +kernel

private theorem box27686_30_gram330_run : box27686_30_gram329_left.bind (run row27686Orientation.signs 39 0x63b8b39898b686a585a398738573a6539652635296a153719741a6219140321086b961a5957487a396a392a390a3a983a27352732173a6539543635296a175a154a1a471a371a621632121303210) = box27686_30_gram330_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x63b8b39898b686a585a398738573a6539652635296a153719741a6219140321086b961a5957487a396a392a390a3a983a27352732173a6539543635296a175a154a1a471a371a621632121303210 box27686_30_gram330_run0_eq (box27686_30_gram330_run32_eq)

def box27686_30_gram330 : Tree 12 := .close 39 0x63b8b39898b686a585a398738573a6539652635296a153719741a6219140321086b961a5957487a396a392a390a3a983a27352732173a6539543635296a175a154a1a471a371a621632121303210
private theorem box27686_30_gram330_checked : box27686_30_gram330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram329_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram330_run (by decide +kernel)

private def box27686_30_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram329_right.bind (run row27686Orientation.signs 29 0x63b8b39898b69652862186b9529661a596a392a39873a27382738173a65395436352a675957487a3a9835273763287a196a175a154a1a471a371))).map Grid.toRows)
private def box27686_30_gram331_run0 : Option (Grid 12) := box27686_30_gram331_run0Rows.map Grid.ofRows
private theorem box27686_30_gram331_run0_eq : (box27686_30_gram329_right.bind (run row27686Orientation.signs 29 0x63b8b39898b69652862186b9529661a596a392a39873a27382738173a65395436352a675957487a3a9835273763287a196a175a154a1a471a371)) = box27686_30_gram331_run0 := by decide +kernel

private theorem box27686_30_gram331_run : box27686_30_gram329_right.bind (run row27686Orientation.signs 29 0x63b8b39898b69652862186b9529661a596a392a39873a27382738173a65395436352a675957487a3a9835273763287a196a175a154a1a471a371) = box27686_30_gram331_run0 :=
  box27686_30_gram331_run0_eq

def box27686_30_gram331 : Tree 12 := .close 29 0x63b8b39898b69652862186b9529661a596a392a39873a27382738173a65395436352a675957487a3a9835273763287a196a175a154a1a471a371
private theorem box27686_30_gram331_checked : box27686_30_gram331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram329_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram331_run (by decide +kernel)

def box27686_30_gram329 : Tree 12 := .split 34 0x9873a2735273217398402130321061a5849397419731a94098409140a98321738073a6539043635284715371a04140312130321087a375a32173a0739143a37143717031 1 10 (114081575582837) box27686_30_gram330 box27686_30_gram331
private theorem box27686_30_gram329_checked : box27686_30_gram329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram328_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram329_run box27686_30_gram329_left_eq box27686_30_gram329_right_eq box27686_30_gram330_checked box27686_30_gram331_checked

private def box27686_30_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram328_right.bind (run row27686Orientation.signs 32 0x86919681986186b996b898b696a561a5a6939562635286b996b896a386212130321086b996b861a5a67596a3827352732173a65363527632862163212130321086b996b861a5a67596a392a398738273527381732173a6536352763287a19741a6218621632191402130321086b961a596a390a3a9839873a2738273527381732173a6539543635296a154716371537197419731a940984091402130321061a5a67587a375a380a3a98352732173a0738073a6537632a3717031))).map Grid.toRows)
private def box27686_30_gram332_run0 : Option (Grid 12) := box27686_30_gram332_run0Rows.map Grid.ofRows
private theorem box27686_30_gram332_run0_eq : (box27686_30_gram328_right.bind (run row27686Orientation.signs 32 0x86919681986186b996b898b696a561a5a6939562635286b996b896a386212130321086b996b861a5a67596a3827352732173a65363527632862163212130321086b996b861a5a67596a392a398738273527381732173a6536352763287a19741a6218621632191402130321086b961a596a390a3a9839873a2738273527381732173a6539543635296a154716371537197419731a940984091402130321061a5a67587a375a380a3a98352732173a0738073a6537632a3717031)) = box27686_30_gram332_run0 := by decide +kernel

private def box27686_30_gram332_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram332_run0.bind (run row27686Orientation.signs 32 0x86919681986186b996b898b696a561a5a6939562635286b996b896a386212130321086b996b861a5a67596a3827352732173a65363527632862163212130321086b996b861a5a67596a392a398738273527381732173a6536352763287a19741a6218621632191402130321086b961a596a390a3a9839873a273))).map Grid.toRows)
private def box27686_30_gram332_run32 : Option (Grid 12) := box27686_30_gram332_run32Rows.map Grid.ofRows
private theorem box27686_30_gram332_run32_eq : (box27686_30_gram332_run0.bind (run row27686Orientation.signs 32 0x86919681986186b996b898b696a561a5a6939562635286b996b896a386212130321086b996b861a5a67596a3827352732173a65363527632862163212130321086b996b861a5a67596a392a398738273527381732173a6536352763287a19741a6218621632191402130321086b961a596a390a3a9839873a273)) = box27686_30_gram332_run32 := by decide +kernel

private def box27686_30_gram332_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram332_run32.bind (run row27686Orientation.signs 29 0x86919681986186b996b898b696a561a5a6939562635286b996b896a386212130321086b996b861a5a67596a3827352732173a653635276328621))).map Grid.toRows)
private def box27686_30_gram332_run64 : Option (Grid 12) := box27686_30_gram332_run64Rows.map Grid.ofRows
private theorem box27686_30_gram332_run64_eq : (box27686_30_gram332_run32.bind (run row27686Orientation.signs 29 0x86919681986186b996b898b696a561a5a6939562635286b996b896a386212130321086b996b861a5a67596a3827352732173a653635276328621)) = box27686_30_gram332_run64 := by decide +kernel

private theorem box27686_30_gram332_run : box27686_30_gram328_right.bind (run row27686Orientation.signs 93 0x86919681986186b996b898b696a561a5a6939562635286b996b896a386212130321086b996b861a5a67596a3827352732173a65363527632862163212130321086b996b861a5a67596a392a398738273527381732173a6536352763287a19741a6218621632191402130321086b961a596a390a3a9839873a2738273527381732173a6539543635296a154716371537197419731a940984091402130321061a5a67587a375a380a3a98352732173a0738073a6537632a3717031) = box27686_30_gram332_run64 :=
  run_from_eq row27686Orientation.signs 32 61 0x86919681986186b996b898b696a561a5a6939562635286b996b896a386212130321086b996b861a5a67596a3827352732173a65363527632862163212130321086b996b861a5a67596a392a398738273527381732173a6536352763287a19741a6218621632191402130321086b961a596a390a3a9839873a2738273527381732173a6539543635296a154716371537197419731a940984091402130321061a5a67587a375a380a3a98352732173a0738073a6537632a3717031 box27686_30_gram332_run0_eq (run_from_eq row27686Orientation.signs 32 29 0x86919681986186b996b898b696a561a5a6939562635286b996b896a386212130321086b996b861a5a67596a3827352732173a65363527632862163212130321086b996b861a5a67596a392a398738273527381732173a6536352763287a19741a6218621632191402130321086b961a596a390a3a9839873a273 box27686_30_gram332_run32_eq (box27686_30_gram332_run64_eq))

def box27686_30_gram332 : Tree 12 := .close 93 0x86919681986186b996b898b696a561a5a6939562635286b996b896a386212130321086b996b861a5a67596a3827352732173a65363527632862163212130321086b996b861a5a67596a392a398738273527381732173a6536352763287a19741a6218621632191402130321086b961a596a390a3a9839873a2738273527381732173a6539543635296a154716371537197419731a940984091402130321061a5a67587a375a380a3a98352732173a0738073a6537632a3717031
private theorem box27686_30_gram332_checked : box27686_30_gram332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram328_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram332_run (by decide +kernel)

def box27686_30_gram328 : Tree 12 := .split 51 0x63523210527321732130321084932173984021303210849321739840213032102130321021736320321080a3849321739043605284715371a041504140312130321087a3847352732173807398539543914387a175a154a1a471a37153714371703121303210 3 7 (-30983639790632) box27686_30_gram329 box27686_30_gram332
private theorem box27686_30_gram328_checked : box27686_30_gram328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram324_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram328_run box27686_30_gram328_left_eq box27686_30_gram328_right_eq box27686_30_gram329_checked box27686_30_gram332_checked

def box27686_30_gram324 : Tree 12 := .split 2 0x21732130 1 7 (-86013174373093) box27686_30_gram325 box27686_30_gram328
private theorem box27686_30_gram324_checked : box27686_30_gram324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram320_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram324_run box27686_30_gram324_left_eq box27686_30_gram324_right_eq box27686_30_gram325_checked box27686_30_gram328_checked

def box27686_30_gram320 : Tree 12 := .split 4 0x327087a3a3717031 1 10 (108467895340888) box27686_30_gram321 box27686_30_gram324
private theorem box27686_30_gram320_checked : box27686_30_gram320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram318_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram320_run box27686_30_gram320_left_eq box27686_30_gram320_right_eq box27686_30_gram321_checked box27686_30_gram324_checked

def box27686_30_gram318 : Tree 12 := .split 6 0x923040313270957443719731 3 7 (-36849439290305) box27686_30_gram319 box27686_30_gram320
private theorem box27686_30_gram318_checked : box27686_30_gram318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram306_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram318_run box27686_30_gram318_left_eq box27686_30_gram318_right_eq box27686_30_gram319_checked box27686_30_gram320_checked

def box27686_30_gram306 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-97240534856991) box27686_30_gram307 box27686_30_gram318
theorem box27686_30_gram306_checked : box27686_30_gram306.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram298_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram306_run box27686_30_gram306_left_eq box27686_30_gram306_right_eq box27686_30_gram307_checked box27686_30_gram318_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
