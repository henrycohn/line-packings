module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.Bounds

/-! # Gram checks for row 12133 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_13_gram304_run : box12133_13_gram262_right.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram262_right :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram262_right

private def box12133_13_gram304_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram262_right 0 0 4 8 (103107571433114) false).map Grid.toRows)
private def box12133_13_gram304_left : Option (Grid 12) := box12133_13_gram304_leftRows.map Grid.ofRows
private theorem box12133_13_gram304_left_eq : splitChild? row12133Orientation.signs box12133_13_gram262_right 0 0 4 8 (103107571433114) false = box12133_13_gram304_left := by decide +kernel

private def box12133_13_gram304_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram262_right 0 0 4 8 (103107571433114) true).map Grid.toRows)
private def box12133_13_gram304_right : Option (Grid 12) := box12133_13_gram304_rightRows.map Grid.ofRows
private theorem box12133_13_gram304_right_eq : splitChild? row12133Orientation.signs box12133_13_gram262_right 0 0 4 8 (103107571433114) true = box12133_13_gram304_right := by decide +kernel

private def box12133_13_gram305_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram304_left.bind (run row12133Orientation.signs 1 0x9184))).map Grid.toRows)
private def box12133_13_gram305_run0 : Option (Grid 12) := box12133_13_gram305_run0Rows.map Grid.ofRows
private theorem box12133_13_gram305_run0_eq : (box12133_13_gram304_left.bind (run row12133Orientation.signs 1 0x9184)) = box12133_13_gram305_run0 := by decide +kernel

private theorem box12133_13_gram305_run : box12133_13_gram304_left.bind (run row12133Orientation.signs 1 0x9184) = box12133_13_gram305_run0 :=
  box12133_13_gram305_run0_eq

private def box12133_13_gram305_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram305_run0 0 0 1 10 (163640562402261) false).map Grid.toRows)
private def box12133_13_gram305_left : Option (Grid 12) := box12133_13_gram305_leftRows.map Grid.ofRows
private theorem box12133_13_gram305_left_eq : splitChild? row12133Orientation.signs box12133_13_gram305_run0 0 0 1 10 (163640562402261) false = box12133_13_gram305_left := by decide +kernel

private def box12133_13_gram305_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram305_run0 0 0 1 10 (163640562402261) true).map Grid.toRows)
private def box12133_13_gram305_right : Option (Grid 12) := box12133_13_gram305_rightRows.map Grid.ofRows
private theorem box12133_13_gram305_right_eq : splitChild? row12133Orientation.signs box12133_13_gram305_run0 0 0 1 10 (163640562402261) true = box12133_13_gram305_right := by decide +kernel

private theorem box12133_13_gram306_run : box12133_13_gram305_left.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram305_left :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram305_left

private def box12133_13_gram306_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram305_left 0 0 1 8 (164640929912196) false).map Grid.toRows)
private def box12133_13_gram306_left : Option (Grid 12) := box12133_13_gram306_leftRows.map Grid.ofRows
private theorem box12133_13_gram306_left_eq : splitChild? row12133Orientation.signs box12133_13_gram305_left 0 0 1 8 (164640929912196) false = box12133_13_gram306_left := by decide +kernel

private def box12133_13_gram306_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram305_left 0 0 1 8 (164640929912196) true).map Grid.toRows)
private def box12133_13_gram306_right : Option (Grid 12) := box12133_13_gram306_rightRows.map Grid.ofRows
private theorem box12133_13_gram306_right_eq : splitChild? row12133Orientation.signs box12133_13_gram305_left 0 0 1 8 (164640929912196) true = box12133_13_gram306_right := by decide +kernel

private def box12133_13_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram306_left.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_13_gram307_run0 : Option (Grid 12) := box12133_13_gram307_run0Rows.map Grid.ofRows
private theorem box12133_13_gram307_run0_eq : (box12133_13_gram306_left.bind (run row12133Orientation.signs 1 0x8031)) = box12133_13_gram307_run0 := by decide +kernel

private theorem box12133_13_gram307_run : box12133_13_gram306_left.bind (run row12133Orientation.signs 1 0x8031) = box12133_13_gram307_run0 :=
  box12133_13_gram307_run0_eq

private def box12133_13_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram307_run0 0 0 4 8 (65394931767721) false).map Grid.toRows)
private def box12133_13_gram307_left : Option (Grid 12) := box12133_13_gram307_leftRows.map Grid.ofRows
private theorem box12133_13_gram307_left_eq : splitChild? row12133Orientation.signs box12133_13_gram307_run0 0 0 4 8 (65394931767721) false = box12133_13_gram307_left := by decide +kernel

private def box12133_13_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram307_run0 0 0 4 8 (65394931767721) true).map Grid.toRows)
private def box12133_13_gram307_right : Option (Grid 12) := box12133_13_gram307_rightRows.map Grid.ofRows
private theorem box12133_13_gram307_right_eq : splitChild? row12133Orientation.signs box12133_13_gram307_run0 0 0 4 8 (65394931767721) true = box12133_13_gram307_right := by decide +kernel

private def box12133_13_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram307_left.bind (run row12133Orientation.signs 3 0x903193819184))).map Grid.toRows)
private def box12133_13_gram308_run0 : Option (Grid 12) := box12133_13_gram308_run0Rows.map Grid.ofRows
private theorem box12133_13_gram308_run0_eq : (box12133_13_gram307_left.bind (run row12133Orientation.signs 3 0x903193819184)) = box12133_13_gram308_run0 := by decide +kernel

private theorem box12133_13_gram308_run : box12133_13_gram307_left.bind (run row12133Orientation.signs 3 0x903193819184) = box12133_13_gram308_run0 :=
  box12133_13_gram308_run0_eq

private def box12133_13_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram308_run0 0 0 1 10 (140980850685605) false).map Grid.toRows)
private def box12133_13_gram308_left : Option (Grid 12) := box12133_13_gram308_leftRows.map Grid.ofRows
private theorem box12133_13_gram308_left_eq : splitChild? row12133Orientation.signs box12133_13_gram308_run0 0 0 1 10 (140980850685605) false = box12133_13_gram308_left := by decide +kernel

private def box12133_13_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram308_run0 0 0 1 10 (140980850685605) true).map Grid.toRows)
private def box12133_13_gram308_right : Option (Grid 12) := box12133_13_gram308_rightRows.map Grid.ofRows
private theorem box12133_13_gram308_right_eq : splitChild? row12133Orientation.signs box12133_13_gram308_run0 0 0 1 10 (140980850685605) true = box12133_13_gram308_right := by decide +kernel

private theorem box12133_13_gram309_run : box12133_13_gram308_left.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram308_left :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram308_left

private def box12133_13_gram309_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram308_left 0 0 1 8 (142481401950508) false).map Grid.toRows)
private def box12133_13_gram309_left : Option (Grid 12) := box12133_13_gram309_leftRows.map Grid.ofRows
private theorem box12133_13_gram309_left_eq : splitChild? row12133Orientation.signs box12133_13_gram308_left 0 0 1 8 (142481401950508) false = box12133_13_gram309_left := by decide +kernel

private def box12133_13_gram309_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram308_left 0 0 1 8 (142481401950508) true).map Grid.toRows)
private def box12133_13_gram309_right : Option (Grid 12) := box12133_13_gram309_rightRows.map Grid.ofRows
private theorem box12133_13_gram309_right_eq : splitChild? row12133Orientation.signs box12133_13_gram308_left 0 0 1 8 (142481401950508) true = box12133_13_gram309_right := by decide +kernel

private def box12133_13_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram309_left.bind (run row12133Orientation.signs 4 0xb580b09890818031))).map Grid.toRows)
private def box12133_13_gram310_run0 : Option (Grid 12) := box12133_13_gram310_run0Rows.map Grid.ofRows
private theorem box12133_13_gram310_run0_eq : (box12133_13_gram309_left.bind (run row12133Orientation.signs 4 0xb580b09890818031)) = box12133_13_gram310_run0 := by decide +kernel

private theorem box12133_13_gram310_run : box12133_13_gram309_left.bind (run row12133Orientation.signs 4 0xb580b09890818031) = box12133_13_gram310_run0 :=
  box12133_13_gram310_run0_eq

private def box12133_13_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram310_run0 0 0 4 8 (46538611935024) false).map Grid.toRows)
private def box12133_13_gram310_left : Option (Grid 12) := box12133_13_gram310_leftRows.map Grid.ofRows
private theorem box12133_13_gram310_left_eq : splitChild? row12133Orientation.signs box12133_13_gram310_run0 0 0 4 8 (46538611935024) false = box12133_13_gram310_left := by decide +kernel

private def box12133_13_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram310_run0 0 0 4 8 (46538611935024) true).map Grid.toRows)
private def box12133_13_gram310_right : Option (Grid 12) := box12133_13_gram310_rightRows.map Grid.ofRows
private theorem box12133_13_gram310_right_eq : splitChild? row12133Orientation.signs box12133_13_gram310_run0 0 0 4 8 (46538611935024) true = box12133_13_gram310_right := by decide +kernel

private def box12133_13_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram310_left.bind (run row12133Orientation.signs 7 0x805151a951a4a94154b8b4989184))).map Grid.toRows)
private def box12133_13_gram311_run0 : Option (Grid 12) := box12133_13_gram311_run0Rows.map Grid.ofRows
private theorem box12133_13_gram311_run0_eq : (box12133_13_gram310_left.bind (run row12133Orientation.signs 7 0x805151a951a4a94154b8b4989184)) = box12133_13_gram311_run0 := by decide +kernel

private theorem box12133_13_gram311_run : box12133_13_gram310_left.bind (run row12133Orientation.signs 7 0x805151a951a4a94154b8b4989184) = box12133_13_gram311_run0 :=
  box12133_13_gram311_run0_eq

def box12133_13_gram311 : Tree 12 := .close 7 0x805151a951a4a94154b8b4989184
private theorem box12133_13_gram311_checked : box12133_13_gram311.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram310_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram311_run (by decide +kernel)

private def box12133_13_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram310_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498))).map Grid.toRows)
private def box12133_13_gram312_run0 : Option (Grid 12) := box12133_13_gram312_run0Rows.map Grid.ofRows
private theorem box12133_13_gram312_run0_eq : (box12133_13_gram310_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498)) = box12133_13_gram312_run0 := by decide +kernel

private theorem box12133_13_gram312_run : box12133_13_gram310_right.bind (run row12133Orientation.signs 4 0x108551a454b8b498) = box12133_13_gram312_run0 :=
  box12133_13_gram312_run0_eq

def box12133_13_gram312 : Tree 12 := .close 4 0x108551a454b8b498
private theorem box12133_13_gram312_checked : box12133_13_gram312.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram310_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram312_run (by decide +kernel)

def box12133_13_gram310 : Tree 12 := .split 4 0xb580b09890818031 4 8 (46538611935024) box12133_13_gram311 box12133_13_gram312
private theorem box12133_13_gram310_checked : box12133_13_gram310.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram309_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram310_run box12133_13_gram310_left_eq box12133_13_gram310_right_eq box12133_13_gram311_checked box12133_13_gram312_checked

private def box12133_13_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram309_right.bind (run row12133Orientation.signs 26 0x805151a951a454b8b58151a454b8b58151a454b8b4935183b580b3985398b098b4819381a9419031b19893849184438190818031))).map Grid.toRows)
private def box12133_13_gram313_run0 : Option (Grid 12) := box12133_13_gram313_run0Rows.map Grid.ofRows
private theorem box12133_13_gram313_run0_eq : (box12133_13_gram309_right.bind (run row12133Orientation.signs 26 0x805151a951a454b8b58151a454b8b58151a454b8b4935183b580b3985398b098b4819381a9419031b19893849184438190818031)) = box12133_13_gram313_run0 := by decide +kernel

private theorem box12133_13_gram313_run : box12133_13_gram309_right.bind (run row12133Orientation.signs 26 0x805151a951a454b8b58151a454b8b58151a454b8b4935183b580b3985398b098b4819381a9419031b19893849184438190818031) = box12133_13_gram313_run0 :=
  box12133_13_gram313_run0_eq

def box12133_13_gram313 : Tree 12 := .close 26 0x805151a951a454b8b58151a454b8b58151a454b8b4935183b580b3985398b098b4819381a9419031b19893849184438190818031
private theorem box12133_13_gram313_checked : box12133_13_gram313.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram309_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram313_run (by decide +kernel)

def box12133_13_gram309 : Tree 12 := .split 0 0x0 1 8 (142481401950508) box12133_13_gram310 box12133_13_gram313
private theorem box12133_13_gram309_checked : box12133_13_gram309.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram308_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram309_run box12133_13_gram309_left_eq box12133_13_gram309_right_eq box12133_13_gram310_checked box12133_13_gram313_checked

private def box12133_13_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram308_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4))).map Grid.toRows)
private def box12133_13_gram314_run0 : Option (Grid 12) := box12133_13_gram314_run0Rows.map Grid.ofRows
private theorem box12133_13_gram314_run0_eq : (box12133_13_gram308_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4)) = box12133_13_gram314_run0 := by decide +kernel

private theorem box12133_13_gram314_run : box12133_13_gram308_right.bind (run row12133Orientation.signs 5 0x54a1a941519891a451a4) = box12133_13_gram314_run0 :=
  box12133_13_gram314_run0_eq

private def box12133_13_gram314_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram314_run0 0 0 1 8 (140815549234457) false).map Grid.toRows)
private def box12133_13_gram314_left : Option (Grid 12) := box12133_13_gram314_leftRows.map Grid.ofRows
private theorem box12133_13_gram314_left_eq : splitChild? row12133Orientation.signs box12133_13_gram314_run0 0 0 1 8 (140815549234457) false = box12133_13_gram314_left := by decide +kernel

private def box12133_13_gram314_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram314_run0 0 0 1 8 (140815549234457) true).map Grid.toRows)
private def box12133_13_gram314_right : Option (Grid 12) := box12133_13_gram314_rightRows.map Grid.ofRows
private theorem box12133_13_gram314_right_eq : splitChild? row12133Orientation.signs box12133_13_gram314_run0 0 0 1 8 (140815549234457) true = box12133_13_gram314_right := by decide +kernel

private def box12133_13_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram314_left.bind (run row12133Orientation.signs 12 0xa15454835183538053a953985098a3919381438190818031))).map Grid.toRows)
private def box12133_13_gram315_run0 : Option (Grid 12) := box12133_13_gram315_run0Rows.map Grid.ofRows
private theorem box12133_13_gram315_run0_eq : (box12133_13_gram314_left.bind (run row12133Orientation.signs 12 0xa15454835183538053a953985098a3919381438190818031)) = box12133_13_gram315_run0 := by decide +kernel

private theorem box12133_13_gram315_run : box12133_13_gram314_left.bind (run row12133Orientation.signs 12 0xa15454835183538053a953985098a3919381438190818031) = box12133_13_gram315_run0 :=
  box12133_13_gram315_run0_eq

def box12133_13_gram315 : Tree 12 := .close 12 0xa15454835183538053a953985098a3919381438190818031
private theorem box12133_13_gram315_checked : box12133_13_gram315.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram314_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram315_run (by decide +kernel)

private def box12133_13_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram314_right.bind (run row12133Orientation.signs 4 0xa95151a951989184))).map Grid.toRows)
private def box12133_13_gram316_run0 : Option (Grid 12) := box12133_13_gram316_run0Rows.map Grid.ofRows
private theorem box12133_13_gram316_run0_eq : (box12133_13_gram314_right.bind (run row12133Orientation.signs 4 0xa95151a951989184)) = box12133_13_gram316_run0 := by decide +kernel

private theorem box12133_13_gram316_run : box12133_13_gram314_right.bind (run row12133Orientation.signs 4 0xa95151a951989184) = box12133_13_gram316_run0 :=
  box12133_13_gram316_run0_eq

def box12133_13_gram316 : Tree 12 := .close 4 0xa95151a951989184
private theorem box12133_13_gram316_checked : box12133_13_gram316.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram314_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram316_run (by decide +kernel)

def box12133_13_gram314 : Tree 12 := .split 5 0x54a1a941519891a451a4 1 8 (140815549234457) box12133_13_gram315 box12133_13_gram316
private theorem box12133_13_gram314_checked : box12133_13_gram314.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram308_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram314_run box12133_13_gram314_left_eq box12133_13_gram314_right_eq box12133_13_gram315_checked box12133_13_gram316_checked

def box12133_13_gram308 : Tree 12 := .split 3 0x903193819184 1 10 (140980850685605) box12133_13_gram309 box12133_13_gram314
private theorem box12133_13_gram308_checked : box12133_13_gram308.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram307_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram308_run box12133_13_gram308_left_eq box12133_13_gram308_right_eq box12133_13_gram309_checked box12133_13_gram314_checked

private def box12133_13_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram307_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081))).map Grid.toRows)
private def box12133_13_gram317_run0 : Option (Grid 12) := box12133_13_gram317_run0Rows.map Grid.ofRows
private theorem box12133_13_gram317_run0_eq : (box12133_13_gram307_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081)) = box12133_13_gram317_run0 := by decide +kernel

private theorem box12133_13_gram317_run : box12133_13_gram307_right.bind (run row12133Orientation.signs 4 0xb580b084b4984081) = box12133_13_gram317_run0 :=
  box12133_13_gram317_run0_eq

private def box12133_13_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram317_run0 0 0 1 10 (140980850685605) false).map Grid.toRows)
private def box12133_13_gram317_left : Option (Grid 12) := box12133_13_gram317_leftRows.map Grid.ofRows
private theorem box12133_13_gram317_left_eq : splitChild? row12133Orientation.signs box12133_13_gram317_run0 0 0 1 10 (140980850685605) false = box12133_13_gram317_left := by decide +kernel

private def box12133_13_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram317_run0 0 0 1 10 (140980850685605) true).map Grid.toRows)
private def box12133_13_gram317_right : Option (Grid 12) := box12133_13_gram317_rightRows.map Grid.ofRows
private theorem box12133_13_gram317_right_eq : splitChild? row12133Orientation.signs box12133_13_gram317_run0 0 0 1 10 (140980850685605) true = box12133_13_gram317_right := by decide +kernel

private def box12133_13_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram317_left.bind (run row12133Orientation.signs 1 0xba84))).map Grid.toRows)
private def box12133_13_gram318_run0 : Option (Grid 12) := box12133_13_gram318_run0Rows.map Grid.ofRows
private theorem box12133_13_gram318_run0_eq : (box12133_13_gram317_left.bind (run row12133Orientation.signs 1 0xba84)) = box12133_13_gram318_run0 := by decide +kernel

private theorem box12133_13_gram318_run : box12133_13_gram317_left.bind (run row12133Orientation.signs 1 0xba84) = box12133_13_gram318_run0 :=
  box12133_13_gram318_run0_eq

private def box12133_13_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram318_run0 0 0 1 8 (142481401950508) false).map Grid.toRows)
private def box12133_13_gram318_left : Option (Grid 12) := box12133_13_gram318_leftRows.map Grid.ofRows
private theorem box12133_13_gram318_left_eq : splitChild? row12133Orientation.signs box12133_13_gram318_run0 0 0 1 8 (142481401950508) false = box12133_13_gram318_left := by decide +kernel

private def box12133_13_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram318_run0 0 0 1 8 (142481401950508) true).map Grid.toRows)
private def box12133_13_gram318_right : Option (Grid 12) := box12133_13_gram318_rightRows.map Grid.ofRows
private theorem box12133_13_gram318_right_eq : splitChild? row12133Orientation.signs box12133_13_gram318_run0 0 0 1 8 (142481401950508) true = box12133_13_gram318_right := by decide +kernel

private def box12133_13_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram318_left.bind (run row12133Orientation.signs 32 0xb2a1ba81a271a2b021b021a0ba85a0b4b1a471b3b05272b1b2a1b581a251ba41b73151b8ba85b1a451a4a8b154b85098ba85b1a49084a041b580b198ba8590b49184b0844081a8418031))).map Grid.toRows)
private def box12133_13_gram319_run0 : Option (Grid 12) := box12133_13_gram319_run0Rows.map Grid.ofRows
private theorem box12133_13_gram319_run0_eq : (box12133_13_gram318_left.bind (run row12133Orientation.signs 32 0xb2a1ba81a271a2b021b021a0ba85a0b4b1a471b3b05272b1b2a1b581a251ba41b73151b8ba85b1a451a4a8b154b85098ba85b1a49084a041b580b198ba8590b49184b0844081a8418031)) = box12133_13_gram319_run0 := by decide +kernel

private def box12133_13_gram319_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram319_run0.bind (run row12133Orientation.signs 5 0xb2a1ba81a271a2b021b0))).map Grid.toRows)
private def box12133_13_gram319_run32 : Option (Grid 12) := box12133_13_gram319_run32Rows.map Grid.ofRows
private theorem box12133_13_gram319_run32_eq : (box12133_13_gram319_run0.bind (run row12133Orientation.signs 5 0xb2a1ba81a271a2b021b0)) = box12133_13_gram319_run32 := by decide +kernel

private theorem box12133_13_gram319_run : box12133_13_gram318_left.bind (run row12133Orientation.signs 37 0xb2a1ba81a271a2b021b021a0ba85a0b4b1a471b3b05272b1b2a1b581a251ba41b73151b8ba85b1a451a4a8b154b85098ba85b1a49084a041b580b198ba8590b49184b0844081a8418031) = box12133_13_gram319_run32 :=
  run_from_eq row12133Orientation.signs 32 5 0xb2a1ba81a271a2b021b021a0ba85a0b4b1a471b3b05272b1b2a1b581a251ba41b73151b8ba85b1a451a4a8b154b85098ba85b1a49084a041b580b198ba8590b49184b0844081a8418031 box12133_13_gram319_run0_eq (box12133_13_gram319_run32_eq)

def box12133_13_gram319 : Tree 12 := .close 37 0xb2a1ba81a271a2b021b021a0ba85a0b4b1a471b3b05272b1b2a1b581a251ba41b73151b8ba85b1a451a4a8b154b85098ba85b1a49084a041b580b198ba8590b49184b0844081a8418031
private theorem box12133_13_gram319_checked : box12133_13_gram319.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram318_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram319_run (by decide +kernel)

private def box12133_13_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram318_right.bind (run row12133Orientation.signs 8 0x108551a454b8b581b1a4ba85b184a841))).map Grid.toRows)
private def box12133_13_gram320_run0 : Option (Grid 12) := box12133_13_gram320_run0Rows.map Grid.ofRows
private theorem box12133_13_gram320_run0_eq : (box12133_13_gram318_right.bind (run row12133Orientation.signs 8 0x108551a454b8b581b1a4ba85b184a841)) = box12133_13_gram320_run0 := by decide +kernel

private theorem box12133_13_gram320_run : box12133_13_gram318_right.bind (run row12133Orientation.signs 8 0x108551a454b8b581b1a4ba85b184a841) = box12133_13_gram320_run0 :=
  box12133_13_gram320_run0_eq

def box12133_13_gram320 : Tree 12 := .close 8 0x108551a454b8b581b1a4ba85b184a841
private theorem box12133_13_gram320_checked : box12133_13_gram320.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram318_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram320_run (by decide +kernel)

def box12133_13_gram318 : Tree 12 := .split 1 0xba84 1 8 (142481401950508) box12133_13_gram319 box12133_13_gram320
private theorem box12133_13_gram318_checked : box12133_13_gram318.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram317_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram318_run box12133_13_gram318_left_eq box12133_13_gram318_right_eq box12133_13_gram319_checked box12133_13_gram320_checked

private def box12133_13_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram317_right.bind (run row12133Orientation.signs 4 0xb198519891a451a4))).map Grid.toRows)
private def box12133_13_gram321_run0 : Option (Grid 12) := box12133_13_gram321_run0Rows.map Grid.ofRows
private theorem box12133_13_gram321_run0_eq : (box12133_13_gram317_right.bind (run row12133Orientation.signs 4 0xb198519891a451a4)) = box12133_13_gram321_run0 := by decide +kernel

private theorem box12133_13_gram321_run : box12133_13_gram317_right.bind (run row12133Orientation.signs 4 0xb198519891a451a4) = box12133_13_gram321_run0 :=
  box12133_13_gram321_run0_eq

private def box12133_13_gram321_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram321_run0 0 0 1 8 (142481401950508) false).map Grid.toRows)
private def box12133_13_gram321_left : Option (Grid 12) := box12133_13_gram321_leftRows.map Grid.ofRows
private theorem box12133_13_gram321_left_eq : splitChild? row12133Orientation.signs box12133_13_gram321_run0 0 0 1 8 (142481401950508) false = box12133_13_gram321_left := by decide +kernel

private def box12133_13_gram321_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram321_run0 0 0 1 8 (142481401950508) true).map Grid.toRows)
private def box12133_13_gram321_right : Option (Grid 12) := box12133_13_gram321_rightRows.map Grid.ofRows
private theorem box12133_13_gram321_right_eq : splitChild? row12133Orientation.signs box12133_13_gram321_run0 0 0 1 8 (142481401950508) true = box12133_13_gram321_right := by decide +kernel

private def box12133_13_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram321_left.bind (run row12133Orientation.signs 10 0xba81ba85b1a4b580ba85b084ba814081a8418031))).map Grid.toRows)
private def box12133_13_gram322_run0 : Option (Grid 12) := box12133_13_gram322_run0Rows.map Grid.ofRows
private theorem box12133_13_gram322_run0_eq : (box12133_13_gram321_left.bind (run row12133Orientation.signs 10 0xba81ba85b1a4b580ba85b084ba814081a8418031)) = box12133_13_gram322_run0 := by decide +kernel

private theorem box12133_13_gram322_run : box12133_13_gram321_left.bind (run row12133Orientation.signs 10 0xba81ba85b1a4b580ba85b084ba814081a8418031) = box12133_13_gram322_run0 :=
  box12133_13_gram322_run0_eq

def box12133_13_gram322 : Tree 12 := .close 10 0xba81ba85b1a4b580ba85b084ba814081a8418031
private theorem box12133_13_gram322_checked : box12133_13_gram322.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram321_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram322_run (by decide +kernel)

private def box12133_13_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram321_right.bind (run row12133Orientation.signs 6 0xb841b1a4ba85ba81b581a841))).map Grid.toRows)
private def box12133_13_gram323_run0 : Option (Grid 12) := box12133_13_gram323_run0Rows.map Grid.ofRows
private theorem box12133_13_gram323_run0_eq : (box12133_13_gram321_right.bind (run row12133Orientation.signs 6 0xb841b1a4ba85ba81b581a841)) = box12133_13_gram323_run0 := by decide +kernel

private theorem box12133_13_gram323_run : box12133_13_gram321_right.bind (run row12133Orientation.signs 6 0xb841b1a4ba85ba81b581a841) = box12133_13_gram323_run0 :=
  box12133_13_gram323_run0_eq

def box12133_13_gram323 : Tree 12 := .close 6 0xb841b1a4ba85ba81b581a841
private theorem box12133_13_gram323_checked : box12133_13_gram323.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram321_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram323_run (by decide +kernel)

def box12133_13_gram321 : Tree 12 := .split 4 0xb198519891a451a4 1 8 (142481401950508) box12133_13_gram322 box12133_13_gram323
private theorem box12133_13_gram321_checked : box12133_13_gram321.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram317_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram321_run box12133_13_gram321_left_eq box12133_13_gram321_right_eq box12133_13_gram322_checked box12133_13_gram323_checked

def box12133_13_gram317 : Tree 12 := .split 4 0xb580b084b4984081 1 10 (140980850685605) box12133_13_gram318 box12133_13_gram321
private theorem box12133_13_gram317_checked : box12133_13_gram317.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram307_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram317_run box12133_13_gram317_left_eq box12133_13_gram317_right_eq box12133_13_gram318_checked box12133_13_gram321_checked

def box12133_13_gram307 : Tree 12 := .split 1 0x8031 4 8 (65394931767721) box12133_13_gram308 box12133_13_gram317
private theorem box12133_13_gram307_checked : box12133_13_gram307.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram306_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram307_run box12133_13_gram307_left_eq box12133_13_gram307_right_eq box12133_13_gram308_checked box12133_13_gram317_checked

private def box12133_13_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram306_right.bind (run row12133Orientation.signs 3 0xa94151989184))).map Grid.toRows)
private def box12133_13_gram324_run0 : Option (Grid 12) := box12133_13_gram324_run0Rows.map Grid.ofRows
private theorem box12133_13_gram324_run0_eq : (box12133_13_gram306_right.bind (run row12133Orientation.signs 3 0xa94151989184)) = box12133_13_gram324_run0 := by decide +kernel

private theorem box12133_13_gram324_run : box12133_13_gram306_right.bind (run row12133Orientation.signs 3 0xa94151989184) = box12133_13_gram324_run0 :=
  box12133_13_gram324_run0_eq

private def box12133_13_gram324_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram324_run0 0 0 4 8 (68705863455967) false).map Grid.toRows)
private def box12133_13_gram324_left : Option (Grid 12) := box12133_13_gram324_leftRows.map Grid.ofRows
private theorem box12133_13_gram324_left_eq : splitChild? row12133Orientation.signs box12133_13_gram324_run0 0 0 4 8 (68705863455967) false = box12133_13_gram324_left := by decide +kernel

private def box12133_13_gram324_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram324_run0 0 0 4 8 (68705863455967) true).map Grid.toRows)
private def box12133_13_gram324_right : Option (Grid 12) := box12133_13_gram324_rightRows.map Grid.ofRows
private theorem box12133_13_gram324_right_eq : splitChild? row12133Orientation.signs box12133_13_gram324_run0 0 0 4 8 (68705863455967) true = box12133_13_gram324_right := by decide +kernel

private def box12133_13_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram324_left.bind (run row12133Orientation.signs 9 0xa95151a4549151a95198a194a941a1949184))).map Grid.toRows)
private def box12133_13_gram325_run0 : Option (Grid 12) := box12133_13_gram325_run0Rows.map Grid.ofRows
private theorem box12133_13_gram325_run0_eq : (box12133_13_gram324_left.bind (run row12133Orientation.signs 9 0xa95151a4549151a95198a194a941a1949184)) = box12133_13_gram325_run0 := by decide +kernel

private theorem box12133_13_gram325_run : box12133_13_gram324_left.bind (run row12133Orientation.signs 9 0xa95151a4549151a95198a194a941a1949184) = box12133_13_gram325_run0 :=
  box12133_13_gram325_run0_eq

def box12133_13_gram325 : Tree 12 := .close 9 0xa95151a4549151a95198a194a941a1949184
private theorem box12133_13_gram325_checked : box12133_13_gram325.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram324_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram325_run (by decide +kernel)

private def box12133_13_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram324_right.bind (run row12133Orientation.signs 3 0xba94b184b498))).map Grid.toRows)
private def box12133_13_gram326_run0 : Option (Grid 12) := box12133_13_gram326_run0Rows.map Grid.ofRows
private theorem box12133_13_gram326_run0_eq : (box12133_13_gram324_right.bind (run row12133Orientation.signs 3 0xba94b184b498)) = box12133_13_gram326_run0 := by decide +kernel

private theorem box12133_13_gram326_run : box12133_13_gram324_right.bind (run row12133Orientation.signs 3 0xba94b184b498) = box12133_13_gram326_run0 :=
  box12133_13_gram326_run0_eq

private def box12133_13_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram326_run0 0 0 1 10 (140980850685605) false).map Grid.toRows)
private def box12133_13_gram326_left : Option (Grid 12) := box12133_13_gram326_leftRows.map Grid.ofRows
private theorem box12133_13_gram326_left_eq : splitChild? row12133Orientation.signs box12133_13_gram326_run0 0 0 1 10 (140980850685605) false = box12133_13_gram326_left := by decide +kernel

private def box12133_13_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram326_run0 0 0 1 10 (140980850685605) true).map Grid.toRows)
private def box12133_13_gram326_right : Option (Grid 12) := box12133_13_gram326_rightRows.map Grid.ofRows
private theorem box12133_13_gram326_right_eq : splitChild? row12133Orientation.signs box12133_13_gram326_run0 0 0 1 10 (140980850685605) true = box12133_13_gram326_right := by decide +kernel

private def box12133_13_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram326_left.bind (run row12133Orientation.signs 4 0xb580b031b1a4ba71))).map Grid.toRows)
private def box12133_13_gram327_run0 : Option (Grid 12) := box12133_13_gram327_run0Rows.map Grid.ofRows
private theorem box12133_13_gram327_run0_eq : (box12133_13_gram326_left.bind (run row12133Orientation.signs 4 0xb580b031b1a4ba71)) = box12133_13_gram327_run0 := by decide +kernel

private theorem box12133_13_gram327_run : box12133_13_gram326_left.bind (run row12133Orientation.signs 4 0xb580b031b1a4ba71) = box12133_13_gram327_run0 :=
  box12133_13_gram327_run0_eq

private def box12133_13_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram327_run0 0 0 1 8 (186800457873884) false).map Grid.toRows)
private def box12133_13_gram327_left : Option (Grid 12) := box12133_13_gram327_leftRows.map Grid.ofRows
private theorem box12133_13_gram327_left_eq : splitChild? row12133Orientation.signs box12133_13_gram327_run0 0 0 1 8 (186800457873884) false = box12133_13_gram327_left := by decide +kernel

private def box12133_13_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram327_run0 0 0 1 8 (186800457873884) true).map Grid.toRows)
private def box12133_13_gram327_right : Option (Grid 12) := box12133_13_gram327_rightRows.map Grid.ofRows
private theorem box12133_13_gram327_right_eq : splitChild? row12133Orientation.signs box12133_13_gram327_run0 0 0 1 8 (186800457873884) true = box12133_13_gram327_right := by decide +kernel

private def box12133_13_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram327_left.bind (run row12133Orientation.signs 9 0x51a451ba54b8ba85b581ba41b1a4ba85a841))).map Grid.toRows)
private def box12133_13_gram328_run0 : Option (Grid 12) := box12133_13_gram328_run0Rows.map Grid.ofRows
private theorem box12133_13_gram328_run0_eq : (box12133_13_gram327_left.bind (run row12133Orientation.signs 9 0x51a451ba54b8ba85b581ba41b1a4ba85a841)) = box12133_13_gram328_run0 := by decide +kernel

private theorem box12133_13_gram328_run : box12133_13_gram327_left.bind (run row12133Orientation.signs 9 0x51a451ba54b8ba85b581ba41b1a4ba85a841) = box12133_13_gram328_run0 :=
  box12133_13_gram328_run0_eq

def box12133_13_gram328 : Tree 12 := .close 9 0x51a451ba54b8ba85b581ba41b1a4ba85a841
private theorem box12133_13_gram328_checked : box12133_13_gram328.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram327_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram328_run (by decide +kernel)

private def box12133_13_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram327_right.bind (run row12133Orientation.signs 4 0x51a454b85198b581))).map Grid.toRows)
private def box12133_13_gram329_run0 : Option (Grid 12) := box12133_13_gram329_run0Rows.map Grid.ofRows
private theorem box12133_13_gram329_run0_eq : (box12133_13_gram327_right.bind (run row12133Orientation.signs 4 0x51a454b85198b581)) = box12133_13_gram329_run0 := by decide +kernel

private theorem box12133_13_gram329_run : box12133_13_gram327_right.bind (run row12133Orientation.signs 4 0x51a454b85198b581) = box12133_13_gram329_run0 :=
  box12133_13_gram329_run0_eq

def box12133_13_gram329 : Tree 12 := .close 4 0x51a454b85198b581
private theorem box12133_13_gram329_checked : box12133_13_gram329.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram327_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram329_run (by decide +kernel)

def box12133_13_gram327 : Tree 12 := .split 4 0xb580b031b1a4ba71 1 8 (186800457873884) box12133_13_gram328 box12133_13_gram329
private theorem box12133_13_gram327_checked : box12133_13_gram327.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram326_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram327_run box12133_13_gram327_left_eq box12133_13_gram327_right_eq box12133_13_gram328_checked box12133_13_gram329_checked

private def box12133_13_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram326_right.bind (run row12133Orientation.signs 2 0xb1a4ba71))).map Grid.toRows)
private def box12133_13_gram330_run0 : Option (Grid 12) := box12133_13_gram330_run0Rows.map Grid.ofRows
private theorem box12133_13_gram330_run0_eq : (box12133_13_gram326_right.bind (run row12133Orientation.signs 2 0xb1a4ba71)) = box12133_13_gram330_run0 := by decide +kernel

private theorem box12133_13_gram330_run : box12133_13_gram326_right.bind (run row12133Orientation.signs 2 0xb1a4ba71) = box12133_13_gram330_run0 :=
  box12133_13_gram330_run0_eq

def box12133_13_gram330 : Tree 12 := .close 2 0xb1a4ba71
private theorem box12133_13_gram330_checked : box12133_13_gram330.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram326_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram330_run (by decide +kernel)

def box12133_13_gram326 : Tree 12 := .split 3 0xba94b184b498 1 10 (140980850685605) box12133_13_gram327 box12133_13_gram330
private theorem box12133_13_gram326_checked : box12133_13_gram326.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram324_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram326_run box12133_13_gram326_left_eq box12133_13_gram326_right_eq box12133_13_gram327_checked box12133_13_gram330_checked

def box12133_13_gram324 : Tree 12 := .split 3 0xa94151989184 4 8 (68705863455967) box12133_13_gram325 box12133_13_gram326
private theorem box12133_13_gram324_checked : box12133_13_gram324.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram306_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram324_run box12133_13_gram324_left_eq box12133_13_gram324_right_eq box12133_13_gram325_checked box12133_13_gram326_checked

def box12133_13_gram306 : Tree 12 := .split 0 0x0 1 8 (164640929912196) box12133_13_gram307 box12133_13_gram324
private theorem box12133_13_gram306_checked : box12133_13_gram306.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram305_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram306_run box12133_13_gram306_left_eq box12133_13_gram306_right_eq box12133_13_gram307_checked box12133_13_gram324_checked

private def box12133_13_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram305_right.bind (run row12133Orientation.signs 8 0x8194718391a48194a94191a487a1a941))).map Grid.toRows)
private def box12133_13_gram331_run0 : Option (Grid 12) := box12133_13_gram331_run0Rows.map Grid.ofRows
private theorem box12133_13_gram331_run0_eq : (box12133_13_gram305_right.bind (run row12133Orientation.signs 8 0x8194718391a48194a94191a487a1a941)) = box12133_13_gram331_run0 := by decide +kernel

private theorem box12133_13_gram331_run : box12133_13_gram305_right.bind (run row12133Orientation.signs 8 0x8194718391a48194a94191a487a1a941) = box12133_13_gram331_run0 :=
  box12133_13_gram331_run0_eq

private def box12133_13_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram331_run0 0 0 4 8 (65394931767721) false).map Grid.toRows)
private def box12133_13_gram331_left : Option (Grid 12) := box12133_13_gram331_leftRows.map Grid.ofRows
private theorem box12133_13_gram331_left_eq : splitChild? row12133Orientation.signs box12133_13_gram331_run0 0 0 4 8 (65394931767721) false = box12133_13_gram331_left := by decide +kernel

private def box12133_13_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram331_run0 0 0 4 8 (65394931767721) true).map Grid.toRows)
private def box12133_13_gram331_right : Option (Grid 12) := box12133_13_gram331_rightRows.map Grid.ofRows
private theorem box12133_13_gram331_right_eq : splitChild? row12133Orientation.signs box12133_13_gram331_run0 0 0 4 8 (65394931767721) true = box12133_13_gram331_right := by decide +kernel

private def box12133_13_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram331_left.bind (run row12133Orientation.signs 10 0x705272b175a1b271b731b1985198a19481949184))).map Grid.toRows)
private def box12133_13_gram332_run0 : Option (Grid 12) := box12133_13_gram332_run0Rows.map Grid.ofRows
private theorem box12133_13_gram332_run0_eq : (box12133_13_gram331_left.bind (run row12133Orientation.signs 10 0x705272b175a1b271b731b1985198a19481949184)) = box12133_13_gram332_run0 := by decide +kernel

private theorem box12133_13_gram332_run : box12133_13_gram331_left.bind (run row12133Orientation.signs 10 0x705272b175a1b271b731b1985198a19481949184) = box12133_13_gram332_run0 :=
  box12133_13_gram332_run0_eq

def box12133_13_gram332 : Tree 12 := .close 10 0x705272b175a1b271b731b1985198a19481949184
private theorem box12133_13_gram332_checked : box12133_13_gram332.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram331_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram332_run (by decide +kernel)

private def box12133_13_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram331_right.bind (run row12133Orientation.signs 23 0x705272b175a1b2717251b7315198b1a491a451a4ba9475a1ba71a94154b8b49851989184a1837183b173a871a371))).map Grid.toRows)
private def box12133_13_gram333_run0 : Option (Grid 12) := box12133_13_gram333_run0Rows.map Grid.ofRows
private theorem box12133_13_gram333_run0_eq : (box12133_13_gram331_right.bind (run row12133Orientation.signs 23 0x705272b175a1b2717251b7315198b1a491a451a4ba9475a1ba71a94154b8b49851989184a1837183b173a871a371)) = box12133_13_gram333_run0 := by decide +kernel

private theorem box12133_13_gram333_run : box12133_13_gram331_right.bind (run row12133Orientation.signs 23 0x705272b175a1b2717251b7315198b1a491a451a4ba9475a1ba71a94154b8b49851989184a1837183b173a871a371) = box12133_13_gram333_run0 :=
  box12133_13_gram333_run0_eq

def box12133_13_gram333 : Tree 12 := .close 23 0x705272b175a1b2717251b7315198b1a491a451a4ba9475a1ba71a94154b8b49851989184a1837183b173a871a371
private theorem box12133_13_gram333_checked : box12133_13_gram333.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram331_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram333_run (by decide +kernel)

def box12133_13_gram331 : Tree 12 := .split 8 0x8194718391a48194a94191a487a1a941 4 8 (65394931767721) box12133_13_gram332 box12133_13_gram333
private theorem box12133_13_gram331_checked : box12133_13_gram331.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram305_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram331_run box12133_13_gram331_left_eq box12133_13_gram331_right_eq box12133_13_gram332_checked box12133_13_gram333_checked

def box12133_13_gram305 : Tree 12 := .split 1 0x9184 1 10 (163640562402261) box12133_13_gram306 box12133_13_gram331
private theorem box12133_13_gram305_checked : box12133_13_gram305.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram304_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram305_run box12133_13_gram305_left_eq box12133_13_gram305_right_eq box12133_13_gram306_checked box12133_13_gram331_checked

private def box12133_13_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram304_right.bind (run row12133Orientation.signs 8 0x84b9b49884b9b49884b9b49884b9b498))).map Grid.toRows)
private def box12133_13_gram334_run0 : Option (Grid 12) := box12133_13_gram334_run0Rows.map Grid.ofRows
private theorem box12133_13_gram334_run0_eq : (box12133_13_gram304_right.bind (run row12133Orientation.signs 8 0x84b9b49884b9b49884b9b49884b9b498)) = box12133_13_gram334_run0 := by decide +kernel

private theorem box12133_13_gram334_run : box12133_13_gram304_right.bind (run row12133Orientation.signs 8 0x84b9b49884b9b49884b9b49884b9b498) = box12133_13_gram334_run0 :=
  box12133_13_gram334_run0_eq

def box12133_13_gram334 : Tree 12 := .close 8 0x84b9b49884b9b49884b9b49884b9b498
private theorem box12133_13_gram334_checked : box12133_13_gram334.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram304_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram334_run (by decide +kernel)

def box12133_13_gram304 : Tree 12 := .split 0 0x0 4 8 (103107571433114) box12133_13_gram305 box12133_13_gram334
theorem box12133_13_gram304_checked : box12133_13_gram304.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram262_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram304_run box12133_13_gram304_left_eq box12133_13_gram304_right_eq box12133_13_gram305_checked box12133_13_gram334_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
