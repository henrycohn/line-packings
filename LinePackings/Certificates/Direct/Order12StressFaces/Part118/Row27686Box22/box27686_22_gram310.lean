module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_22_gram310_run : box27686_22_gram309_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram309_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram309_left

private def box27686_22_gram310_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram309_left 0 0 3 7 (-5278847594277) false).map Grid.toRows)
private def box27686_22_gram310_left : Option (Grid 12) := box27686_22_gram310_leftRows.map Grid.ofRows
private theorem box27686_22_gram310_left_eq : splitChild? row27686Orientation.signs box27686_22_gram309_left 0 0 3 7 (-5278847594277) false = box27686_22_gram310_left := by decide +kernel

private def box27686_22_gram310_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram309_left 0 0 3 7 (-5278847594277) true).map Grid.toRows)
private def box27686_22_gram310_right : Option (Grid 12) := box27686_22_gram310_rightRows.map Grid.ofRows
private theorem box27686_22_gram310_right_eq : splitChild? row27686Orientation.signs box27686_22_gram309_left 0 0 3 7 (-5278847594277) true = box27686_22_gram310_right := by decide +kernel

private theorem box27686_22_gram311_run : box27686_22_gram310_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram310_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram310_left

private def box27686_22_gram311_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram310_left 0 0 1 7 (-93948630028777) false).map Grid.toRows)
private def box27686_22_gram311_left : Option (Grid 12) := box27686_22_gram311_leftRows.map Grid.ofRows
private theorem box27686_22_gram311_left_eq : splitChild? row27686Orientation.signs box27686_22_gram310_left 0 0 1 7 (-93948630028777) false = box27686_22_gram311_left := by decide +kernel

private def box27686_22_gram311_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram310_left 0 0 1 7 (-93948630028777) true).map Grid.toRows)
private def box27686_22_gram311_right : Option (Grid 12) := box27686_22_gram311_rightRows.map Grid.ofRows
private theorem box27686_22_gram311_right_eq : splitChild? row27686Orientation.signs box27686_22_gram310_left 0 0 1 7 (-93948630028777) true = box27686_22_gram311_right := by decide +kernel

private def box27686_22_gram312_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram311_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_22_gram312_run0 : Option (Grid 12) := box27686_22_gram312_run0Rows.map Grid.ofRows
private theorem box27686_22_gram312_run0_eq : (box27686_22_gram311_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_22_gram312_run0 := by decide +kernel

private theorem box27686_22_gram312_run : box27686_22_gram311_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_22_gram312_run0 :=
  box27686_22_gram312_run0_eq

private def box27686_22_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram312_run0 0 0 1 10 (48313523612990) false).map Grid.toRows)
private def box27686_22_gram312_left : Option (Grid 12) := box27686_22_gram312_leftRows.map Grid.ofRows
private theorem box27686_22_gram312_left_eq : splitChild? row27686Orientation.signs box27686_22_gram312_run0 0 0 1 10 (48313523612990) false = box27686_22_gram312_left := by decide +kernel

private def box27686_22_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram312_run0 0 0 1 10 (48313523612990) true).map Grid.toRows)
private def box27686_22_gram312_right : Option (Grid 12) := box27686_22_gram312_rightRows.map Grid.ofRows
private theorem box27686_22_gram312_right_eq : splitChild? row27686Orientation.signs box27686_22_gram312_run0 0 0 1 10 (48313523612990) true = box27686_22_gram312_right := by decide +kernel

private def box27686_22_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram312_left.bind (run row27686Orientation.signs 20 0x87418490981080949174849397838173807387a143818471983084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_22_gram313_run0 : Option (Grid 12) := box27686_22_gram313_run0Rows.map Grid.ofRows
private theorem box27686_22_gram313_run0_eq : (box27686_22_gram312_left.bind (run row27686Orientation.signs 20 0x87418490981080949174849397838173807387a143818471983084a78173807387a187a3a471a371)) = box27686_22_gram313_run0 := by decide +kernel

private theorem box27686_22_gram313_run : box27686_22_gram312_left.bind (run row27686Orientation.signs 20 0x87418490981080949174849397838173807387a143818471983084a78173807387a187a3a471a371) = box27686_22_gram313_run0 :=
  box27686_22_gram313_run0_eq

def box27686_22_gram313 : Tree 12 := .close 20 0x87418490981080949174849397838173807387a143818471983084a78173807387a187a3a471a371
private theorem box27686_22_gram313_checked : box27686_22_gram313.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram312_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram313_run (by decide +kernel)

private def box27686_22_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram312_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_22_gram314_run0 : Option (Grid 12) := box27686_22_gram314_run0Rows.map Grid.ofRows
private theorem box27686_22_gram314_run0_eq : (box27686_22_gram312_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371)) = box27686_22_gram314_run0 := by decide +kernel

private theorem box27686_22_gram314_run : box27686_22_gram312_right.bind (run row27686Orientation.signs 13 0x8174849398108073914387a14371437587a375a154a1a471a371) = box27686_22_gram314_run0 :=
  box27686_22_gram314_run0_eq

def box27686_22_gram314 : Tree 12 := .close 13 0x8174849398108073914387a14371437587a375a154a1a471a371
private theorem box27686_22_gram314_checked : box27686_22_gram314.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram312_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram314_run (by decide +kernel)

def box27686_22_gram312 : Tree 12 := .split 1 0x7031 1 10 (48313523612990) box27686_22_gram313 box27686_22_gram314
private theorem box27686_22_gram312_checked : box27686_22_gram312.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram311_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram312_run box27686_22_gram312_left_eq box27686_22_gram312_right_eq box27686_22_gram313_checked box27686_22_gram314_checked

private def box27686_22_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram311_right.bind (run row27686Orientation.signs 27 0x71a881a7a187817387a18741718481748493984098108073914387a184714371817387a14381847184a7817387a187a3a471a3717031))).map Grid.toRows)
private def box27686_22_gram315_run0 : Option (Grid 12) := box27686_22_gram315_run0Rows.map Grid.ofRows
private theorem box27686_22_gram315_run0_eq : (box27686_22_gram311_right.bind (run row27686Orientation.signs 27 0x71a881a7a187817387a18741718481748493984098108073914387a184714371817387a14381847184a7817387a187a3a471a3717031)) = box27686_22_gram315_run0 := by decide +kernel

private theorem box27686_22_gram315_run : box27686_22_gram311_right.bind (run row27686Orientation.signs 27 0x71a881a7a187817387a18741718481748493984098108073914387a184714371817387a14381847184a7817387a187a3a471a3717031) = box27686_22_gram315_run0 :=
  box27686_22_gram315_run0_eq

def box27686_22_gram315 : Tree 12 := .close 27 0x71a881a7a187817387a18741718481748493984098108073914387a184714371817387a14381847184a7817387a187a3a471a3717031
private theorem box27686_22_gram315_checked : box27686_22_gram315.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram311_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram315_run (by decide +kernel)

def box27686_22_gram311 : Tree 12 := .split 0 0x0 1 7 (-93948630028777) box27686_22_gram312 box27686_22_gram315
private theorem box27686_22_gram311_checked : box27686_22_gram311.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram310_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram311_run box27686_22_gram311_left_eq box27686_22_gram311_right_eq box27686_22_gram312_checked box27686_22_gram315_checked

private theorem box27686_22_gram316_run : box27686_22_gram310_right.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram310_right :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram310_right

private def box27686_22_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram310_right 0 0 1 7 (-93948630028777) false).map Grid.toRows)
private def box27686_22_gram316_left : Option (Grid 12) := box27686_22_gram316_leftRows.map Grid.ofRows
private theorem box27686_22_gram316_left_eq : splitChild? row27686Orientation.signs box27686_22_gram310_right 0 0 1 7 (-93948630028777) false = box27686_22_gram316_left := by decide +kernel

private def box27686_22_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram310_right 0 0 1 7 (-93948630028777) true).map Grid.toRows)
private def box27686_22_gram316_right : Option (Grid 12) := box27686_22_gram316_rightRows.map Grid.ofRows
private theorem box27686_22_gram316_right_eq : splitChild? row27686Orientation.signs box27686_22_gram310_right 0 0 1 7 (-93948630028777) true = box27686_22_gram316_right := by decide +kernel

private def box27686_22_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram316_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_22_gram317_run0 : Option (Grid 12) := box27686_22_gram317_run0Rows.map Grid.ofRows
private theorem box27686_22_gram317_run0_eq : (box27686_22_gram316_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_22_gram317_run0 := by decide +kernel

private theorem box27686_22_gram317_run : box27686_22_gram316_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_22_gram317_run0 :=
  box27686_22_gram317_run0_eq

private def box27686_22_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram317_run0 0 0 1 10 (48313523612990) false).map Grid.toRows)
private def box27686_22_gram317_left : Option (Grid 12) := box27686_22_gram317_leftRows.map Grid.ofRows
private theorem box27686_22_gram317_left_eq : splitChild? row27686Orientation.signs box27686_22_gram317_run0 0 0 1 10 (48313523612990) false = box27686_22_gram317_left := by decide +kernel

private def box27686_22_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram317_run0 0 0 1 10 (48313523612990) true).map Grid.toRows)
private def box27686_22_gram317_right : Option (Grid 12) := box27686_22_gram317_rightRows.map Grid.ofRows
private theorem box27686_22_gram317_right_eq : splitChild? row27686Orientation.signs box27686_22_gram317_run0 0 0 1 10 (48313523612990) true = box27686_22_gram317_right := by decide +kernel

private def box27686_22_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram317_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_22_gram318_run0 : Option (Grid 12) := box27686_22_gram318_run0Rows.map Grid.ofRows
private theorem box27686_22_gram318_run0_eq : (box27686_22_gram317_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_22_gram318_run0 := by decide +kernel

private theorem box27686_22_gram318_run : box27686_22_gram317_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_22_gram318_run0 :=
  box27686_22_gram318_run0_eq

private def box27686_22_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram318_run0 0 0 3 7 (6571999275863) false).map Grid.toRows)
private def box27686_22_gram318_left : Option (Grid 12) := box27686_22_gram318_leftRows.map Grid.ofRows
private theorem box27686_22_gram318_left_eq : splitChild? row27686Orientation.signs box27686_22_gram318_run0 0 0 3 7 (6571999275863) false = box27686_22_gram318_left := by decide +kernel

private def box27686_22_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram318_run0 0 0 3 7 (6571999275863) true).map Grid.toRows)
private def box27686_22_gram318_right : Option (Grid 12) := box27686_22_gram318_rightRows.map Grid.ofRows
private theorem box27686_22_gram318_right_eq : splitChild? row27686Orientation.signs box27686_22_gram318_run0 0 0 3 7 (6571999275863) true = box27686_22_gram318_right := by decide +kernel

private def box27686_22_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram318_left.bind (run row27686Orientation.signs 12 0x91749783917387a1978098308173807387a187a3a3717031))).map Grid.toRows)
private def box27686_22_gram319_run0 : Option (Grid 12) := box27686_22_gram319_run0Rows.map Grid.ofRows
private theorem box27686_22_gram319_run0_eq : (box27686_22_gram318_left.bind (run row27686Orientation.signs 12 0x91749783917387a1978098308173807387a187a3a3717031)) = box27686_22_gram319_run0 := by decide +kernel

private theorem box27686_22_gram319_run : box27686_22_gram318_left.bind (run row27686Orientation.signs 12 0x91749783917387a1978098308173807387a187a3a3717031) = box27686_22_gram319_run0 :=
  box27686_22_gram319_run0_eq

def box27686_22_gram319 : Tree 12 := .close 12 0x91749783917387a1978098308173807387a187a3a3717031
private theorem box27686_22_gram319_checked : box27686_22_gram319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram318_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram319_run (by decide +kernel)

private def box27686_22_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram318_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371))).map Grid.toRows)
private def box27686_22_gram320_run0 : Option (Grid 12) := box27686_22_gram320_run0Rows.map Grid.ofRows
private theorem box27686_22_gram320_run0_eq : (box27686_22_gram318_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371)) = box27686_22_gram320_run0 := by decide +kernel

private theorem box27686_22_gram320_run : box27686_22_gram318_right.bind (run row27686Orientation.signs 9 0x874184909840983084a7807387a187a3a371) = box27686_22_gram320_run0 :=
  box27686_22_gram320_run0_eq

def box27686_22_gram320 : Tree 12 := .close 9 0x874184909840983084a7807387a187a3a371
private theorem box27686_22_gram320_checked : box27686_22_gram320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram318_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram320_run (by decide +kernel)

def box27686_22_gram318 : Tree 12 := .split 1 0xa471 3 7 (6571999275863) box27686_22_gram319 box27686_22_gram320
private theorem box27686_22_gram318_checked : box27686_22_gram318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram317_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram318_run box27686_22_gram318_left_eq box27686_22_gram318_right_eq box27686_22_gram319_checked box27686_22_gram320_checked

private def box27686_22_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram317_right.bind (run row27686Orientation.signs 18 0x81748493987387a19741918098108173807387a187a3a34191434371437575a154a1a471))).map Grid.toRows)
private def box27686_22_gram321_run0 : Option (Grid 12) := box27686_22_gram321_run0Rows.map Grid.ofRows
private theorem box27686_22_gram321_run0_eq : (box27686_22_gram317_right.bind (run row27686Orientation.signs 18 0x81748493987387a19741918098108173807387a187a3a34191434371437575a154a1a471)) = box27686_22_gram321_run0 := by decide +kernel

private theorem box27686_22_gram321_run : box27686_22_gram317_right.bind (run row27686Orientation.signs 18 0x81748493987387a19741918098108173807387a187a3a34191434371437575a154a1a471) = box27686_22_gram321_run0 :=
  box27686_22_gram321_run0_eq

def box27686_22_gram321 : Tree 12 := .close 18 0x81748493987387a19741918098108173807387a187a3a34191434371437575a154a1a471
private theorem box27686_22_gram321_checked : box27686_22_gram321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram317_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram321_run (by decide +kernel)

def box27686_22_gram317 : Tree 12 := .split 2 0x84717031 1 10 (48313523612990) box27686_22_gram318 box27686_22_gram321
private theorem box27686_22_gram317_checked : box27686_22_gram317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram316_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram317_run box27686_22_gram317_left_eq box27686_22_gram317_right_eq box27686_22_gram318_checked box27686_22_gram321_checked

private def box27686_22_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram316_right.bind (run row27686Orientation.signs 4 0x87a38471a3717031))).map Grid.toRows)
private def box27686_22_gram322_run0 : Option (Grid 12) := box27686_22_gram322_run0Rows.map Grid.ofRows
private theorem box27686_22_gram322_run0_eq : (box27686_22_gram316_right.bind (run row27686Orientation.signs 4 0x87a38471a3717031)) = box27686_22_gram322_run0 := by decide +kernel

private theorem box27686_22_gram322_run : box27686_22_gram316_right.bind (run row27686Orientation.signs 4 0x87a38471a3717031) = box27686_22_gram322_run0 :=
  box27686_22_gram322_run0_eq

private def box27686_22_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram322_run0 0 0 1 10 (48313523612990) false).map Grid.toRows)
private def box27686_22_gram322_left : Option (Grid 12) := box27686_22_gram322_leftRows.map Grid.ofRows
private theorem box27686_22_gram322_left_eq : splitChild? row27686Orientation.signs box27686_22_gram322_run0 0 0 1 10 (48313523612990) false = box27686_22_gram322_left := by decide +kernel

private def box27686_22_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram322_run0 0 0 1 10 (48313523612990) true).map Grid.toRows)
private def box27686_22_gram322_right : Option (Grid 12) := box27686_22_gram322_rightRows.map Grid.ofRows
private theorem box27686_22_gram322_right_eq : splitChild? row27686Orientation.signs box27686_22_gram322_run0 0 0 1 10 (48313523612990) true = box27686_22_gram322_right := by decide +kernel

private def box27686_22_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram322_left.bind (run row27686Orientation.signs 14 0x9810809491749783807387a184719840983084a78173807387a1a471))).map Grid.toRows)
private def box27686_22_gram323_run0 : Option (Grid 12) := box27686_22_gram323_run0Rows.map Grid.ofRows
private theorem box27686_22_gram323_run0_eq : (box27686_22_gram322_left.bind (run row27686Orientation.signs 14 0x9810809491749783807387a184719840983084a78173807387a1a471)) = box27686_22_gram323_run0 := by decide +kernel

private theorem box27686_22_gram323_run : box27686_22_gram322_left.bind (run row27686Orientation.signs 14 0x9810809491749783807387a184719840983084a78173807387a1a471) = box27686_22_gram323_run0 :=
  box27686_22_gram323_run0_eq

def box27686_22_gram323 : Tree 12 := .close 14 0x9810809491749783807387a184719840983084a78173807387a1a471
private theorem box27686_22_gram323_checked : box27686_22_gram323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram322_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram323_run (by decide +kernel)

private def box27686_22_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram322_right.bind (run row27686Orientation.signs 19 0x7193978387a17391978181909180981091749783807387a19840983084a78173807387a1a471))).map Grid.toRows)
private def box27686_22_gram324_run0 : Option (Grid 12) := box27686_22_gram324_run0Rows.map Grid.ofRows
private theorem box27686_22_gram324_run0_eq : (box27686_22_gram322_right.bind (run row27686Orientation.signs 19 0x7193978387a17391978181909180981091749783807387a19840983084a78173807387a1a471)) = box27686_22_gram324_run0 := by decide +kernel

private theorem box27686_22_gram324_run : box27686_22_gram322_right.bind (run row27686Orientation.signs 19 0x7193978387a17391978181909180981091749783807387a19840983084a78173807387a1a471) = box27686_22_gram324_run0 :=
  box27686_22_gram324_run0_eq

def box27686_22_gram324 : Tree 12 := .close 19 0x7193978387a17391978181909180981091749783807387a19840983084a78173807387a1a471
private theorem box27686_22_gram324_checked : box27686_22_gram324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram322_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram324_run (by decide +kernel)

def box27686_22_gram322 : Tree 12 := .split 4 0x87a38471a3717031 1 10 (48313523612990) box27686_22_gram323 box27686_22_gram324
private theorem box27686_22_gram322_checked : box27686_22_gram322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram316_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram322_run box27686_22_gram322_left_eq box27686_22_gram322_right_eq box27686_22_gram323_checked box27686_22_gram324_checked

def box27686_22_gram316 : Tree 12 := .split 0 0x0 1 7 (-93948630028777) box27686_22_gram317 box27686_22_gram322
private theorem box27686_22_gram316_checked : box27686_22_gram316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram310_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram316_run box27686_22_gram316_left_eq box27686_22_gram316_right_eq box27686_22_gram317_checked box27686_22_gram322_checked

def box27686_22_gram310 : Tree 12 := .split 0 0x0 3 7 (-5278847594277) box27686_22_gram311 box27686_22_gram316
theorem box27686_22_gram310_checked : box27686_22_gram310.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram309_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram310_run box27686_22_gram310_left_eq box27686_22_gram310_right_eq box27686_22_gram311_checked box27686_22_gram316_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
