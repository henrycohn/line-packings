module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_12_gram24_run : box27686_12_gram23_left.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram23_left :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram23_left

private def box27686_12_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram23_left 0 0 1 7 (-159657939421677) false).map Grid.toRows)
private def box27686_12_gram24_left : Option (Grid 12) := box27686_12_gram24_leftRows.map Grid.ofRows
private theorem box27686_12_gram24_left_eq : splitChild? row27686Orientation.signs box27686_12_gram23_left 0 0 1 7 (-159657939421677) false = box27686_12_gram24_left := by decide +kernel

private def box27686_12_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram23_left 0 0 1 7 (-159657939421677) true).map Grid.toRows)
private def box27686_12_gram24_right : Option (Grid 12) := box27686_12_gram24_rightRows.map Grid.ofRows
private theorem box27686_12_gram24_right_eq : splitChild? row27686Orientation.signs box27686_12_gram23_left 0 0 1 7 (-159657939421677) true = box27686_12_gram24_right := by decide +kernel

private def box27686_12_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram24_left.bind (run row27686Orientation.signs 7 0x4351974091745471974175417031))).map Grid.toRows)
private def box27686_12_gram25_run0 : Option (Grid 12) := box27686_12_gram25_run0Rows.map Grid.ofRows
private theorem box27686_12_gram25_run0_eq : (box27686_12_gram24_left.bind (run row27686Orientation.signs 7 0x4351974091745471974175417031)) = box27686_12_gram25_run0 := by decide +kernel

private theorem box27686_12_gram25_run : box27686_12_gram24_left.bind (run row27686Orientation.signs 7 0x4351974091745471974175417031) = box27686_12_gram25_run0 :=
  box27686_12_gram25_run0_eq

private def box27686_12_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram25_run0 0 0 1 10 (66595385197877) false).map Grid.toRows)
private def box27686_12_gram25_left : Option (Grid 12) := box27686_12_gram25_leftRows.map Grid.ofRows
private theorem box27686_12_gram25_left_eq : splitChild? row27686Orientation.signs box27686_12_gram25_run0 0 0 1 10 (66595385197877) false = box27686_12_gram25_left := by decide +kernel

private def box27686_12_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram25_run0 0 0 1 10 (66595385197877) true).map Grid.toRows)
private def box27686_12_gram25_right : Option (Grid 12) := box27686_12_gram25_rightRows.map Grid.ofRows
private theorem box27686_12_gram25_right_eq : splitChild? row27686Orientation.signs box27686_12_gram25_run0 0 0 1 10 (66595385197877) true = box27686_12_gram25_right := by decide +kernel

private def box27686_12_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram25_left.bind (run row27686Orientation.signs 32 0x71a4a47170314031734171a4a174a4714371437071a4a1744391a4717341703171a4a17491734391a471974071a4a1749173a47171a4a174a471703171a4a174a451))).map Grid.toRows)
private def box27686_12_gram26_run0 : Option (Grid 12) := box27686_12_gram26_run0Rows.map Grid.ofRows
private theorem box27686_12_gram26_run0_eq : (box27686_12_gram25_left.bind (run row27686Orientation.signs 32 0x71a4a47170314031734171a4a174a4714371437071a4a1744391a4717341703171a4a17491734391a471974071a4a1749173a47171a4a174a471703171a4a174a451)) = box27686_12_gram26_run0 := by decide +kernel

private def box27686_12_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram26_run0.bind (run row27686Orientation.signs 1 0x71a4))).map Grid.toRows)
private def box27686_12_gram26_run32 : Option (Grid 12) := box27686_12_gram26_run32Rows.map Grid.ofRows
private theorem box27686_12_gram26_run32_eq : (box27686_12_gram26_run0.bind (run row27686Orientation.signs 1 0x71a4)) = box27686_12_gram26_run32 := by decide +kernel

private theorem box27686_12_gram26_run : box27686_12_gram25_left.bind (run row27686Orientation.signs 33 0x71a4a47170314031734171a4a174a4714371437071a4a1744391a4717341703171a4a17491734391a471974071a4a1749173a47171a4a174a471703171a4a174a451) = box27686_12_gram26_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x71a4a47170314031734171a4a174a4714371437071a4a1744391a4717341703171a4a17491734391a471974071a4a1749173a47171a4a174a471703171a4a174a451 box27686_12_gram26_run0_eq (box27686_12_gram26_run32_eq)

private def box27686_12_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram26_run32 0 0 1 10 (44737980507596) false).map Grid.toRows)
private def box27686_12_gram26_left : Option (Grid 12) := box27686_12_gram26_leftRows.map Grid.ofRows
private theorem box27686_12_gram26_left_eq : splitChild? row27686Orientation.signs box27686_12_gram26_run32 0 0 1 10 (44737980507596) false = box27686_12_gram26_left := by decide +kernel

private def box27686_12_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram26_run32 0 0 1 10 (44737980507596) true).map Grid.toRows)
private def box27686_12_gram26_right : Option (Grid 12) := box27686_12_gram26_rightRows.map Grid.ofRows
private theorem box27686_12_gram26_right_eq : splitChild? row27686Orientation.signs box27686_12_gram26_run32 0 0 1 10 (44737980507596) true = box27686_12_gram26_right := by decide +kernel

private def box27686_12_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram26_left.bind (run row27686Orientation.signs 2 0x705275a1))).map Grid.toRows)
private def box27686_12_gram27_run0 : Option (Grid 12) := box27686_12_gram27_run0Rows.map Grid.ofRows
private theorem box27686_12_gram27_run0_eq : (box27686_12_gram26_left.bind (run row27686Orientation.signs 2 0x705275a1)) = box27686_12_gram27_run0 := by decide +kernel

private theorem box27686_12_gram27_run : box27686_12_gram26_left.bind (run row27686Orientation.signs 2 0x705275a1) = box27686_12_gram27_run0 :=
  box27686_12_gram27_run0_eq

def box27686_12_gram27 : Tree 12 := .close 2 0x705275a1
private theorem box27686_12_gram27_checked : box27686_12_gram27.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram26_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram27_run (by decide +kernel)

private def box27686_12_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram26_right.bind (run row27686Orientation.signs 32 0x10a5a094a9839073507298a175a1a471a3417031987073a871a4a97487a380a38793a983a0838091a4714371a3417341a041983171a49173a471734197409140))).map Grid.toRows)
private def box27686_12_gram28_run0 : Option (Grid 12) := box27686_12_gram28_run0Rows.map Grid.ofRows
private theorem box27686_12_gram28_run0_eq : (box27686_12_gram26_right.bind (run row27686Orientation.signs 32 0x10a5a094a9839073507298a175a1a471a3417031987073a871a4a97487a380a38793a983a0838091a4714371a3417341a041983171a49173a471734197409140)) = box27686_12_gram28_run0 := by decide +kernel

private theorem box27686_12_gram28_run : box27686_12_gram26_right.bind (run row27686Orientation.signs 32 0x10a5a094a9839073507298a175a1a471a3417031987073a871a4a97487a380a38793a983a0838091a4714371a3417341a041983171a49173a471734197409140) = box27686_12_gram28_run0 :=
  box27686_12_gram28_run0_eq

def box27686_12_gram28 : Tree 12 := .close 32 0x10a5a094a9839073507298a175a1a471a3417031987073a871a4a97487a380a38793a983a0838091a4714371a3417341a041983171a49173a471734197409140
private theorem box27686_12_gram28_checked : box27686_12_gram28.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram26_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram28_run (by decide +kernel)

def box27686_12_gram26 : Tree 12 := .split 33 0x71a4a47170314031734171a4a174a4714371437071a4a1744391a4717341703171a4a17491734391a471974071a4a1749173a47171a4a174a471703171a4a174a451 1 10 (44737980507596) box27686_12_gram27 box27686_12_gram28
private theorem box27686_12_gram26_checked : box27686_12_gram26.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram25_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram26_run box27686_12_gram26_left_eq box27686_12_gram26_right_eq box27686_12_gram27_checked box27686_12_gram28_checked

private def box27686_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram25_right.bind (run row27686Orientation.signs 2 0xa974a471))).map Grid.toRows)
private def box27686_12_gram29_run0 : Option (Grid 12) := box27686_12_gram29_run0Rows.map Grid.ofRows
private theorem box27686_12_gram29_run0_eq : (box27686_12_gram25_right.bind (run row27686Orientation.signs 2 0xa974a471)) = box27686_12_gram29_run0 := by decide +kernel

private theorem box27686_12_gram29_run : box27686_12_gram25_right.bind (run row27686Orientation.signs 2 0xa974a471) = box27686_12_gram29_run0 :=
  box27686_12_gram29_run0_eq

private def box27686_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram29_run0 0 0 3 7 (-57675963514456) false).map Grid.toRows)
private def box27686_12_gram29_left : Option (Grid 12) := box27686_12_gram29_leftRows.map Grid.ofRows
private theorem box27686_12_gram29_left_eq : splitChild? row27686Orientation.signs box27686_12_gram29_run0 0 0 3 7 (-57675963514456) false = box27686_12_gram29_left := by decide +kernel

private def box27686_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram29_run0 0 0 3 7 (-57675963514456) true).map Grid.toRows)
private def box27686_12_gram29_right : Option (Grid 12) := box27686_12_gram29_rightRows.map Grid.ofRows
private theorem box27686_12_gram29_right_eq : splitChild? row27686Orientation.signs box27686_12_gram29_run0 0 0 3 7 (-57675963514456) true = box27686_12_gram29_right := by decide +kernel

private def box27686_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram29_left.bind (run row27686Orientation.signs 18 0x41734371713073a88793a34173419831713091734391a471703197407130917370317130))).map Grid.toRows)
private def box27686_12_gram30_run0 : Option (Grid 12) := box27686_12_gram30_run0Rows.map Grid.ofRows
private theorem box27686_12_gram30_run0_eq : (box27686_12_gram29_left.bind (run row27686Orientation.signs 18 0x41734371713073a88793a34173419831713091734391a471703197407130917370317130)) = box27686_12_gram30_run0 := by decide +kernel

private theorem box27686_12_gram30_run : box27686_12_gram29_left.bind (run row27686Orientation.signs 18 0x41734371713073a88793a34173419831713091734391a471703197407130917370317130) = box27686_12_gram30_run0 :=
  box27686_12_gram30_run0_eq

def box27686_12_gram30 : Tree 12 := .close 18 0x41734371713073a88793a34173419831713091734391a471703197407130917370317130
private theorem box27686_12_gram30_checked : box27686_12_gram30.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram29_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram30_run (by decide +kernel)

private def box27686_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram29_right.bind (run row27686Orientation.signs 9 0x974071309073703140314370713070317130))).map Grid.toRows)
private def box27686_12_gram31_run0 : Option (Grid 12) := box27686_12_gram31_run0Rows.map Grid.ofRows
private theorem box27686_12_gram31_run0_eq : (box27686_12_gram29_right.bind (run row27686Orientation.signs 9 0x974071309073703140314370713070317130)) = box27686_12_gram31_run0 := by decide +kernel

private theorem box27686_12_gram31_run : box27686_12_gram29_right.bind (run row27686Orientation.signs 9 0x974071309073703140314370713070317130) = box27686_12_gram31_run0 :=
  box27686_12_gram31_run0_eq

private def box27686_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram31_run0 0 0 1 10 (89861023753827) false).map Grid.toRows)
private def box27686_12_gram31_left : Option (Grid 12) := box27686_12_gram31_leftRows.map Grid.ofRows
private theorem box27686_12_gram31_left_eq : splitChild? row27686Orientation.signs box27686_12_gram31_run0 0 0 1 10 (89861023753827) false = box27686_12_gram31_left := by decide +kernel

private def box27686_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram31_run0 0 0 1 10 (89861023753827) true).map Grid.toRows)
private def box27686_12_gram31_right : Option (Grid 12) := box27686_12_gram31_rightRows.map Grid.ofRows
private theorem box27686_12_gram31_right_eq : splitChild? row27686Orientation.signs box27686_12_gram31_run0 0 0 1 10 (89861023753827) true = box27686_12_gram31_right := by decide +kernel

private def box27686_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram31_left.bind (run row27686Orientation.signs 10 0x90a7a094a983987087a380a3a073a341a041a471))).map Grid.toRows)
private def box27686_12_gram32_run0 : Option (Grid 12) := box27686_12_gram32_run0Rows.map Grid.ofRows
private theorem box27686_12_gram32_run0_eq : (box27686_12_gram31_left.bind (run row27686Orientation.signs 10 0x90a7a094a983987087a380a3a073a341a041a471)) = box27686_12_gram32_run0 := by decide +kernel

private theorem box27686_12_gram32_run : box27686_12_gram31_left.bind (run row27686Orientation.signs 10 0x90a7a094a983987087a380a3a073a341a041a471) = box27686_12_gram32_run0 :=
  box27686_12_gram32_run0_eq

def box27686_12_gram32 : Tree 12 := .close 10 0x90a7a094a983987087a380a3a073a341a041a471
private theorem box27686_12_gram32_checked : box27686_12_gram32.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram31_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram32_run (by decide +kernel)

private def box27686_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram31_right.bind (run row27686Orientation.signs 8 0x73a88793987087a380a3a341a041a471))).map Grid.toRows)
private def box27686_12_gram33_run0 : Option (Grid 12) := box27686_12_gram33_run0Rows.map Grid.ofRows
private theorem box27686_12_gram33_run0_eq : (box27686_12_gram31_right.bind (run row27686Orientation.signs 8 0x73a88793987087a380a3a341a041a471)) = box27686_12_gram33_run0 := by decide +kernel

private theorem box27686_12_gram33_run : box27686_12_gram31_right.bind (run row27686Orientation.signs 8 0x73a88793987087a380a3a341a041a471) = box27686_12_gram33_run0 :=
  box27686_12_gram33_run0_eq

def box27686_12_gram33 : Tree 12 := .close 8 0x73a88793987087a380a3a341a041a471
private theorem box27686_12_gram33_checked : box27686_12_gram33.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram31_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram33_run (by decide +kernel)

def box27686_12_gram31 : Tree 12 := .split 9 0x974071309073703140314370713070317130 1 10 (89861023753827) box27686_12_gram32 box27686_12_gram33
private theorem box27686_12_gram31_checked : box27686_12_gram31.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram29_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram31_run box27686_12_gram31_left_eq box27686_12_gram31_right_eq box27686_12_gram32_checked box27686_12_gram33_checked

def box27686_12_gram29 : Tree 12 := .split 2 0xa974a471 3 7 (-57675963514456) box27686_12_gram30 box27686_12_gram31
private theorem box27686_12_gram29_checked : box27686_12_gram29.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram25_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram29_run box27686_12_gram29_left_eq box27686_12_gram29_right_eq box27686_12_gram30_checked box27686_12_gram31_checked

def box27686_12_gram25 : Tree 12 := .split 7 0x4351974091745471974175417031 1 10 (66595385197877) box27686_12_gram26 box27686_12_gram29
private theorem box27686_12_gram25_checked : box27686_12_gram25.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram24_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram25_run box27686_12_gram25_left_eq box27686_12_gram25_right_eq box27686_12_gram26_checked box27686_12_gram29_checked

private def box27686_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram24_right.bind (run row27686Orientation.signs 2 0x54719741))).map Grid.toRows)
private def box27686_12_gram34_run0 : Option (Grid 12) := box27686_12_gram34_run0Rows.map Grid.ofRows
private theorem box27686_12_gram34_run0_eq : (box27686_12_gram24_right.bind (run row27686Orientation.signs 2 0x54719741)) = box27686_12_gram34_run0 := by decide +kernel

private theorem box27686_12_gram34_run : box27686_12_gram24_right.bind (run row27686Orientation.signs 2 0x54719741) = box27686_12_gram34_run0 :=
  box27686_12_gram34_run0_eq

private def box27686_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram34_run0 0 0 1 10 (66595385197877) false).map Grid.toRows)
private def box27686_12_gram34_left : Option (Grid 12) := box27686_12_gram34_leftRows.map Grid.ofRows
private theorem box27686_12_gram34_left_eq : splitChild? row27686Orientation.signs box27686_12_gram34_run0 0 0 1 10 (66595385197877) false = box27686_12_gram34_left := by decide +kernel

private def box27686_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram34_run0 0 0 1 10 (66595385197877) true).map Grid.toRows)
private def box27686_12_gram34_right : Option (Grid 12) := box27686_12_gram34_rightRows.map Grid.ofRows
private theorem box27686_12_gram34_right_eq : splitChild? row27686Orientation.signs box27686_12_gram34_run0 0 0 1 10 (66595385197877) true = box27686_12_gram34_right := by decide +kernel

private def box27686_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram34_left.bind (run row27686Orientation.signs 2 0x75a154a1))).map Grid.toRows)
private def box27686_12_gram35_run0 : Option (Grid 12) := box27686_12_gram35_run0Rows.map Grid.ofRows
private theorem box27686_12_gram35_run0_eq : (box27686_12_gram34_left.bind (run row27686Orientation.signs 2 0x75a154a1)) = box27686_12_gram35_run0 := by decide +kernel

private theorem box27686_12_gram35_run : box27686_12_gram34_left.bind (run row27686Orientation.signs 2 0x75a154a1) = box27686_12_gram35_run0 :=
  box27686_12_gram35_run0_eq

private def box27686_12_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram35_run0 0 0 3 7 (-57675963514456) false).map Grid.toRows)
private def box27686_12_gram35_left : Option (Grid 12) := box27686_12_gram35_leftRows.map Grid.ofRows
private theorem box27686_12_gram35_left_eq : splitChild? row27686Orientation.signs box27686_12_gram35_run0 0 0 3 7 (-57675963514456) false = box27686_12_gram35_left := by decide +kernel

private def box27686_12_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram35_run0 0 0 3 7 (-57675963514456) true).map Grid.toRows)
private def box27686_12_gram35_right : Option (Grid 12) := box27686_12_gram35_rightRows.map Grid.ofRows
private theorem box27686_12_gram35_right_eq : splitChild? row27686Orientation.signs box27686_12_gram35_run0 0 0 3 7 (-57675963514456) true = box27686_12_gram35_right := by decide +kernel

private def box27686_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram35_left.bind (run row27686Orientation.signs 10 0x4173714343919173974097419173734143757031))).map Grid.toRows)
private def box27686_12_gram36_run0 : Option (Grid 12) := box27686_12_gram36_run0Rows.map Grid.ofRows
private theorem box27686_12_gram36_run0_eq : (box27686_12_gram35_left.bind (run row27686Orientation.signs 10 0x4173714343919173974097419173734143757031)) = box27686_12_gram36_run0 := by decide +kernel

private theorem box27686_12_gram36_run : box27686_12_gram35_left.bind (run row27686Orientation.signs 10 0x4173714343919173974097419173734143757031) = box27686_12_gram36_run0 :=
  box27686_12_gram36_run0_eq

def box27686_12_gram36 : Tree 12 := .close 10 0x4173714343919173974097419173734143757031
private theorem box27686_12_gram36_checked : box27686_12_gram36.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram35_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram36_run (by decide +kernel)

private theorem box27686_12_gram37_run : box27686_12_gram35_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram35_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram35_right

private def box27686_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram35_right 0 0 1 7 (-136392300865727) false).map Grid.toRows)
private def box27686_12_gram37_left : Option (Grid 12) := box27686_12_gram37_leftRows.map Grid.ofRows
private theorem box27686_12_gram37_left_eq : splitChild? row27686Orientation.signs box27686_12_gram35_right 0 0 1 7 (-136392300865727) false = box27686_12_gram37_left := by decide +kernel

private def box27686_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram35_right 0 0 1 7 (-136392300865727) true).map Grid.toRows)
private def box27686_12_gram37_right : Option (Grid 12) := box27686_12_gram37_rightRows.map Grid.ofRows
private theorem box27686_12_gram37_right_eq : splitChild? row27686Orientation.signs box27686_12_gram35_right 0 0 1 7 (-136392300865727) true = box27686_12_gram37_right := by decide +kernel

private def box27686_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram37_left.bind (run row27686Orientation.signs 7 0x73a88793983191739740a3717031))).map Grid.toRows)
private def box27686_12_gram38_run0 : Option (Grid 12) := box27686_12_gram38_run0Rows.map Grid.ofRows
private theorem box27686_12_gram38_run0_eq : (box27686_12_gram37_left.bind (run row27686Orientation.signs 7 0x73a88793983191739740a3717031)) = box27686_12_gram38_run0 := by decide +kernel

private theorem box27686_12_gram38_run : box27686_12_gram37_left.bind (run row27686Orientation.signs 7 0x73a88793983191739740a3717031) = box27686_12_gram38_run0 :=
  box27686_12_gram38_run0_eq

def box27686_12_gram38 : Tree 12 := .close 7 0x73a88793983191739740a3717031
private theorem box27686_12_gram38_checked : box27686_12_gram38.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram38_run (by decide +kernel)

private def box27686_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram37_right.bind (run row27686Orientation.signs 5 0x4173437143a7a471a371))).map Grid.toRows)
private def box27686_12_gram39_run0 : Option (Grid 12) := box27686_12_gram39_run0Rows.map Grid.ofRows
private theorem box27686_12_gram39_run0_eq : (box27686_12_gram37_right.bind (run row27686Orientation.signs 5 0x4173437143a7a471a371)) = box27686_12_gram39_run0 := by decide +kernel

private theorem box27686_12_gram39_run : box27686_12_gram37_right.bind (run row27686Orientation.signs 5 0x4173437143a7a471a371) = box27686_12_gram39_run0 :=
  box27686_12_gram39_run0_eq

def box27686_12_gram39 : Tree 12 := .close 5 0x4173437143a7a471a371
private theorem box27686_12_gram39_checked : box27686_12_gram39.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram39_run (by decide +kernel)

def box27686_12_gram37 : Tree 12 := .split 0 0x0 1 7 (-136392300865727) box27686_12_gram38 box27686_12_gram39
private theorem box27686_12_gram37_checked : box27686_12_gram37.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram35_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram37_run box27686_12_gram37_left_eq box27686_12_gram37_right_eq box27686_12_gram38_checked box27686_12_gram39_checked

def box27686_12_gram35 : Tree 12 := .split 2 0x75a154a1 3 7 (-57675963514456) box27686_12_gram36 box27686_12_gram37
private theorem box27686_12_gram35_checked : box27686_12_gram35.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram34_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram35_run box27686_12_gram35_left_eq box27686_12_gram35_right_eq box27686_12_gram36_checked box27686_12_gram37_checked

private def box27686_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram34_right.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_12_gram40_run0 : Option (Grid 12) := box27686_12_gram40_run0Rows.map Grid.ofRows
private theorem box27686_12_gram40_run0_eq : (box27686_12_gram34_right.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_12_gram40_run0 := by decide +kernel

private theorem box27686_12_gram40_run : box27686_12_gram34_right.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_12_gram40_run0 :=
  box27686_12_gram40_run0_eq

private def box27686_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram40_run0 0 0 3 7 (-57675963514456) false).map Grid.toRows)
private def box27686_12_gram40_left : Option (Grid 12) := box27686_12_gram40_leftRows.map Grid.ofRows
private theorem box27686_12_gram40_left_eq : splitChild? row27686Orientation.signs box27686_12_gram40_run0 0 0 3 7 (-57675963514456) false = box27686_12_gram40_left := by decide +kernel

private def box27686_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram40_run0 0 0 3 7 (-57675963514456) true).map Grid.toRows)
private def box27686_12_gram40_right : Option (Grid 12) := box27686_12_gram40_rightRows.map Grid.ofRows
private theorem box27686_12_gram40_right_eq : splitChild? row27686Orientation.signs box27686_12_gram40_run0 0 0 3 7 (-57675963514456) true = box27686_12_gram40_right := by decide +kernel

private def box27686_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram40_left.bind (run row27686Orientation.signs 11 0x41737143439191739740974191749731703173414375))).map Grid.toRows)
private def box27686_12_gram41_run0 : Option (Grid 12) := box27686_12_gram41_run0Rows.map Grid.ofRows
private theorem box27686_12_gram41_run0_eq : (box27686_12_gram40_left.bind (run row27686Orientation.signs 11 0x41737143439191739740974191749731703173414375)) = box27686_12_gram41_run0 := by decide +kernel

private theorem box27686_12_gram41_run : box27686_12_gram40_left.bind (run row27686Orientation.signs 11 0x41737143439191739740974191749731703173414375) = box27686_12_gram41_run0 :=
  box27686_12_gram41_run0_eq

def box27686_12_gram41 : Tree 12 := .close 11 0x41737143439191739740974191749731703173414375
private theorem box27686_12_gram41_checked : box27686_12_gram41.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram41_run (by decide +kernel)

private theorem box27686_12_gram42_run : box27686_12_gram40_right.bind (run row27686Orientation.signs 0 0x0) = box27686_12_gram40_right :=
  run_from_zero row27686Orientation.signs 0 box27686_12_gram40_right

private def box27686_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram40_right 0 0 1 7 (-136392300865727) false).map Grid.toRows)
private def box27686_12_gram42_left : Option (Grid 12) := box27686_12_gram42_leftRows.map Grid.ofRows
private theorem box27686_12_gram42_left_eq : splitChild? row27686Orientation.signs box27686_12_gram40_right 0 0 1 7 (-136392300865727) false = box27686_12_gram42_left := by decide +kernel

private def box27686_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram40_right 0 0 1 7 (-136392300865727) true).map Grid.toRows)
private def box27686_12_gram42_right : Option (Grid 12) := box27686_12_gram42_rightRows.map Grid.ofRows
private theorem box27686_12_gram42_right_eq : splitChild? row27686Orientation.signs box27686_12_gram40_right 0 0 1 7 (-136392300865727) true = box27686_12_gram42_right := by decide +kernel

private def box27686_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram42_left.bind (run row27686Orientation.signs 7 0x73a88793983191739740a3717031))).map Grid.toRows)
private def box27686_12_gram43_run0 : Option (Grid 12) := box27686_12_gram43_run0Rows.map Grid.ofRows
private theorem box27686_12_gram43_run0_eq : (box27686_12_gram42_left.bind (run row27686Orientation.signs 7 0x73a88793983191739740a3717031)) = box27686_12_gram43_run0 := by decide +kernel

private theorem box27686_12_gram43_run : box27686_12_gram42_left.bind (run row27686Orientation.signs 7 0x73a88793983191739740a3717031) = box27686_12_gram43_run0 :=
  box27686_12_gram43_run0_eq

def box27686_12_gram43 : Tree 12 := .close 7 0x73a88793983191739740a3717031
private theorem box27686_12_gram43_checked : box27686_12_gram43.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram43_run (by decide +kernel)

private def box27686_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram42_right.bind (run row27686Orientation.signs 4 0x41734371437575a1))).map Grid.toRows)
private def box27686_12_gram44_run0 : Option (Grid 12) := box27686_12_gram44_run0Rows.map Grid.ofRows
private theorem box27686_12_gram44_run0_eq : (box27686_12_gram42_right.bind (run row27686Orientation.signs 4 0x41734371437575a1)) = box27686_12_gram44_run0 := by decide +kernel

private theorem box27686_12_gram44_run : box27686_12_gram42_right.bind (run row27686Orientation.signs 4 0x41734371437575a1) = box27686_12_gram44_run0 :=
  box27686_12_gram44_run0_eq

def box27686_12_gram44 : Tree 12 := .close 4 0x41734371437575a1
private theorem box27686_12_gram44_checked : box27686_12_gram44.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram44_run (by decide +kernel)

def box27686_12_gram42 : Tree 12 := .split 0 0x0 1 7 (-136392300865727) box27686_12_gram43 box27686_12_gram44
private theorem box27686_12_gram42_checked : box27686_12_gram42.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram42_run box27686_12_gram42_left_eq box27686_12_gram42_right_eq box27686_12_gram43_checked box27686_12_gram44_checked

def box27686_12_gram40 : Tree 12 := .split 3 0x75a154a1a471 3 7 (-57675963514456) box27686_12_gram41 box27686_12_gram42
private theorem box27686_12_gram40_checked : box27686_12_gram40.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram40_run box27686_12_gram40_left_eq box27686_12_gram40_right_eq box27686_12_gram41_checked box27686_12_gram42_checked

def box27686_12_gram34 : Tree 12 := .split 2 0x54719741 1 10 (66595385197877) box27686_12_gram35 box27686_12_gram40
private theorem box27686_12_gram34_checked : box27686_12_gram34.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram34_run box27686_12_gram34_left_eq box27686_12_gram34_right_eq box27686_12_gram35_checked box27686_12_gram40_checked

def box27686_12_gram24 : Tree 12 := .split 0 0x0 1 7 (-159657939421677) box27686_12_gram25 box27686_12_gram34
theorem box27686_12_gram24_checked : box27686_12_gram24.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram23_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram24_run box27686_12_gram24_left_eq box27686_12_gram24_right_eq box27686_12_gram25_checked box27686_12_gram34_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
