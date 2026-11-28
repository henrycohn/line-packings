module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_13_gram534_run : box27686_13_gram533_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram533_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram533_left

private def box27686_13_gram534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram533_left 0 0 1 10 (67047317874557) false).map Grid.toRows)
private def box27686_13_gram534_left : Option (Grid 12) := box27686_13_gram534_leftRows.map Grid.ofRows
private theorem box27686_13_gram534_left_eq : splitChild? row27686Orientation.signs box27686_13_gram533_left 0 0 1 10 (67047317874557) false = box27686_13_gram534_left := by decide +kernel

private def box27686_13_gram534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram533_left 0 0 1 10 (67047317874557) true).map Grid.toRows)
private def box27686_13_gram534_right : Option (Grid 12) := box27686_13_gram534_rightRows.map Grid.ofRows
private theorem box27686_13_gram534_right_eq : splitChild? row27686Orientation.signs box27686_13_gram533_left 0 0 1 10 (67047317874557) true = box27686_13_gram534_right := by decide +kernel

private theorem box27686_13_gram535_run : box27686_13_gram534_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram534_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram534_left

private def box27686_13_gram535_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram534_left 0 0 3 7 (38655760805523) false).map Grid.toRows)
private def box27686_13_gram535_left : Option (Grid 12) := box27686_13_gram535_leftRows.map Grid.ofRows
private theorem box27686_13_gram535_left_eq : splitChild? row27686Orientation.signs box27686_13_gram534_left 0 0 3 7 (38655760805523) false = box27686_13_gram535_left := by decide +kernel

private def box27686_13_gram535_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram534_left 0 0 3 7 (38655760805523) true).map Grid.toRows)
private def box27686_13_gram535_right : Option (Grid 12) := box27686_13_gram535_rightRows.map Grid.ofRows
private theorem box27686_13_gram535_right_eq : splitChild? row27686Orientation.signs box27686_13_gram534_left 0 0 3 7 (38655760805523) true = box27686_13_gram535_right := by decide +kernel

private theorem box27686_13_gram536_run : box27686_13_gram535_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram535_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram535_left

private def box27686_13_gram536_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram535_left 0 0 1 7 (-90268420643306) false).map Grid.toRows)
private def box27686_13_gram536_left : Option (Grid 12) := box27686_13_gram536_leftRows.map Grid.ofRows
private theorem box27686_13_gram536_left_eq : splitChild? row27686Orientation.signs box27686_13_gram535_left 0 0 1 7 (-90268420643306) false = box27686_13_gram536_left := by decide +kernel

private def box27686_13_gram536_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram535_left 0 0 1 7 (-90268420643306) true).map Grid.toRows)
private def box27686_13_gram536_right : Option (Grid 12) := box27686_13_gram536_rightRows.map Grid.ofRows
private theorem box27686_13_gram536_right_eq : splitChild? row27686Orientation.signs box27686_13_gram535_left 0 0 1 7 (-90268420643306) true = box27686_13_gram536_right := by decide +kernel

private def box27686_13_gram537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram536_left.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
private def box27686_13_gram537_run0 : Option (Grid 12) := box27686_13_gram537_run0Rows.map Grid.ofRows
private theorem box27686_13_gram537_run0_eq : (box27686_13_gram536_left.bind (run row27686Orientation.signs 1 0x8471)) = box27686_13_gram537_run0 := by decide +kernel

private theorem box27686_13_gram537_run : box27686_13_gram536_left.bind (run row27686Orientation.signs 1 0x8471) = box27686_13_gram537_run0 :=
  box27686_13_gram537_run0_eq

private def box27686_13_gram537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram537_run0 0 0 1 10 (43826215105809) false).map Grid.toRows)
private def box27686_13_gram537_left : Option (Grid 12) := box27686_13_gram537_leftRows.map Grid.ofRows
private theorem box27686_13_gram537_left_eq : splitChild? row27686Orientation.signs box27686_13_gram537_run0 0 0 1 10 (43826215105809) false = box27686_13_gram537_left := by decide +kernel

private def box27686_13_gram537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram537_run0 0 0 1 10 (43826215105809) true).map Grid.toRows)
private def box27686_13_gram537_right : Option (Grid 12) := box27686_13_gram537_rightRows.map Grid.ofRows
private theorem box27686_13_gram537_right_eq : splitChild? row27686Orientation.signs box27686_13_gram537_run0 0 0 1 10 (43826215105809) true = box27686_13_gram537_right := by decide +kernel

private def box27686_13_gram538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram537_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_13_gram538_run0 : Option (Grid 12) := box27686_13_gram538_run0Rows.map Grid.ofRows
private theorem box27686_13_gram538_run0_eq : (box27686_13_gram537_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_13_gram538_run0 := by decide +kernel

private theorem box27686_13_gram538_run : box27686_13_gram537_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_13_gram538_run0 :=
  box27686_13_gram538_run0_eq

private def box27686_13_gram538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram538_run0 0 0 3 7 (26675891256843) false).map Grid.toRows)
private def box27686_13_gram538_left : Option (Grid 12) := box27686_13_gram538_leftRows.map Grid.ofRows
private theorem box27686_13_gram538_left_eq : splitChild? row27686Orientation.signs box27686_13_gram538_run0 0 0 3 7 (26675891256843) false = box27686_13_gram538_left := by decide +kernel

private def box27686_13_gram538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram538_run0 0 0 3 7 (26675891256843) true).map Grid.toRows)
private def box27686_13_gram538_right : Option (Grid 12) := box27686_13_gram538_rightRows.map Grid.ofRows
private theorem box27686_13_gram538_right_eq : splitChild? row27686Orientation.signs box27686_13_gram538_run0 0 0 3 7 (26675891256843) true = box27686_13_gram538_right := by decide +kernel

private def box27686_13_gram539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram538_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_13_gram539_run0 : Option (Grid 12) := box27686_13_gram539_run0Rows.map Grid.ofRows
private theorem box27686_13_gram539_run0_eq : (box27686_13_gram538_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031)) = box27686_13_gram539_run0 := by decide +kernel

private theorem box27686_13_gram539_run : box27686_13_gram538_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031) = box27686_13_gram539_run0 :=
  box27686_13_gram539_run0_eq

def box27686_13_gram539 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a3717031
private theorem box27686_13_gram539_checked : box27686_13_gram539.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram538_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram539_run (by decide +kernel)

private def box27686_13_gram540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram538_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_13_gram540_run0 : Option (Grid 12) := box27686_13_gram540_run0Rows.map Grid.ofRows
private theorem box27686_13_gram540_run0_eq : (box27686_13_gram538_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_13_gram540_run0 := by decide +kernel

private theorem box27686_13_gram540_run : box27686_13_gram538_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_13_gram540_run0 :=
  box27686_13_gram540_run0_eq

def box27686_13_gram540 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_13_gram540_checked : box27686_13_gram540.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram538_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram540_run (by decide +kernel)

def box27686_13_gram538 : Tree 12 := .split 1 0xa471 3 7 (26675891256843) box27686_13_gram539 box27686_13_gram540
private theorem box27686_13_gram538_checked : box27686_13_gram538.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram537_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram538_run box27686_13_gram538_left_eq box27686_13_gram538_right_eq box27686_13_gram539_checked box27686_13_gram540_checked

private def box27686_13_gram541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram537_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_13_gram541_run0 : Option (Grid 12) := box27686_13_gram541_run0Rows.map Grid.ofRows
private theorem box27686_13_gram541_run0_eq : (box27686_13_gram537_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_13_gram541_run0 := by decide +kernel

private theorem box27686_13_gram541_run : box27686_13_gram537_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_13_gram541_run0 :=
  box27686_13_gram541_run0_eq

private def box27686_13_gram541_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram541_run0 0 0 3 7 (26675891256843) false).map Grid.toRows)
private def box27686_13_gram541_left : Option (Grid 12) := box27686_13_gram541_leftRows.map Grid.ofRows
private theorem box27686_13_gram541_left_eq : splitChild? row27686Orientation.signs box27686_13_gram541_run0 0 0 3 7 (26675891256843) false = box27686_13_gram541_left := by decide +kernel

private def box27686_13_gram541_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram541_run0 0 0 3 7 (26675891256843) true).map Grid.toRows)
private def box27686_13_gram541_right : Option (Grid 12) := box27686_13_gram541_rightRows.map Grid.ofRows
private theorem box27686_13_gram541_right_eq : splitChild? row27686Orientation.signs box27686_13_gram541_run0 0 0 3 7 (26675891256843) true = box27686_13_gram541_right := by decide +kernel

private def box27686_13_gram542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram541_left.bind (run row27686Orientation.signs 11 0x87418490984084a7807387a187a38493a37143717031))).map Grid.toRows)
private def box27686_13_gram542_run0 : Option (Grid 12) := box27686_13_gram542_run0Rows.map Grid.ofRows
private theorem box27686_13_gram542_run0_eq : (box27686_13_gram541_left.bind (run row27686Orientation.signs 11 0x87418490984084a7807387a187a38493a37143717031)) = box27686_13_gram542_run0 := by decide +kernel

private theorem box27686_13_gram542_run : box27686_13_gram541_left.bind (run row27686Orientation.signs 11 0x87418490984084a7807387a187a38493a37143717031) = box27686_13_gram542_run0 :=
  box27686_13_gram542_run0_eq

def box27686_13_gram542 : Tree 12 := .close 11 0x87418490984084a7807387a187a38493a37143717031
private theorem box27686_13_gram542_checked : box27686_13_gram542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram541_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram542_run (by decide +kernel)

private def box27686_13_gram543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram541_right.bind (run row27686Orientation.signs 11 0x87418490984084a7807387a187a38493a37143717031))).map Grid.toRows)
private def box27686_13_gram543_run0 : Option (Grid 12) := box27686_13_gram543_run0Rows.map Grid.ofRows
private theorem box27686_13_gram543_run0_eq : (box27686_13_gram541_right.bind (run row27686Orientation.signs 11 0x87418490984084a7807387a187a38493a37143717031)) = box27686_13_gram543_run0 := by decide +kernel

private theorem box27686_13_gram543_run : box27686_13_gram541_right.bind (run row27686Orientation.signs 11 0x87418490984084a7807387a187a38493a37143717031) = box27686_13_gram543_run0 :=
  box27686_13_gram543_run0_eq

def box27686_13_gram543 : Tree 12 := .close 11 0x87418490984084a7807387a187a38493a37143717031
private theorem box27686_13_gram543_checked : box27686_13_gram543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram541_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram543_run (by decide +kernel)

def box27686_13_gram541 : Tree 12 := .split 4 0x437575a154a1a471 3 7 (26675891256843) box27686_13_gram542 box27686_13_gram543
private theorem box27686_13_gram541_checked : box27686_13_gram541.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram537_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram541_run box27686_13_gram541_left_eq box27686_13_gram541_right_eq box27686_13_gram542_checked box27686_13_gram543_checked

def box27686_13_gram537 : Tree 12 := .split 1 0x8471 1 10 (43826215105809) box27686_13_gram538 box27686_13_gram541
private theorem box27686_13_gram537_checked : box27686_13_gram537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram536_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram537_run box27686_13_gram537_left_eq box27686_13_gram537_right_eq box27686_13_gram538_checked box27686_13_gram541_checked

private def box27686_13_gram544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram536_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_13_gram544_run0 : Option (Grid 12) := box27686_13_gram544_run0Rows.map Grid.ofRows
private theorem box27686_13_gram544_run0_eq : (box27686_13_gram536_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_13_gram544_run0 := by decide +kernel

private theorem box27686_13_gram544_run : box27686_13_gram536_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_13_gram544_run0 :=
  box27686_13_gram544_run0_eq

private def box27686_13_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram544_run0 0 0 1 10 (43826215105809) false).map Grid.toRows)
private def box27686_13_gram544_left : Option (Grid 12) := box27686_13_gram544_leftRows.map Grid.ofRows
private theorem box27686_13_gram544_left_eq : splitChild? row27686Orientation.signs box27686_13_gram544_run0 0 0 1 10 (43826215105809) false = box27686_13_gram544_left := by decide +kernel

private def box27686_13_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram544_run0 0 0 1 10 (43826215105809) true).map Grid.toRows)
private def box27686_13_gram544_right : Option (Grid 12) := box27686_13_gram544_rightRows.map Grid.ofRows
private theorem box27686_13_gram544_right_eq : splitChild? row27686Orientation.signs box27686_13_gram544_run0 0 0 1 10 (43826215105809) true = box27686_13_gram544_right := by decide +kernel

private def box27686_13_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram544_left.bind (run row27686Orientation.signs 8 0x87418490984084a78173807387a1a471))).map Grid.toRows)
private def box27686_13_gram545_run0 : Option (Grid 12) := box27686_13_gram545_run0Rows.map Grid.ofRows
private theorem box27686_13_gram545_run0_eq : (box27686_13_gram544_left.bind (run row27686Orientation.signs 8 0x87418490984084a78173807387a1a471)) = box27686_13_gram545_run0 := by decide +kernel

private theorem box27686_13_gram545_run : box27686_13_gram544_left.bind (run row27686Orientation.signs 8 0x87418490984084a78173807387a1a471) = box27686_13_gram545_run0 :=
  box27686_13_gram545_run0_eq

def box27686_13_gram545 : Tree 12 := .close 8 0x87418490984084a78173807387a1a471
private theorem box27686_13_gram545_checked : box27686_13_gram545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram544_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram545_run (by decide +kernel)

private def box27686_13_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram544_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471))).map Grid.toRows)
private def box27686_13_gram546_run0 : Option (Grid 12) := box27686_13_gram546_run0Rows.map Grid.ofRows
private theorem box27686_13_gram546_run0_eq : (box27686_13_gram544_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471)) = box27686_13_gram546_run0 := by decide +kernel

private theorem box27686_13_gram546_run : box27686_13_gram544_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471) = box27686_13_gram546_run0 :=
  box27686_13_gram546_run0_eq

def box27686_13_gram546 : Tree 12 := .close 7 0x81748490984084a7807387a1a471
private theorem box27686_13_gram546_checked : box27686_13_gram546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram544_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram546_run (by decide +kernel)

def box27686_13_gram544 : Tree 12 := .split 2 0x84717031 1 10 (43826215105809) box27686_13_gram545 box27686_13_gram546
private theorem box27686_13_gram544_checked : box27686_13_gram544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram536_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram544_run box27686_13_gram544_left_eq box27686_13_gram544_right_eq box27686_13_gram545_checked box27686_13_gram546_checked

def box27686_13_gram536 : Tree 12 := .split 0 0x0 1 7 (-90268420643306) box27686_13_gram537 box27686_13_gram544
private theorem box27686_13_gram536_checked : box27686_13_gram536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram535_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram536_run box27686_13_gram536_left_eq box27686_13_gram536_right_eq box27686_13_gram537_checked box27686_13_gram544_checked

private theorem box27686_13_gram547_run : box27686_13_gram535_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram535_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram535_right

private def box27686_13_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram535_right 0 0 1 7 (-90268420643306) false).map Grid.toRows)
private def box27686_13_gram547_left : Option (Grid 12) := box27686_13_gram547_leftRows.map Grid.ofRows
private theorem box27686_13_gram547_left_eq : splitChild? row27686Orientation.signs box27686_13_gram535_right 0 0 1 7 (-90268420643306) false = box27686_13_gram547_left := by decide +kernel

private def box27686_13_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram535_right 0 0 1 7 (-90268420643306) true).map Grid.toRows)
private def box27686_13_gram547_right : Option (Grid 12) := box27686_13_gram547_rightRows.map Grid.ofRows
private theorem box27686_13_gram547_right_eq : splitChild? row27686Orientation.signs box27686_13_gram535_right 0 0 1 7 (-90268420643306) true = box27686_13_gram547_right := by decide +kernel

private def box27686_13_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram547_left.bind (run row27686Orientation.signs 3 0xa47184714371))).map Grid.toRows)
private def box27686_13_gram548_run0 : Option (Grid 12) := box27686_13_gram548_run0Rows.map Grid.ofRows
private theorem box27686_13_gram548_run0_eq : (box27686_13_gram547_left.bind (run row27686Orientation.signs 3 0xa47184714371)) = box27686_13_gram548_run0 := by decide +kernel

private theorem box27686_13_gram548_run : box27686_13_gram547_left.bind (run row27686Orientation.signs 3 0xa47184714371) = box27686_13_gram548_run0 :=
  box27686_13_gram548_run0_eq

private def box27686_13_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram548_run0 0 0 1 10 (43826215105809) false).map Grid.toRows)
private def box27686_13_gram548_left : Option (Grid 12) := box27686_13_gram548_leftRows.map Grid.ofRows
private theorem box27686_13_gram548_left_eq : splitChild? row27686Orientation.signs box27686_13_gram548_run0 0 0 1 10 (43826215105809) false = box27686_13_gram548_left := by decide +kernel

private def box27686_13_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram548_run0 0 0 1 10 (43826215105809) true).map Grid.toRows)
private def box27686_13_gram548_right : Option (Grid 12) := box27686_13_gram548_rightRows.map Grid.ofRows
private theorem box27686_13_gram548_right_eq : splitChild? row27686Orientation.signs box27686_13_gram548_run0 0 0 1 10 (43826215105809) true = box27686_13_gram548_right := by decide +kernel

private def box27686_13_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram548_left.bind (run row27686Orientation.signs 2 0xa471a341))).map Grid.toRows)
private def box27686_13_gram549_run0 : Option (Grid 12) := box27686_13_gram549_run0Rows.map Grid.ofRows
private theorem box27686_13_gram549_run0_eq : (box27686_13_gram548_left.bind (run row27686Orientation.signs 2 0xa471a341)) = box27686_13_gram549_run0 := by decide +kernel

private theorem box27686_13_gram549_run : box27686_13_gram548_left.bind (run row27686Orientation.signs 2 0xa471a341) = box27686_13_gram549_run0 :=
  box27686_13_gram549_run0_eq

private def box27686_13_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram549_run0 0 0 3 7 (50635630354203) false).map Grid.toRows)
private def box27686_13_gram549_left : Option (Grid 12) := box27686_13_gram549_leftRows.map Grid.ofRows
private theorem box27686_13_gram549_left_eq : splitChild? row27686Orientation.signs box27686_13_gram549_run0 0 0 3 7 (50635630354203) false = box27686_13_gram549_left := by decide +kernel

private def box27686_13_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram549_run0 0 0 3 7 (50635630354203) true).map Grid.toRows)
private def box27686_13_gram549_right : Option (Grid 12) := box27686_13_gram549_rightRows.map Grid.ofRows
private theorem box27686_13_gram549_right_eq : splitChild? row27686Orientation.signs box27686_13_gram549_run0 0 0 3 7 (50635630354203) true = box27686_13_gram549_right := by decide +kernel

private def box27686_13_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram549_left.bind (run row27686Orientation.signs 8 0x8490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_13_gram550_run0 : Option (Grid 12) := box27686_13_gram550_run0Rows.map Grid.ofRows
private theorem box27686_13_gram550_run0_eq : (box27686_13_gram549_left.bind (run row27686Orientation.signs 8 0x8490984084a7807387a187a3a3717031)) = box27686_13_gram550_run0 := by decide +kernel

private theorem box27686_13_gram550_run : box27686_13_gram549_left.bind (run row27686Orientation.signs 8 0x8490984084a7807387a187a3a3717031) = box27686_13_gram550_run0 :=
  box27686_13_gram550_run0_eq

def box27686_13_gram550 : Tree 12 := .close 8 0x8490984084a7807387a187a3a3717031
private theorem box27686_13_gram550_checked : box27686_13_gram550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram549_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram550_run (by decide +kernel)

private def box27686_13_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram549_right.bind (run row27686Orientation.signs 8 0x8490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_13_gram551_run0 : Option (Grid 12) := box27686_13_gram551_run0Rows.map Grid.ofRows
private theorem box27686_13_gram551_run0_eq : (box27686_13_gram549_right.bind (run row27686Orientation.signs 8 0x8490984084a7807387a187a3a3717031)) = box27686_13_gram551_run0 := by decide +kernel

private theorem box27686_13_gram551_run : box27686_13_gram549_right.bind (run row27686Orientation.signs 8 0x8490984084a7807387a187a3a3717031) = box27686_13_gram551_run0 :=
  box27686_13_gram551_run0_eq

def box27686_13_gram551 : Tree 12 := .close 8 0x8490984084a7807387a187a3a3717031
private theorem box27686_13_gram551_checked : box27686_13_gram551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram549_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram551_run (by decide +kernel)

def box27686_13_gram549 : Tree 12 := .split 2 0xa471a341 3 7 (50635630354203) box27686_13_gram550 box27686_13_gram551
private theorem box27686_13_gram549_checked : box27686_13_gram549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram548_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram549_run box27686_13_gram549_left_eq box27686_13_gram549_right_eq box27686_13_gram550_checked box27686_13_gram551_checked

private def box27686_13_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram548_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_13_gram552_run0 : Option (Grid 12) := box27686_13_gram552_run0Rows.map Grid.ofRows
private theorem box27686_13_gram552_run0_eq : (box27686_13_gram548_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_13_gram552_run0 := by decide +kernel

private theorem box27686_13_gram552_run : box27686_13_gram548_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_13_gram552_run0 :=
  box27686_13_gram552_run0_eq

private def box27686_13_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram552_run0 0 0 3 7 (50635630354203) false).map Grid.toRows)
private def box27686_13_gram552_left : Option (Grid 12) := box27686_13_gram552_leftRows.map Grid.ofRows
private theorem box27686_13_gram552_left_eq : splitChild? row27686Orientation.signs box27686_13_gram552_run0 0 0 3 7 (50635630354203) false = box27686_13_gram552_left := by decide +kernel

private def box27686_13_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram552_run0 0 0 3 7 (50635630354203) true).map Grid.toRows)
private def box27686_13_gram552_right : Option (Grid 12) := box27686_13_gram552_rightRows.map Grid.ofRows
private theorem box27686_13_gram552_right_eq : splitChild? row27686Orientation.signs box27686_13_gram552_run0 0 0 3 7 (50635630354203) true = box27686_13_gram552_right := by decide +kernel

private def box27686_13_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram552_left.bind (run row27686Orientation.signs 12 0x84a084909830a073807387a1a341403187a3a37143717031))).map Grid.toRows)
private def box27686_13_gram553_run0 : Option (Grid 12) := box27686_13_gram553_run0Rows.map Grid.ofRows
private theorem box27686_13_gram553_run0_eq : (box27686_13_gram552_left.bind (run row27686Orientation.signs 12 0x84a084909830a073807387a1a341403187a3a37143717031)) = box27686_13_gram553_run0 := by decide +kernel

private theorem box27686_13_gram553_run : box27686_13_gram552_left.bind (run row27686Orientation.signs 12 0x84a084909830a073807387a1a341403187a3a37143717031) = box27686_13_gram553_run0 :=
  box27686_13_gram553_run0_eq

def box27686_13_gram553 : Tree 12 := .close 12 0x84a084909830a073807387a1a341403187a3a37143717031
private theorem box27686_13_gram553_checked : box27686_13_gram553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram552_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram553_run (by decide +kernel)

private def box27686_13_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram552_right.bind (run row27686Orientation.signs 11 0x84908470984084a7807387a1403187a3a37143717031))).map Grid.toRows)
private def box27686_13_gram554_run0 : Option (Grid 12) := box27686_13_gram554_run0Rows.map Grid.ofRows
private theorem box27686_13_gram554_run0_eq : (box27686_13_gram552_right.bind (run row27686Orientation.signs 11 0x84908470984084a7807387a1403187a3a37143717031)) = box27686_13_gram554_run0 := by decide +kernel

private theorem box27686_13_gram554_run : box27686_13_gram552_right.bind (run row27686Orientation.signs 11 0x84908470984084a7807387a1403187a3a37143717031) = box27686_13_gram554_run0 :=
  box27686_13_gram554_run0_eq

def box27686_13_gram554 : Tree 12 := .close 11 0x84908470984084a7807387a1403187a3a37143717031
private theorem box27686_13_gram554_checked : box27686_13_gram554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram552_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram554_run (by decide +kernel)

def box27686_13_gram552 : Tree 12 := .split 3 0x435154a1a471 3 7 (50635630354203) box27686_13_gram553 box27686_13_gram554
private theorem box27686_13_gram552_checked : box27686_13_gram552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram548_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram552_run box27686_13_gram552_left_eq box27686_13_gram552_right_eq box27686_13_gram553_checked box27686_13_gram554_checked

def box27686_13_gram548 : Tree 12 := .split 3 0xa47184714371 1 10 (43826215105809) box27686_13_gram549 box27686_13_gram552
private theorem box27686_13_gram548_checked : box27686_13_gram548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram547_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram548_run box27686_13_gram548_left_eq box27686_13_gram548_right_eq box27686_13_gram549_checked box27686_13_gram552_checked

private def box27686_13_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram547_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_13_gram555_run0 : Option (Grid 12) := box27686_13_gram555_run0Rows.map Grid.ofRows
private theorem box27686_13_gram555_run0_eq : (box27686_13_gram547_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_13_gram555_run0 := by decide +kernel

private theorem box27686_13_gram555_run : box27686_13_gram547_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_13_gram555_run0 :=
  box27686_13_gram555_run0_eq

private def box27686_13_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram555_run0 0 0 1 10 (43826215105809) false).map Grid.toRows)
private def box27686_13_gram555_left : Option (Grid 12) := box27686_13_gram555_leftRows.map Grid.ofRows
private theorem box27686_13_gram555_left_eq : splitChild? row27686Orientation.signs box27686_13_gram555_run0 0 0 1 10 (43826215105809) false = box27686_13_gram555_left := by decide +kernel

private def box27686_13_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram555_run0 0 0 1 10 (43826215105809) true).map Grid.toRows)
private def box27686_13_gram555_right : Option (Grid 12) := box27686_13_gram555_rightRows.map Grid.ofRows
private theorem box27686_13_gram555_right_eq : splitChild? row27686Orientation.signs box27686_13_gram555_run0 0 0 1 10 (43826215105809) true = box27686_13_gram555_right := by decide +kernel

private def box27686_13_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram555_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_13_gram556_run0 : Option (Grid 12) := box27686_13_gram556_run0Rows.map Grid.ofRows
private theorem box27686_13_gram556_run0_eq : (box27686_13_gram555_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_13_gram556_run0 := by decide +kernel

private theorem box27686_13_gram556_run : box27686_13_gram555_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_13_gram556_run0 :=
  box27686_13_gram556_run0_eq

def box27686_13_gram556 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_13_gram556_checked : box27686_13_gram556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram555_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram556_run (by decide +kernel)

private def box27686_13_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram555_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471))).map Grid.toRows)
private def box27686_13_gram557_run0 : Option (Grid 12) := box27686_13_gram557_run0Rows.map Grid.ofRows
private theorem box27686_13_gram557_run0_eq : (box27686_13_gram555_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471)) = box27686_13_gram557_run0 := by decide +kernel

private theorem box27686_13_gram557_run : box27686_13_gram555_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471) = box27686_13_gram557_run0 :=
  box27686_13_gram557_run0_eq

def box27686_13_gram557 : Tree 12 := .close 7 0x81748490984084a7807387a1a471
private theorem box27686_13_gram557_checked : box27686_13_gram557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram555_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram557_run (by decide +kernel)

def box27686_13_gram555 : Tree 12 := .split 2 0x84717031 1 10 (43826215105809) box27686_13_gram556 box27686_13_gram557
private theorem box27686_13_gram555_checked : box27686_13_gram555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram547_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram555_run box27686_13_gram555_left_eq box27686_13_gram555_right_eq box27686_13_gram556_checked box27686_13_gram557_checked

def box27686_13_gram547 : Tree 12 := .split 0 0x0 1 7 (-90268420643306) box27686_13_gram548 box27686_13_gram555
private theorem box27686_13_gram547_checked : box27686_13_gram547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram535_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram547_run box27686_13_gram547_left_eq box27686_13_gram547_right_eq box27686_13_gram548_checked box27686_13_gram555_checked

def box27686_13_gram535 : Tree 12 := .split 0 0x0 3 7 (38655760805523) box27686_13_gram536 box27686_13_gram547
private theorem box27686_13_gram535_checked : box27686_13_gram535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram534_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram535_run box27686_13_gram535_left_eq box27686_13_gram535_right_eq box27686_13_gram536_checked box27686_13_gram547_checked

private theorem box27686_13_gram558_run : box27686_13_gram534_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram534_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram534_right

private def box27686_13_gram558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram534_right 0 0 3 7 (38655760805523) false).map Grid.toRows)
private def box27686_13_gram558_left : Option (Grid 12) := box27686_13_gram558_leftRows.map Grid.ofRows
private theorem box27686_13_gram558_left_eq : splitChild? row27686Orientation.signs box27686_13_gram534_right 0 0 3 7 (38655760805523) false = box27686_13_gram558_left := by decide +kernel

private def box27686_13_gram558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram534_right 0 0 3 7 (38655760805523) true).map Grid.toRows)
private def box27686_13_gram558_right : Option (Grid 12) := box27686_13_gram558_rightRows.map Grid.ofRows
private theorem box27686_13_gram558_right_eq : splitChild? row27686Orientation.signs box27686_13_gram534_right 0 0 3 7 (38655760805523) true = box27686_13_gram558_right := by decide +kernel

private theorem box27686_13_gram559_run : box27686_13_gram558_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram558_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram558_left

private def box27686_13_gram559_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram558_left 0 0 1 7 (-90268420643306) false).map Grid.toRows)
private def box27686_13_gram559_left : Option (Grid 12) := box27686_13_gram559_leftRows.map Grid.ofRows
private theorem box27686_13_gram559_left_eq : splitChild? row27686Orientation.signs box27686_13_gram558_left 0 0 1 7 (-90268420643306) false = box27686_13_gram559_left := by decide +kernel

private def box27686_13_gram559_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram558_left 0 0 1 7 (-90268420643306) true).map Grid.toRows)
private def box27686_13_gram559_right : Option (Grid 12) := box27686_13_gram559_rightRows.map Grid.ofRows
private theorem box27686_13_gram559_right_eq : splitChild? row27686Orientation.signs box27686_13_gram558_left 0 0 1 7 (-90268420643306) true = box27686_13_gram559_right := by decide +kernel

private def box27686_13_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram559_left.bind (run row27686Orientation.signs 7 0x4031849343714351547175a17031))).map Grid.toRows)
private def box27686_13_gram560_run0 : Option (Grid 12) := box27686_13_gram560_run0Rows.map Grid.ofRows
private theorem box27686_13_gram560_run0_eq : (box27686_13_gram559_left.bind (run row27686Orientation.signs 7 0x4031849343714351547175a17031)) = box27686_13_gram560_run0 := by decide +kernel

private theorem box27686_13_gram560_run : box27686_13_gram559_left.bind (run row27686Orientation.signs 7 0x4031849343714351547175a17031) = box27686_13_gram560_run0 :=
  box27686_13_gram560_run0_eq

private def box27686_13_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram560_run0 0 0 1 10 (90268420643304) false).map Grid.toRows)
private def box27686_13_gram560_left : Option (Grid 12) := box27686_13_gram560_leftRows.map Grid.ofRows
private theorem box27686_13_gram560_left_eq : splitChild? row27686Orientation.signs box27686_13_gram560_run0 0 0 1 10 (90268420643304) false = box27686_13_gram560_left := by decide +kernel

private def box27686_13_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram560_run0 0 0 1 10 (90268420643304) true).map Grid.toRows)
private def box27686_13_gram560_right : Option (Grid 12) := box27686_13_gram560_rightRows.map Grid.ofRows
private theorem box27686_13_gram560_right_eq : splitChild? row27686Orientation.signs box27686_13_gram560_run0 0 0 1 10 (90268420643304) true = box27686_13_gram560_right := by decide +kernel

private def box27686_13_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram560_left.bind (run row27686Orientation.signs 10 0x81748490984084a7807387a187a3a471a371a341))).map Grid.toRows)
private def box27686_13_gram561_run0 : Option (Grid 12) := box27686_13_gram561_run0Rows.map Grid.ofRows
private theorem box27686_13_gram561_run0_eq : (box27686_13_gram560_left.bind (run row27686Orientation.signs 10 0x81748490984084a7807387a187a3a471a371a341)) = box27686_13_gram561_run0 := by decide +kernel

private theorem box27686_13_gram561_run : box27686_13_gram560_left.bind (run row27686Orientation.signs 10 0x81748490984084a7807387a187a3a471a371a341) = box27686_13_gram561_run0 :=
  box27686_13_gram561_run0_eq

def box27686_13_gram561 : Tree 12 := .close 10 0x81748490984084a7807387a187a3a471a371a341
private theorem box27686_13_gram561_checked : box27686_13_gram561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram560_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram561_run (by decide +kernel)

private def box27686_13_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram560_right.bind (run row27686Orientation.signs 14 0x7193978387a18190981091749783984084a7807387a187a3a341a471))).map Grid.toRows)
private def box27686_13_gram562_run0 : Option (Grid 12) := box27686_13_gram562_run0Rows.map Grid.ofRows
private theorem box27686_13_gram562_run0_eq : (box27686_13_gram560_right.bind (run row27686Orientation.signs 14 0x7193978387a18190981091749783984084a7807387a187a3a341a471)) = box27686_13_gram562_run0 := by decide +kernel

private theorem box27686_13_gram562_run : box27686_13_gram560_right.bind (run row27686Orientation.signs 14 0x7193978387a18190981091749783984084a7807387a187a3a341a471) = box27686_13_gram562_run0 :=
  box27686_13_gram562_run0_eq

def box27686_13_gram562 : Tree 12 := .close 14 0x7193978387a18190981091749783984084a7807387a187a3a341a471
private theorem box27686_13_gram562_checked : box27686_13_gram562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram560_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram562_run (by decide +kernel)

def box27686_13_gram560 : Tree 12 := .split 7 0x4031849343714351547175a17031 1 10 (90268420643304) box27686_13_gram561 box27686_13_gram562
private theorem box27686_13_gram560_checked : box27686_13_gram560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram559_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram560_run box27686_13_gram560_left_eq box27686_13_gram560_right_eq box27686_13_gram561_checked box27686_13_gram562_checked

private def box27686_13_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram559_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_13_gram563_run0 : Option (Grid 12) := box27686_13_gram563_run0Rows.map Grid.ofRows
private theorem box27686_13_gram563_run0_eq : (box27686_13_gram559_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_13_gram563_run0 := by decide +kernel

private theorem box27686_13_gram563_run : box27686_13_gram559_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_13_gram563_run0 :=
  box27686_13_gram563_run0_eq

private def box27686_13_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram563_run0 0 0 1 10 (90268420643304) false).map Grid.toRows)
private def box27686_13_gram563_left : Option (Grid 12) := box27686_13_gram563_leftRows.map Grid.ofRows
private theorem box27686_13_gram563_left_eq : splitChild? row27686Orientation.signs box27686_13_gram563_run0 0 0 1 10 (90268420643304) false = box27686_13_gram563_left := by decide +kernel

private def box27686_13_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram563_run0 0 0 1 10 (90268420643304) true).map Grid.toRows)
private def box27686_13_gram563_right : Option (Grid 12) := box27686_13_gram563_rightRows.map Grid.ofRows
private theorem box27686_13_gram563_right_eq : splitChild? row27686Orientation.signs box27686_13_gram563_run0 0 0 1 10 (90268420643304) true = box27686_13_gram563_right := by decide +kernel

private def box27686_13_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram563_left.bind (run row27686Orientation.signs 28 0xa981a9719731819091809810809491749783807387a18471974140319180984084a784938173807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_13_gram564_run0 : Option (Grid 12) := box27686_13_gram564_run0Rows.map Grid.ofRows
private theorem box27686_13_gram564_run0_eq : (box27686_13_gram563_left.bind (run row27686Orientation.signs 28 0xa981a9719731819091809810809491749783807387a18471974140319180984084a784938173807387a14371437587a375a154a1a471a371)) = box27686_13_gram564_run0 := by decide +kernel

private theorem box27686_13_gram564_run : box27686_13_gram563_left.bind (run row27686Orientation.signs 28 0xa981a9719731819091809810809491749783807387a18471974140319180984084a784938173807387a14371437587a375a154a1a471a371) = box27686_13_gram564_run0 :=
  box27686_13_gram564_run0_eq

def box27686_13_gram564 : Tree 12 := .close 28 0xa981a9719731819091809810809491749783807387a18471974140319180984084a784938173807387a14371437587a375a154a1a471a371
private theorem box27686_13_gram564_checked : box27686_13_gram564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram563_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram564_run (by decide +kernel)

private def box27686_13_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram563_right.bind (run row27686Orientation.signs 25 0x91749783981091749783981091749783984084939840849398308473807387a187a3a34140314371437575a154a1a471a371))).map Grid.toRows)
private def box27686_13_gram565_run0 : Option (Grid 12) := box27686_13_gram565_run0Rows.map Grid.ofRows
private theorem box27686_13_gram565_run0_eq : (box27686_13_gram563_right.bind (run row27686Orientation.signs 25 0x91749783981091749783981091749783984084939840849398308473807387a187a3a34140314371437575a154a1a471a371)) = box27686_13_gram565_run0 := by decide +kernel

private theorem box27686_13_gram565_run : box27686_13_gram563_right.bind (run row27686Orientation.signs 25 0x91749783981091749783981091749783984084939840849398308473807387a187a3a34140314371437575a154a1a471a371) = box27686_13_gram565_run0 :=
  box27686_13_gram565_run0_eq

private def box27686_13_gram565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram565_run0 0 0 3 7 (26675891256843) false).map Grid.toRows)
private def box27686_13_gram565_left : Option (Grid 12) := box27686_13_gram565_leftRows.map Grid.ofRows
private theorem box27686_13_gram565_left_eq : splitChild? row27686Orientation.signs box27686_13_gram565_run0 0 0 3 7 (26675891256843) false = box27686_13_gram565_left := by decide +kernel

private def box27686_13_gram565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram565_run0 0 0 3 7 (26675891256843) true).map Grid.toRows)
private def box27686_13_gram565_right : Option (Grid 12) := box27686_13_gram565_rightRows.map Grid.ofRows
private theorem box27686_13_gram565_right_eq : splitChild? row27686Orientation.signs box27686_13_gram565_run0 0 0 3 7 (26675891256843) true = box27686_13_gram565_right := by decide +kernel

private def box27686_13_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram565_left.bind (run row27686Orientation.signs 23 0x91749783917387a181909810917497839083807387a180919174819397839873917387a197319174978381737031))).map Grid.toRows)
private def box27686_13_gram566_run0 : Option (Grid 12) := box27686_13_gram566_run0Rows.map Grid.ofRows
private theorem box27686_13_gram566_run0_eq : (box27686_13_gram565_left.bind (run row27686Orientation.signs 23 0x91749783917387a181909810917497839083807387a180919174819397839873917387a197319174978381737031)) = box27686_13_gram566_run0 := by decide +kernel

private theorem box27686_13_gram566_run : box27686_13_gram565_left.bind (run row27686Orientation.signs 23 0x91749783917387a181909810917497839083807387a180919174819397839873917387a197319174978381737031) = box27686_13_gram566_run0 :=
  box27686_13_gram566_run0_eq

def box27686_13_gram566 : Tree 12 := .close 23 0x91749783917387a181909810917497839083807387a180919174819397839873917387a197319174978381737031
private theorem box27686_13_gram566_checked : box27686_13_gram566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram565_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram566_run (by decide +kernel)

private def box27686_13_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram565_right.bind (run row27686Orientation.signs 23 0xa8718741849081909810719491749783908398739173807387a18091403191748193978398739173437197317031))).map Grid.toRows)
private def box27686_13_gram567_run0 : Option (Grid 12) := box27686_13_gram567_run0Rows.map Grid.ofRows
private theorem box27686_13_gram567_run0_eq : (box27686_13_gram565_right.bind (run row27686Orientation.signs 23 0xa8718741849081909810719491749783908398739173807387a18091403191748193978398739173437197317031)) = box27686_13_gram567_run0 := by decide +kernel

private theorem box27686_13_gram567_run : box27686_13_gram565_right.bind (run row27686Orientation.signs 23 0xa8718741849081909810719491749783908398739173807387a18091403191748193978398739173437197317031) = box27686_13_gram567_run0 :=
  box27686_13_gram567_run0_eq

def box27686_13_gram567 : Tree 12 := .close 23 0xa8718741849081909810719491749783908398739173807387a18091403191748193978398739173437197317031
private theorem box27686_13_gram567_checked : box27686_13_gram567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram565_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram567_run (by decide +kernel)

def box27686_13_gram565 : Tree 12 := .split 25 0x91749783981091749783981091749783984084939840849398308473807387a187a3a34140314371437575a154a1a471a371 3 7 (26675891256843) box27686_13_gram566 box27686_13_gram567
private theorem box27686_13_gram565_checked : box27686_13_gram565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram563_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram565_run box27686_13_gram565_left_eq box27686_13_gram565_right_eq box27686_13_gram566_checked box27686_13_gram567_checked

def box27686_13_gram563 : Tree 12 := .split 1 0x7031 1 10 (90268420643304) box27686_13_gram564 box27686_13_gram565
private theorem box27686_13_gram563_checked : box27686_13_gram563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram559_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram563_run box27686_13_gram563_left_eq box27686_13_gram563_right_eq box27686_13_gram564_checked box27686_13_gram565_checked

def box27686_13_gram559 : Tree 12 := .split 0 0x0 1 7 (-90268420643306) box27686_13_gram560 box27686_13_gram563
private theorem box27686_13_gram559_checked : box27686_13_gram559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram558_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram559_run box27686_13_gram559_left_eq box27686_13_gram559_right_eq box27686_13_gram560_checked box27686_13_gram563_checked

private theorem box27686_13_gram568_run : box27686_13_gram558_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram558_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram558_right

private def box27686_13_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram558_right 0 0 1 7 (-90268420643306) false).map Grid.toRows)
private def box27686_13_gram568_left : Option (Grid 12) := box27686_13_gram568_leftRows.map Grid.ofRows
private theorem box27686_13_gram568_left_eq : splitChild? row27686Orientation.signs box27686_13_gram558_right 0 0 1 7 (-90268420643306) false = box27686_13_gram568_left := by decide +kernel

private def box27686_13_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram558_right 0 0 1 7 (-90268420643306) true).map Grid.toRows)
private def box27686_13_gram568_right : Option (Grid 12) := box27686_13_gram568_rightRows.map Grid.ofRows
private theorem box27686_13_gram568_right_eq : splitChild? row27686Orientation.signs box27686_13_gram558_right 0 0 1 7 (-90268420643306) true = box27686_13_gram568_right := by decide +kernel

private def box27686_13_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram568_left.bind (run row27686Orientation.signs 8 0x4031849343714351547175a1a4717031))).map Grid.toRows)
private def box27686_13_gram569_run0 : Option (Grid 12) := box27686_13_gram569_run0Rows.map Grid.ofRows
private theorem box27686_13_gram569_run0_eq : (box27686_13_gram568_left.bind (run row27686Orientation.signs 8 0x4031849343714351547175a1a4717031)) = box27686_13_gram569_run0 := by decide +kernel

private theorem box27686_13_gram569_run : box27686_13_gram568_left.bind (run row27686Orientation.signs 8 0x4031849343714351547175a1a4717031) = box27686_13_gram569_run0 :=
  box27686_13_gram569_run0_eq

private def box27686_13_gram569_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram569_run0 0 0 1 10 (90268420643304) false).map Grid.toRows)
private def box27686_13_gram569_left : Option (Grid 12) := box27686_13_gram569_leftRows.map Grid.ofRows
private theorem box27686_13_gram569_left_eq : splitChild? row27686Orientation.signs box27686_13_gram569_run0 0 0 1 10 (90268420643304) false = box27686_13_gram569_left := by decide +kernel

private def box27686_13_gram569_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram569_run0 0 0 1 10 (90268420643304) true).map Grid.toRows)
private def box27686_13_gram569_right : Option (Grid 12) := box27686_13_gram569_rightRows.map Grid.ofRows
private theorem box27686_13_gram569_right_eq : splitChild? row27686Orientation.signs box27686_13_gram569_run0 0 0 1 10 (90268420643304) true = box27686_13_gram569_right := by decide +kernel

private def box27686_13_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram569_left.bind (run row27686Orientation.signs 10 0x874184a0849098408473a073807387a187a3a341))).map Grid.toRows)
private def box27686_13_gram570_run0 : Option (Grid 12) := box27686_13_gram570_run0Rows.map Grid.ofRows
private theorem box27686_13_gram570_run0_eq : (box27686_13_gram569_left.bind (run row27686Orientation.signs 10 0x874184a0849098408473a073807387a187a3a341)) = box27686_13_gram570_run0 := by decide +kernel

private theorem box27686_13_gram570_run : box27686_13_gram569_left.bind (run row27686Orientation.signs 10 0x874184a0849098408473a073807387a187a3a341) = box27686_13_gram570_run0 :=
  box27686_13_gram570_run0_eq

def box27686_13_gram570 : Tree 12 := .close 10 0x874184a0849098408473a073807387a187a3a341
private theorem box27686_13_gram570_checked : box27686_13_gram570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram569_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram570_run (by decide +kernel)

private def box27686_13_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram569_right.bind (run row27686Orientation.signs 10 0x817484718490984084a7807387a187a3a341a471))).map Grid.toRows)
private def box27686_13_gram571_run0 : Option (Grid 12) := box27686_13_gram571_run0Rows.map Grid.ofRows
private theorem box27686_13_gram571_run0_eq : (box27686_13_gram569_right.bind (run row27686Orientation.signs 10 0x817484718490984084a7807387a187a3a341a471)) = box27686_13_gram571_run0 := by decide +kernel

private theorem box27686_13_gram571_run : box27686_13_gram569_right.bind (run row27686Orientation.signs 10 0x817484718490984084a7807387a187a3a341a471) = box27686_13_gram571_run0 :=
  box27686_13_gram571_run0_eq

def box27686_13_gram571 : Tree 12 := .close 10 0x817484718490984084a7807387a187a3a341a471
private theorem box27686_13_gram571_checked : box27686_13_gram571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram569_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram571_run (by decide +kernel)

def box27686_13_gram569 : Tree 12 := .split 8 0x4031849343714351547175a1a4717031 1 10 (90268420643304) box27686_13_gram570 box27686_13_gram571
private theorem box27686_13_gram569_checked : box27686_13_gram569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram568_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram569_run box27686_13_gram569_left_eq box27686_13_gram569_right_eq box27686_13_gram570_checked box27686_13_gram571_checked

private def box27686_13_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram568_right.bind (run row27686Orientation.signs 3 0xa47184717031))).map Grid.toRows)
private def box27686_13_gram572_run0 : Option (Grid 12) := box27686_13_gram572_run0Rows.map Grid.ofRows
private theorem box27686_13_gram572_run0_eq : (box27686_13_gram568_right.bind (run row27686Orientation.signs 3 0xa47184717031)) = box27686_13_gram572_run0 := by decide +kernel

private theorem box27686_13_gram572_run : box27686_13_gram568_right.bind (run row27686Orientation.signs 3 0xa47184717031) = box27686_13_gram572_run0 :=
  box27686_13_gram572_run0_eq

private def box27686_13_gram572_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram572_run0 0 0 1 10 (90268420643304) false).map Grid.toRows)
private def box27686_13_gram572_left : Option (Grid 12) := box27686_13_gram572_leftRows.map Grid.ofRows
private theorem box27686_13_gram572_left_eq : splitChild? row27686Orientation.signs box27686_13_gram572_run0 0 0 1 10 (90268420643304) false = box27686_13_gram572_left := by decide +kernel

private def box27686_13_gram572_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram572_run0 0 0 1 10 (90268420643304) true).map Grid.toRows)
private def box27686_13_gram572_right : Option (Grid 12) := box27686_13_gram572_rightRows.map Grid.ofRows
private theorem box27686_13_gram572_right_eq : splitChild? row27686Orientation.signs box27686_13_gram572_run0 0 0 1 10 (90268420643304) true = box27686_13_gram572_right := by decide +kernel

private def box27686_13_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram572_left.bind (run row27686Orientation.signs 12 0x97317194917497839180984084a7807387a187a3a471a371))).map Grid.toRows)
private def box27686_13_gram573_run0 : Option (Grid 12) := box27686_13_gram573_run0Rows.map Grid.ofRows
private theorem box27686_13_gram573_run0_eq : (box27686_13_gram572_left.bind (run row27686Orientation.signs 12 0x97317194917497839180984084a7807387a187a3a471a371)) = box27686_13_gram573_run0 := by decide +kernel

private theorem box27686_13_gram573_run : box27686_13_gram572_left.bind (run row27686Orientation.signs 12 0x97317194917497839180984084a7807387a187a3a471a371) = box27686_13_gram573_run0 :=
  box27686_13_gram573_run0_eq

def box27686_13_gram573 : Tree 12 := .close 12 0x97317194917497839180984084a7807387a187a3a471a371
private theorem box27686_13_gram573_checked : box27686_13_gram573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram572_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram573_run (by decide +kernel)

private def box27686_13_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram572_right.bind (run row27686Orientation.signs 9 0xa34150414031437143a754a1a471a371a941))).map Grid.toRows)
private def box27686_13_gram574_run0 : Option (Grid 12) := box27686_13_gram574_run0Rows.map Grid.ofRows
private theorem box27686_13_gram574_run0_eq : (box27686_13_gram572_right.bind (run row27686Orientation.signs 9 0xa34150414031437143a754a1a471a371a941)) = box27686_13_gram574_run0 := by decide +kernel

private theorem box27686_13_gram574_run : box27686_13_gram572_right.bind (run row27686Orientation.signs 9 0xa34150414031437143a754a1a471a371a941) = box27686_13_gram574_run0 :=
  box27686_13_gram574_run0_eq

private def box27686_13_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram574_run0 0 0 3 7 (50635630354203) false).map Grid.toRows)
private def box27686_13_gram574_left : Option (Grid 12) := box27686_13_gram574_leftRows.map Grid.ofRows
private theorem box27686_13_gram574_left_eq : splitChild? row27686Orientation.signs box27686_13_gram574_run0 0 0 3 7 (50635630354203) false = box27686_13_gram574_left := by decide +kernel

private def box27686_13_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram574_run0 0 0 3 7 (50635630354203) true).map Grid.toRows)
private def box27686_13_gram574_right : Option (Grid 12) := box27686_13_gram574_rightRows.map Grid.ofRows
private theorem box27686_13_gram574_right_eq : splitChild? row27686Orientation.signs box27686_13_gram574_run0 0 0 3 7 (50635630354203) true = box27686_13_gram574_right := by decide +kernel

private def box27686_13_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram574_left.bind (run row27686Orientation.signs 20 0x7193978387a187419174819397839173981091748493978398408473807387a187a3849343717031))).map Grid.toRows)
private def box27686_13_gram575_run0 : Option (Grid 12) := box27686_13_gram575_run0Rows.map Grid.ofRows
private theorem box27686_13_gram575_run0_eq : (box27686_13_gram574_left.bind (run row27686Orientation.signs 20 0x7193978387a187419174819397839173981091748493978398408473807387a187a3849343717031)) = box27686_13_gram575_run0 := by decide +kernel

private theorem box27686_13_gram575_run : box27686_13_gram574_left.bind (run row27686Orientation.signs 20 0x7193978387a187419174819397839173981091748493978398408473807387a187a3849343717031) = box27686_13_gram575_run0 :=
  box27686_13_gram575_run0_eq

def box27686_13_gram575 : Tree 12 := .close 20 0x7193978387a187419174819397839173981091748493978398408473807387a187a3849343717031
private theorem box27686_13_gram575_checked : box27686_13_gram575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram574_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram575_run (by decide +kernel)

private def box27686_13_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram574_right.bind (run row27686Orientation.signs 24 0x978387a187419731819091749783874198a084a08490a94098408473807387a1a051403187a38493a983a07343717031))).map Grid.toRows)
private def box27686_13_gram576_run0 : Option (Grid 12) := box27686_13_gram576_run0Rows.map Grid.ofRows
private theorem box27686_13_gram576_run0_eq : (box27686_13_gram574_right.bind (run row27686Orientation.signs 24 0x978387a187419731819091749783874198a084a08490a94098408473807387a1a051403187a38493a983a07343717031)) = box27686_13_gram576_run0 := by decide +kernel

private theorem box27686_13_gram576_run : box27686_13_gram574_right.bind (run row27686Orientation.signs 24 0x978387a187419731819091749783874198a084a08490a94098408473807387a1a051403187a38493a983a07343717031) = box27686_13_gram576_run0 :=
  box27686_13_gram576_run0_eq

def box27686_13_gram576 : Tree 12 := .close 24 0x978387a187419731819091749783874198a084a08490a94098408473807387a1a051403187a38493a983a07343717031
private theorem box27686_13_gram576_checked : box27686_13_gram576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram574_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram576_run (by decide +kernel)

def box27686_13_gram574 : Tree 12 := .split 9 0xa34150414031437143a754a1a471a371a941 3 7 (50635630354203) box27686_13_gram575 box27686_13_gram576
private theorem box27686_13_gram574_checked : box27686_13_gram574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram572_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram574_run box27686_13_gram574_left_eq box27686_13_gram574_right_eq box27686_13_gram575_checked box27686_13_gram576_checked

def box27686_13_gram572 : Tree 12 := .split 3 0xa47184717031 1 10 (90268420643304) box27686_13_gram573 box27686_13_gram574
private theorem box27686_13_gram572_checked : box27686_13_gram572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram568_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram572_run box27686_13_gram572_left_eq box27686_13_gram572_right_eq box27686_13_gram573_checked box27686_13_gram574_checked

def box27686_13_gram568 : Tree 12 := .split 0 0x0 1 7 (-90268420643306) box27686_13_gram569 box27686_13_gram572
private theorem box27686_13_gram568_checked : box27686_13_gram568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram558_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram568_run box27686_13_gram568_left_eq box27686_13_gram568_right_eq box27686_13_gram569_checked box27686_13_gram572_checked

def box27686_13_gram558 : Tree 12 := .split 0 0x0 3 7 (38655760805523) box27686_13_gram559 box27686_13_gram568
private theorem box27686_13_gram558_checked : box27686_13_gram558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram534_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram558_run box27686_13_gram558_left_eq box27686_13_gram558_right_eq box27686_13_gram559_checked box27686_13_gram568_checked

def box27686_13_gram534 : Tree 12 := .split 0 0x0 1 10 (67047317874557) box27686_13_gram535 box27686_13_gram558
theorem box27686_13_gram534_checked : box27686_13_gram534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram533_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram534_run box27686_13_gram534_left_eq box27686_13_gram534_right_eq box27686_13_gram535_checked box27686_13_gram558_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
