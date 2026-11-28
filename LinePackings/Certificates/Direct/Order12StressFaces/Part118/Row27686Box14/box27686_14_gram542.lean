module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_14_gram542_run : box27686_14_gram541_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram541_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram541_left

private def box27686_14_gram542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram541_left 0 0 1 10 (67499614214712) false).map Grid.toRows)
private def box27686_14_gram542_left : Option (Grid 12) := box27686_14_gram542_leftRows.map Grid.ofRows
private theorem box27686_14_gram542_left_eq : splitChild? row27686Orientation.signs box27686_14_gram541_left 0 0 1 10 (67499614214712) false = box27686_14_gram542_left := by decide +kernel

private def box27686_14_gram542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram541_left 0 0 1 10 (67499614214712) true).map Grid.toRows)
private def box27686_14_gram542_right : Option (Grid 12) := box27686_14_gram542_rightRows.map Grid.ofRows
private theorem box27686_14_gram542_right_eq : splitChild? row27686Orientation.signs box27686_14_gram541_left 0 0 1 10 (67499614214712) true = box27686_14_gram542_right := by decide +kernel

private theorem box27686_14_gram543_run : box27686_14_gram542_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram542_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram542_left

private def box27686_14_gram543_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram542_left 0 0 3 7 (39037442363796) false).map Grid.toRows)
private def box27686_14_gram543_left : Option (Grid 12) := box27686_14_gram543_leftRows.map Grid.ofRows
private theorem box27686_14_gram543_left_eq : splitChild? row27686Orientation.signs box27686_14_gram542_left 0 0 3 7 (39037442363796) false = box27686_14_gram543_left := by decide +kernel

private def box27686_14_gram543_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram542_left 0 0 3 7 (39037442363796) true).map Grid.toRows)
private def box27686_14_gram543_right : Option (Grid 12) := box27686_14_gram543_rightRows.map Grid.ofRows
private theorem box27686_14_gram543_right_eq : splitChild? row27686Orientation.signs box27686_14_gram542_left 0 0 3 7 (39037442363796) true = box27686_14_gram543_right := by decide +kernel

private theorem box27686_14_gram544_run : box27686_14_gram543_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram543_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram543_left

private def box27686_14_gram544_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram543_left 0 0 1 7 (-90676120585679) false).map Grid.toRows)
private def box27686_14_gram544_left : Option (Grid 12) := box27686_14_gram544_leftRows.map Grid.ofRows
private theorem box27686_14_gram544_left_eq : splitChild? row27686Orientation.signs box27686_14_gram543_left 0 0 1 7 (-90676120585679) false = box27686_14_gram544_left := by decide +kernel

private def box27686_14_gram544_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram543_left 0 0 1 7 (-90676120585679) true).map Grid.toRows)
private def box27686_14_gram544_right : Option (Grid 12) := box27686_14_gram544_rightRows.map Grid.ofRows
private theorem box27686_14_gram544_right_eq : splitChild? row27686Orientation.signs box27686_14_gram543_left 0 0 1 7 (-90676120585679) true = box27686_14_gram544_right := by decide +kernel

private def box27686_14_gram545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram544_left.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
private def box27686_14_gram545_run0 : Option (Grid 12) := box27686_14_gram545_run0Rows.map Grid.ofRows
private theorem box27686_14_gram545_run0_eq : (box27686_14_gram544_left.bind (run row27686Orientation.signs 1 0x8471)) = box27686_14_gram545_run0 := by decide +kernel

private theorem box27686_14_gram545_run : box27686_14_gram544_left.bind (run row27686Orientation.signs 1 0x8471) = box27686_14_gram545_run0 :=
  box27686_14_gram545_run0_eq

private def box27686_14_gram545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram545_run0 0 0 1 10 (44323107843746) false).map Grid.toRows)
private def box27686_14_gram545_left : Option (Grid 12) := box27686_14_gram545_leftRows.map Grid.ofRows
private theorem box27686_14_gram545_left_eq : splitChild? row27686Orientation.signs box27686_14_gram545_run0 0 0 1 10 (44323107843746) false = box27686_14_gram545_left := by decide +kernel

private def box27686_14_gram545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram545_run0 0 0 1 10 (44323107843746) true).map Grid.toRows)
private def box27686_14_gram545_right : Option (Grid 12) := box27686_14_gram545_rightRows.map Grid.ofRows
private theorem box27686_14_gram545_right_eq : splitChild? row27686Orientation.signs box27686_14_gram545_run0 0 0 1 10 (44323107843746) true = box27686_14_gram545_right := by decide +kernel

private def box27686_14_gram546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram545_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_14_gram546_run0 : Option (Grid 12) := box27686_14_gram546_run0Rows.map Grid.ofRows
private theorem box27686_14_gram546_run0_eq : (box27686_14_gram545_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_14_gram546_run0 := by decide +kernel

private theorem box27686_14_gram546_run : box27686_14_gram545_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_14_gram546_run0 :=
  box27686_14_gram546_run0_eq

private def box27686_14_gram546_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram546_run0 0 0 3 7 (27071641644031) false).map Grid.toRows)
private def box27686_14_gram546_left : Option (Grid 12) := box27686_14_gram546_leftRows.map Grid.ofRows
private theorem box27686_14_gram546_left_eq : splitChild? row27686Orientation.signs box27686_14_gram546_run0 0 0 3 7 (27071641644031) false = box27686_14_gram546_left := by decide +kernel

private def box27686_14_gram546_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram546_run0 0 0 3 7 (27071641644031) true).map Grid.toRows)
private def box27686_14_gram546_right : Option (Grid 12) := box27686_14_gram546_rightRows.map Grid.ofRows
private theorem box27686_14_gram546_right_eq : splitChild? row27686Orientation.signs box27686_14_gram546_run0 0 0 3 7 (27071641644031) true = box27686_14_gram546_right := by decide +kernel

private def box27686_14_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram546_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_14_gram547_run0 : Option (Grid 12) := box27686_14_gram547_run0Rows.map Grid.ofRows
private theorem box27686_14_gram547_run0_eq : (box27686_14_gram546_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031)) = box27686_14_gram547_run0 := by decide +kernel

private theorem box27686_14_gram547_run : box27686_14_gram546_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031) = box27686_14_gram547_run0 :=
  box27686_14_gram547_run0_eq

def box27686_14_gram547 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a3717031
private theorem box27686_14_gram547_checked : box27686_14_gram547.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram546_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram547_run (by decide +kernel)

private def box27686_14_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram546_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_14_gram548_run0 : Option (Grid 12) := box27686_14_gram548_run0Rows.map Grid.ofRows
private theorem box27686_14_gram548_run0_eq : (box27686_14_gram546_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_14_gram548_run0 := by decide +kernel

private theorem box27686_14_gram548_run : box27686_14_gram546_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_14_gram548_run0 :=
  box27686_14_gram548_run0_eq

def box27686_14_gram548 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_14_gram548_checked : box27686_14_gram548.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram546_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram548_run (by decide +kernel)

def box27686_14_gram546 : Tree 12 := .split 1 0xa471 3 7 (27071641644031) box27686_14_gram547 box27686_14_gram548
private theorem box27686_14_gram546_checked : box27686_14_gram546.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram545_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram546_run box27686_14_gram546_left_eq box27686_14_gram546_right_eq box27686_14_gram547_checked box27686_14_gram548_checked

private def box27686_14_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram545_right.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_14_gram549_run0 : Option (Grid 12) := box27686_14_gram549_run0Rows.map Grid.ofRows
private theorem box27686_14_gram549_run0_eq : (box27686_14_gram545_right.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_14_gram549_run0 := by decide +kernel

private theorem box27686_14_gram549_run : box27686_14_gram545_right.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_14_gram549_run0 :=
  box27686_14_gram549_run0_eq

private def box27686_14_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram549_run0 0 0 3 7 (27071641644031) false).map Grid.toRows)
private def box27686_14_gram549_left : Option (Grid 12) := box27686_14_gram549_leftRows.map Grid.ofRows
private theorem box27686_14_gram549_left_eq : splitChild? row27686Orientation.signs box27686_14_gram549_run0 0 0 3 7 (27071641644031) false = box27686_14_gram549_left := by decide +kernel

private def box27686_14_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram549_run0 0 0 3 7 (27071641644031) true).map Grid.toRows)
private def box27686_14_gram549_right : Option (Grid 12) := box27686_14_gram549_rightRows.map Grid.ofRows
private theorem box27686_14_gram549_right_eq : splitChild? row27686Orientation.signs box27686_14_gram549_run0 0 0 3 7 (27071641644031) true = box27686_14_gram549_right := by decide +kernel

private def box27686_14_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram549_left.bind (run row27686Orientation.signs 13 0x874184909840981084a78073914387a14371437587a3a3717031))).map Grid.toRows)
private def box27686_14_gram550_run0 : Option (Grid 12) := box27686_14_gram550_run0Rows.map Grid.ofRows
private theorem box27686_14_gram550_run0_eq : (box27686_14_gram549_left.bind (run row27686Orientation.signs 13 0x874184909840981084a78073914387a14371437587a3a3717031)) = box27686_14_gram550_run0 := by decide +kernel

private theorem box27686_14_gram550_run : box27686_14_gram549_left.bind (run row27686Orientation.signs 13 0x874184909840981084a78073914387a14371437587a3a3717031) = box27686_14_gram550_run0 :=
  box27686_14_gram550_run0_eq

def box27686_14_gram550 : Tree 12 := .close 13 0x874184909840981084a78073914387a14371437587a3a3717031
private theorem box27686_14_gram550_checked : box27686_14_gram550.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram549_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram550_run (by decide +kernel)

private def box27686_14_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram549_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_14_gram551_run0 : Option (Grid 12) := box27686_14_gram551_run0Rows.map Grid.ofRows
private theorem box27686_14_gram551_run0_eq : (box27686_14_gram549_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031)) = box27686_14_gram551_run0 := by decide +kernel

private theorem box27686_14_gram551_run : box27686_14_gram549_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031) = box27686_14_gram551_run0 :=
  box27686_14_gram551_run0_eq

def box27686_14_gram551 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a3717031
private theorem box27686_14_gram551_checked : box27686_14_gram551.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram549_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram551_run (by decide +kernel)

def box27686_14_gram549 : Tree 12 := .split 3 0x75a154a1a471 3 7 (27071641644031) box27686_14_gram550 box27686_14_gram551
private theorem box27686_14_gram549_checked : box27686_14_gram549.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram545_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram549_run box27686_14_gram549_left_eq box27686_14_gram549_right_eq box27686_14_gram550_checked box27686_14_gram551_checked

def box27686_14_gram545 : Tree 12 := .split 1 0x8471 1 10 (44323107843746) box27686_14_gram546 box27686_14_gram549
private theorem box27686_14_gram545_checked : box27686_14_gram545.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram544_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram545_run box27686_14_gram545_left_eq box27686_14_gram545_right_eq box27686_14_gram546_checked box27686_14_gram549_checked

private def box27686_14_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram544_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_14_gram552_run0 : Option (Grid 12) := box27686_14_gram552_run0Rows.map Grid.ofRows
private theorem box27686_14_gram552_run0_eq : (box27686_14_gram544_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_14_gram552_run0 := by decide +kernel

private theorem box27686_14_gram552_run : box27686_14_gram544_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_14_gram552_run0 :=
  box27686_14_gram552_run0_eq

private def box27686_14_gram552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram552_run0 0 0 1 10 (44323107843746) false).map Grid.toRows)
private def box27686_14_gram552_left : Option (Grid 12) := box27686_14_gram552_leftRows.map Grid.ofRows
private theorem box27686_14_gram552_left_eq : splitChild? row27686Orientation.signs box27686_14_gram552_run0 0 0 1 10 (44323107843746) false = box27686_14_gram552_left := by decide +kernel

private def box27686_14_gram552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram552_run0 0 0 1 10 (44323107843746) true).map Grid.toRows)
private def box27686_14_gram552_right : Option (Grid 12) := box27686_14_gram552_rightRows.map Grid.ofRows
private theorem box27686_14_gram552_right_eq : splitChild? row27686Orientation.signs box27686_14_gram552_run0 0 0 1 10 (44323107843746) true = box27686_14_gram552_right := by decide +kernel

private def box27686_14_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram552_left.bind (run row27686Orientation.signs 8 0x87418490984084a78173807387a1a471))).map Grid.toRows)
private def box27686_14_gram553_run0 : Option (Grid 12) := box27686_14_gram553_run0Rows.map Grid.ofRows
private theorem box27686_14_gram553_run0_eq : (box27686_14_gram552_left.bind (run row27686Orientation.signs 8 0x87418490984084a78173807387a1a471)) = box27686_14_gram553_run0 := by decide +kernel

private theorem box27686_14_gram553_run : box27686_14_gram552_left.bind (run row27686Orientation.signs 8 0x87418490984084a78173807387a1a471) = box27686_14_gram553_run0 :=
  box27686_14_gram553_run0_eq

def box27686_14_gram553 : Tree 12 := .close 8 0x87418490984084a78173807387a1a471
private theorem box27686_14_gram553_checked : box27686_14_gram553.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram552_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram553_run (by decide +kernel)

private def box27686_14_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram552_right.bind (run row27686Orientation.signs 8 0x917497839180984084a7807387a1a471))).map Grid.toRows)
private def box27686_14_gram554_run0 : Option (Grid 12) := box27686_14_gram554_run0Rows.map Grid.ofRows
private theorem box27686_14_gram554_run0_eq : (box27686_14_gram552_right.bind (run row27686Orientation.signs 8 0x917497839180984084a7807387a1a471)) = box27686_14_gram554_run0 := by decide +kernel

private theorem box27686_14_gram554_run : box27686_14_gram552_right.bind (run row27686Orientation.signs 8 0x917497839180984084a7807387a1a471) = box27686_14_gram554_run0 :=
  box27686_14_gram554_run0_eq

def box27686_14_gram554 : Tree 12 := .close 8 0x917497839180984084a7807387a1a471
private theorem box27686_14_gram554_checked : box27686_14_gram554.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram552_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram554_run (by decide +kernel)

def box27686_14_gram552 : Tree 12 := .split 2 0x84717031 1 10 (44323107843746) box27686_14_gram553 box27686_14_gram554
private theorem box27686_14_gram552_checked : box27686_14_gram552.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram544_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram552_run box27686_14_gram552_left_eq box27686_14_gram552_right_eq box27686_14_gram553_checked box27686_14_gram554_checked

def box27686_14_gram544 : Tree 12 := .split 0 0x0 1 7 (-90676120585679) box27686_14_gram545 box27686_14_gram552
private theorem box27686_14_gram544_checked : box27686_14_gram544.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram543_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram544_run box27686_14_gram544_left_eq box27686_14_gram544_right_eq box27686_14_gram545_checked box27686_14_gram552_checked

private theorem box27686_14_gram555_run : box27686_14_gram543_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram543_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram543_right

private def box27686_14_gram555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram543_right 0 0 1 7 (-90676120585679) false).map Grid.toRows)
private def box27686_14_gram555_left : Option (Grid 12) := box27686_14_gram555_leftRows.map Grid.ofRows
private theorem box27686_14_gram555_left_eq : splitChild? row27686Orientation.signs box27686_14_gram543_right 0 0 1 7 (-90676120585679) false = box27686_14_gram555_left := by decide +kernel

private def box27686_14_gram555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram543_right 0 0 1 7 (-90676120585679) true).map Grid.toRows)
private def box27686_14_gram555_right : Option (Grid 12) := box27686_14_gram555_rightRows.map Grid.ofRows
private theorem box27686_14_gram555_right_eq : splitChild? row27686Orientation.signs box27686_14_gram543_right 0 0 1 7 (-90676120585679) true = box27686_14_gram555_right := by decide +kernel

private def box27686_14_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram555_left.bind (run row27686Orientation.signs 3 0xa47184714371))).map Grid.toRows)
private def box27686_14_gram556_run0 : Option (Grid 12) := box27686_14_gram556_run0Rows.map Grid.ofRows
private theorem box27686_14_gram556_run0_eq : (box27686_14_gram555_left.bind (run row27686Orientation.signs 3 0xa47184714371)) = box27686_14_gram556_run0 := by decide +kernel

private theorem box27686_14_gram556_run : box27686_14_gram555_left.bind (run row27686Orientation.signs 3 0xa47184714371) = box27686_14_gram556_run0 :=
  box27686_14_gram556_run0_eq

private def box27686_14_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram556_run0 0 0 1 10 (44323107843746) false).map Grid.toRows)
private def box27686_14_gram556_left : Option (Grid 12) := box27686_14_gram556_leftRows.map Grid.ofRows
private theorem box27686_14_gram556_left_eq : splitChild? row27686Orientation.signs box27686_14_gram556_run0 0 0 1 10 (44323107843746) false = box27686_14_gram556_left := by decide +kernel

private def box27686_14_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram556_run0 0 0 1 10 (44323107843746) true).map Grid.toRows)
private def box27686_14_gram556_right : Option (Grid 12) := box27686_14_gram556_rightRows.map Grid.ofRows
private theorem box27686_14_gram556_right_eq : splitChild? row27686Orientation.signs box27686_14_gram556_run0 0 0 1 10 (44323107843746) true = box27686_14_gram556_right := by decide +kernel

private def box27686_14_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram556_left.bind (run row27686Orientation.signs 2 0xa471a341))).map Grid.toRows)
private def box27686_14_gram557_run0 : Option (Grid 12) := box27686_14_gram557_run0Rows.map Grid.ofRows
private theorem box27686_14_gram557_run0_eq : (box27686_14_gram556_left.bind (run row27686Orientation.signs 2 0xa471a341)) = box27686_14_gram557_run0 := by decide +kernel

private theorem box27686_14_gram557_run : box27686_14_gram556_left.bind (run row27686Orientation.signs 2 0xa471a341) = box27686_14_gram557_run0 :=
  box27686_14_gram557_run0_eq

private def box27686_14_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram557_run0 0 0 3 7 (51003243083561) false).map Grid.toRows)
private def box27686_14_gram557_left : Option (Grid 12) := box27686_14_gram557_leftRows.map Grid.ofRows
private theorem box27686_14_gram557_left_eq : splitChild? row27686Orientation.signs box27686_14_gram557_run0 0 0 3 7 (51003243083561) false = box27686_14_gram557_left := by decide +kernel

private def box27686_14_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram557_run0 0 0 3 7 (51003243083561) true).map Grid.toRows)
private def box27686_14_gram557_right : Option (Grid 12) := box27686_14_gram557_rightRows.map Grid.ofRows
private theorem box27686_14_gram557_right_eq : splitChild? row27686Orientation.signs box27686_14_gram557_run0 0 0 3 7 (51003243083561) true = box27686_14_gram557_right := by decide +kernel

private def box27686_14_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram557_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_14_gram558_run0 : Option (Grid 12) := box27686_14_gram558_run0Rows.map Grid.ofRows
private theorem box27686_14_gram558_run0_eq : (box27686_14_gram557_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_14_gram558_run0 := by decide +kernel

private theorem box27686_14_gram558_run : box27686_14_gram557_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_14_gram558_run0 :=
  box27686_14_gram558_run0_eq

def box27686_14_gram558 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_14_gram558_checked : box27686_14_gram558.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram557_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram558_run (by decide +kernel)

private def box27686_14_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram557_right.bind (run row27686Orientation.signs 8 0x8490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_14_gram559_run0 : Option (Grid 12) := box27686_14_gram559_run0Rows.map Grid.ofRows
private theorem box27686_14_gram559_run0_eq : (box27686_14_gram557_right.bind (run row27686Orientation.signs 8 0x8490984084a7807387a187a3a3717031)) = box27686_14_gram559_run0 := by decide +kernel

private theorem box27686_14_gram559_run : box27686_14_gram557_right.bind (run row27686Orientation.signs 8 0x8490984084a7807387a187a3a3717031) = box27686_14_gram559_run0 :=
  box27686_14_gram559_run0_eq

def box27686_14_gram559 : Tree 12 := .close 8 0x8490984084a7807387a187a3a3717031
private theorem box27686_14_gram559_checked : box27686_14_gram559.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram557_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram559_run (by decide +kernel)

def box27686_14_gram557 : Tree 12 := .split 2 0xa471a341 3 7 (51003243083561) box27686_14_gram558 box27686_14_gram559
private theorem box27686_14_gram557_checked : box27686_14_gram557.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram556_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram557_run box27686_14_gram557_left_eq box27686_14_gram557_right_eq box27686_14_gram558_checked box27686_14_gram559_checked

private def box27686_14_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram556_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_14_gram560_run0 : Option (Grid 12) := box27686_14_gram560_run0Rows.map Grid.ofRows
private theorem box27686_14_gram560_run0_eq : (box27686_14_gram556_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_14_gram560_run0 := by decide +kernel

private theorem box27686_14_gram560_run : box27686_14_gram556_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_14_gram560_run0 :=
  box27686_14_gram560_run0_eq

private def box27686_14_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram560_run0 0 0 3 7 (51003243083561) false).map Grid.toRows)
private def box27686_14_gram560_left : Option (Grid 12) := box27686_14_gram560_leftRows.map Grid.ofRows
private theorem box27686_14_gram560_left_eq : splitChild? row27686Orientation.signs box27686_14_gram560_run0 0 0 3 7 (51003243083561) false = box27686_14_gram560_left := by decide +kernel

private def box27686_14_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram560_run0 0 0 3 7 (51003243083561) true).map Grid.toRows)
private def box27686_14_gram560_right : Option (Grid 12) := box27686_14_gram560_rightRows.map Grid.ofRows
private theorem box27686_14_gram560_right_eq : splitChild? row27686Orientation.signs box27686_14_gram560_run0 0 0 3 7 (51003243083561) true = box27686_14_gram560_right := by decide +kernel

private def box27686_14_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram560_left.bind (run row27686Orientation.signs 12 0x84a084909830a073807387a1a341403187a3a37143717031))).map Grid.toRows)
private def box27686_14_gram561_run0 : Option (Grid 12) := box27686_14_gram561_run0Rows.map Grid.ofRows
private theorem box27686_14_gram561_run0_eq : (box27686_14_gram560_left.bind (run row27686Orientation.signs 12 0x84a084909830a073807387a1a341403187a3a37143717031)) = box27686_14_gram561_run0 := by decide +kernel

private theorem box27686_14_gram561_run : box27686_14_gram560_left.bind (run row27686Orientation.signs 12 0x84a084909830a073807387a1a341403187a3a37143717031) = box27686_14_gram561_run0 :=
  box27686_14_gram561_run0_eq

def box27686_14_gram561 : Tree 12 := .close 12 0x84a084909830a073807387a1a341403187a3a37143717031
private theorem box27686_14_gram561_checked : box27686_14_gram561.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram560_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram561_run (by decide +kernel)

private def box27686_14_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram560_right.bind (run row27686Orientation.signs 11 0x84908470984084a7807387a1403187a3a37143717031))).map Grid.toRows)
private def box27686_14_gram562_run0 : Option (Grid 12) := box27686_14_gram562_run0Rows.map Grid.ofRows
private theorem box27686_14_gram562_run0_eq : (box27686_14_gram560_right.bind (run row27686Orientation.signs 11 0x84908470984084a7807387a1403187a3a37143717031)) = box27686_14_gram562_run0 := by decide +kernel

private theorem box27686_14_gram562_run : box27686_14_gram560_right.bind (run row27686Orientation.signs 11 0x84908470984084a7807387a1403187a3a37143717031) = box27686_14_gram562_run0 :=
  box27686_14_gram562_run0_eq

def box27686_14_gram562 : Tree 12 := .close 11 0x84908470984084a7807387a1403187a3a37143717031
private theorem box27686_14_gram562_checked : box27686_14_gram562.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram560_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram562_run (by decide +kernel)

def box27686_14_gram560 : Tree 12 := .split 3 0x435154a1a471 3 7 (51003243083561) box27686_14_gram561 box27686_14_gram562
private theorem box27686_14_gram560_checked : box27686_14_gram560.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram556_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram560_run box27686_14_gram560_left_eq box27686_14_gram560_right_eq box27686_14_gram561_checked box27686_14_gram562_checked

def box27686_14_gram556 : Tree 12 := .split 3 0xa47184714371 1 10 (44323107843746) box27686_14_gram557 box27686_14_gram560
private theorem box27686_14_gram556_checked : box27686_14_gram556.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram555_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram556_run box27686_14_gram556_left_eq box27686_14_gram556_right_eq box27686_14_gram557_checked box27686_14_gram560_checked

private def box27686_14_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram555_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_14_gram563_run0 : Option (Grid 12) := box27686_14_gram563_run0Rows.map Grid.ofRows
private theorem box27686_14_gram563_run0_eq : (box27686_14_gram555_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_14_gram563_run0 := by decide +kernel

private theorem box27686_14_gram563_run : box27686_14_gram555_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_14_gram563_run0 :=
  box27686_14_gram563_run0_eq

private def box27686_14_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram563_run0 0 0 1 10 (44323107843746) false).map Grid.toRows)
private def box27686_14_gram563_left : Option (Grid 12) := box27686_14_gram563_leftRows.map Grid.ofRows
private theorem box27686_14_gram563_left_eq : splitChild? row27686Orientation.signs box27686_14_gram563_run0 0 0 1 10 (44323107843746) false = box27686_14_gram563_left := by decide +kernel

private def box27686_14_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram563_run0 0 0 1 10 (44323107843746) true).map Grid.toRows)
private def box27686_14_gram563_right : Option (Grid 12) := box27686_14_gram563_rightRows.map Grid.ofRows
private theorem box27686_14_gram563_right_eq : splitChild? row27686Orientation.signs box27686_14_gram563_run0 0 0 1 10 (44323107843746) true = box27686_14_gram563_right := by decide +kernel

private def box27686_14_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram563_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_14_gram564_run0 : Option (Grid 12) := box27686_14_gram564_run0Rows.map Grid.ofRows
private theorem box27686_14_gram564_run0_eq : (box27686_14_gram563_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_14_gram564_run0 := by decide +kernel

private theorem box27686_14_gram564_run : box27686_14_gram563_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_14_gram564_run0 :=
  box27686_14_gram564_run0_eq

def box27686_14_gram564 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_14_gram564_checked : box27686_14_gram564.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram563_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram564_run (by decide +kernel)

private def box27686_14_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram563_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471))).map Grid.toRows)
private def box27686_14_gram565_run0 : Option (Grid 12) := box27686_14_gram565_run0Rows.map Grid.ofRows
private theorem box27686_14_gram565_run0_eq : (box27686_14_gram563_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471)) = box27686_14_gram565_run0 := by decide +kernel

private theorem box27686_14_gram565_run : box27686_14_gram563_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471) = box27686_14_gram565_run0 :=
  box27686_14_gram565_run0_eq

def box27686_14_gram565 : Tree 12 := .close 7 0x81748490984084a7807387a1a471
private theorem box27686_14_gram565_checked : box27686_14_gram565.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram563_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram565_run (by decide +kernel)

def box27686_14_gram563 : Tree 12 := .split 2 0x84717031 1 10 (44323107843746) box27686_14_gram564 box27686_14_gram565
private theorem box27686_14_gram563_checked : box27686_14_gram563.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram555_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram563_run box27686_14_gram563_left_eq box27686_14_gram563_right_eq box27686_14_gram564_checked box27686_14_gram565_checked

def box27686_14_gram555 : Tree 12 := .split 0 0x0 1 7 (-90676120585679) box27686_14_gram556 box27686_14_gram563
private theorem box27686_14_gram555_checked : box27686_14_gram555.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram543_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram555_run box27686_14_gram555_left_eq box27686_14_gram555_right_eq box27686_14_gram556_checked box27686_14_gram563_checked

def box27686_14_gram543 : Tree 12 := .split 0 0x0 3 7 (39037442363796) box27686_14_gram544 box27686_14_gram555
private theorem box27686_14_gram543_checked : box27686_14_gram543.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram542_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram543_run box27686_14_gram543_left_eq box27686_14_gram543_right_eq box27686_14_gram544_checked box27686_14_gram555_checked

private theorem box27686_14_gram566_run : box27686_14_gram542_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram542_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram542_right

private def box27686_14_gram566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram542_right 0 0 3 7 (39037442363796) false).map Grid.toRows)
private def box27686_14_gram566_left : Option (Grid 12) := box27686_14_gram566_leftRows.map Grid.ofRows
private theorem box27686_14_gram566_left_eq : splitChild? row27686Orientation.signs box27686_14_gram542_right 0 0 3 7 (39037442363796) false = box27686_14_gram566_left := by decide +kernel

private def box27686_14_gram566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram542_right 0 0 3 7 (39037442363796) true).map Grid.toRows)
private def box27686_14_gram566_right : Option (Grid 12) := box27686_14_gram566_rightRows.map Grid.ofRows
private theorem box27686_14_gram566_right_eq : splitChild? row27686Orientation.signs box27686_14_gram542_right 0 0 3 7 (39037442363796) true = box27686_14_gram566_right := by decide +kernel

private theorem box27686_14_gram567_run : box27686_14_gram566_left.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram566_left :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram566_left

private def box27686_14_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram566_left 0 0 1 7 (-90676120585679) false).map Grid.toRows)
private def box27686_14_gram567_left : Option (Grid 12) := box27686_14_gram567_leftRows.map Grid.ofRows
private theorem box27686_14_gram567_left_eq : splitChild? row27686Orientation.signs box27686_14_gram566_left 0 0 1 7 (-90676120585679) false = box27686_14_gram567_left := by decide +kernel

private def box27686_14_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram566_left 0 0 1 7 (-90676120585679) true).map Grid.toRows)
private def box27686_14_gram567_right : Option (Grid 12) := box27686_14_gram567_rightRows.map Grid.ofRows
private theorem box27686_14_gram567_right_eq : splitChild? row27686Orientation.signs box27686_14_gram566_left 0 0 1 7 (-90676120585679) true = box27686_14_gram567_right := by decide +kernel

private def box27686_14_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram567_left.bind (run row27686Orientation.signs 7 0x4031849343714351547175a17031))).map Grid.toRows)
private def box27686_14_gram568_run0 : Option (Grid 12) := box27686_14_gram568_run0Rows.map Grid.ofRows
private theorem box27686_14_gram568_run0_eq : (box27686_14_gram567_left.bind (run row27686Orientation.signs 7 0x4031849343714351547175a17031)) = box27686_14_gram568_run0 := by decide +kernel

private theorem box27686_14_gram568_run : box27686_14_gram567_left.bind (run row27686Orientation.signs 7 0x4031849343714351547175a17031) = box27686_14_gram568_run0 :=
  box27686_14_gram568_run0_eq

private def box27686_14_gram568_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram568_run0 0 0 1 10 (90676120585678) false).map Grid.toRows)
private def box27686_14_gram568_left : Option (Grid 12) := box27686_14_gram568_leftRows.map Grid.ofRows
private theorem box27686_14_gram568_left_eq : splitChild? row27686Orientation.signs box27686_14_gram568_run0 0 0 1 10 (90676120585678) false = box27686_14_gram568_left := by decide +kernel

private def box27686_14_gram568_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram568_run0 0 0 1 10 (90676120585678) true).map Grid.toRows)
private def box27686_14_gram568_right : Option (Grid 12) := box27686_14_gram568_rightRows.map Grid.ofRows
private theorem box27686_14_gram568_right_eq : splitChild? row27686Orientation.signs box27686_14_gram568_run0 0 0 1 10 (90676120585678) true = box27686_14_gram568_right := by decide +kernel

private def box27686_14_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram568_left.bind (run row27686Orientation.signs 10 0x81748490984084a7807387a187a3a471a371a341))).map Grid.toRows)
private def box27686_14_gram569_run0 : Option (Grid 12) := box27686_14_gram569_run0Rows.map Grid.ofRows
private theorem box27686_14_gram569_run0_eq : (box27686_14_gram568_left.bind (run row27686Orientation.signs 10 0x81748490984084a7807387a187a3a471a371a341)) = box27686_14_gram569_run0 := by decide +kernel

private theorem box27686_14_gram569_run : box27686_14_gram568_left.bind (run row27686Orientation.signs 10 0x81748490984084a7807387a187a3a471a371a341) = box27686_14_gram569_run0 :=
  box27686_14_gram569_run0_eq

def box27686_14_gram569 : Tree 12 := .close 10 0x81748490984084a7807387a187a3a471a371a341
private theorem box27686_14_gram569_checked : box27686_14_gram569.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram568_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram569_run (by decide +kernel)

private def box27686_14_gram570_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram568_right.bind (run row27686Orientation.signs 15 0x91749783917387a18190981091749783984084a7807387a187a3a341a471))).map Grid.toRows)
private def box27686_14_gram570_run0 : Option (Grid 12) := box27686_14_gram570_run0Rows.map Grid.ofRows
private theorem box27686_14_gram570_run0_eq : (box27686_14_gram568_right.bind (run row27686Orientation.signs 15 0x91749783917387a18190981091749783984084a7807387a187a3a341a471)) = box27686_14_gram570_run0 := by decide +kernel

private theorem box27686_14_gram570_run : box27686_14_gram568_right.bind (run row27686Orientation.signs 15 0x91749783917387a18190981091749783984084a7807387a187a3a341a471) = box27686_14_gram570_run0 :=
  box27686_14_gram570_run0_eq

def box27686_14_gram570 : Tree 12 := .close 15 0x91749783917387a18190981091749783984084a7807387a187a3a341a471
private theorem box27686_14_gram570_checked : box27686_14_gram570.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram568_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram570_run (by decide +kernel)

def box27686_14_gram568 : Tree 12 := .split 7 0x4031849343714351547175a17031 1 10 (90676120585678) box27686_14_gram569 box27686_14_gram570
private theorem box27686_14_gram568_checked : box27686_14_gram568.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram567_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram568_run box27686_14_gram568_left_eq box27686_14_gram568_right_eq box27686_14_gram569_checked box27686_14_gram570_checked

private def box27686_14_gram571_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram567_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_14_gram571_run0 : Option (Grid 12) := box27686_14_gram571_run0Rows.map Grid.ofRows
private theorem box27686_14_gram571_run0_eq : (box27686_14_gram567_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_14_gram571_run0 := by decide +kernel

private theorem box27686_14_gram571_run : box27686_14_gram567_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_14_gram571_run0 :=
  box27686_14_gram571_run0_eq

private def box27686_14_gram571_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram571_run0 0 0 1 10 (90676120585678) false).map Grid.toRows)
private def box27686_14_gram571_left : Option (Grid 12) := box27686_14_gram571_leftRows.map Grid.ofRows
private theorem box27686_14_gram571_left_eq : splitChild? row27686Orientation.signs box27686_14_gram571_run0 0 0 1 10 (90676120585678) false = box27686_14_gram571_left := by decide +kernel

private def box27686_14_gram571_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram571_run0 0 0 1 10 (90676120585678) true).map Grid.toRows)
private def box27686_14_gram571_right : Option (Grid 12) := box27686_14_gram571_rightRows.map Grid.ofRows
private theorem box27686_14_gram571_right_eq : splitChild? row27686Orientation.signs box27686_14_gram571_run0 0 0 1 10 (90676120585678) true = box27686_14_gram571_right := by decide +kernel

private def box27686_14_gram572_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram571_left.bind (run row27686Orientation.signs 25 0x7193978387a1819098108094917484939783807387a18471984084a784938173807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_14_gram572_run0 : Option (Grid 12) := box27686_14_gram572_run0Rows.map Grid.ofRows
private theorem box27686_14_gram572_run0_eq : (box27686_14_gram571_left.bind (run row27686Orientation.signs 25 0x7193978387a1819098108094917484939783807387a18471984084a784938173807387a14371437587a375a154a1a471a371)) = box27686_14_gram572_run0 := by decide +kernel

private theorem box27686_14_gram572_run : box27686_14_gram571_left.bind (run row27686Orientation.signs 25 0x7193978387a1819098108094917484939783807387a18471984084a784938173807387a14371437587a375a154a1a471a371) = box27686_14_gram572_run0 :=
  box27686_14_gram572_run0_eq

def box27686_14_gram572 : Tree 12 := .close 25 0x7193978387a1819098108094917484939783807387a18471984084a784938173807387a14371437587a375a154a1a471a371
private theorem box27686_14_gram572_checked : box27686_14_gram572.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram571_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram572_run (by decide +kernel)

private def box27686_14_gram573_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram571_right.bind (run row27686Orientation.signs 32 0x9174978398109174978398109174978398109174978398109174978398408493984084939840849398308473807387a187a3a34140314371437575a154a1a471a371))).map Grid.toRows)
private def box27686_14_gram573_run0 : Option (Grid 12) := box27686_14_gram573_run0Rows.map Grid.ofRows
private theorem box27686_14_gram573_run0_eq : (box27686_14_gram571_right.bind (run row27686Orientation.signs 32 0x9174978398109174978398109174978398109174978398109174978398408493984084939840849398308473807387a187a3a34140314371437575a154a1a471a371)) = box27686_14_gram573_run0 := by decide +kernel

private def box27686_14_gram573_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram573_run0.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27686_14_gram573_run32 : Option (Grid 12) := box27686_14_gram573_run32Rows.map Grid.ofRows
private theorem box27686_14_gram573_run32_eq : (box27686_14_gram573_run0.bind (run row27686Orientation.signs 1 0x9174)) = box27686_14_gram573_run32 := by decide +kernel

private theorem box27686_14_gram573_run : box27686_14_gram571_right.bind (run row27686Orientation.signs 33 0x9174978398109174978398109174978398109174978398109174978398408493984084939840849398308473807387a187a3a34140314371437575a154a1a471a371) = box27686_14_gram573_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x9174978398109174978398109174978398109174978398109174978398408493984084939840849398308473807387a187a3a34140314371437575a154a1a471a371 box27686_14_gram573_run0_eq (box27686_14_gram573_run32_eq)

private def box27686_14_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram573_run32 0 0 3 7 (27071641644031) false).map Grid.toRows)
private def box27686_14_gram573_left : Option (Grid 12) := box27686_14_gram573_leftRows.map Grid.ofRows
private theorem box27686_14_gram573_left_eq : splitChild? row27686Orientation.signs box27686_14_gram573_run32 0 0 3 7 (27071641644031) false = box27686_14_gram573_left := by decide +kernel

private def box27686_14_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram573_run32 0 0 3 7 (27071641644031) true).map Grid.toRows)
private def box27686_14_gram573_right : Option (Grid 12) := box27686_14_gram573_rightRows.map Grid.ofRows
private theorem box27686_14_gram573_right_eq : splitChild? row27686Orientation.signs box27686_14_gram573_run32 0 0 3 7 (27071641644031) true = box27686_14_gram573_right := by decide +kernel

private def box27686_14_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram573_left.bind (run row27686Orientation.signs 32 0xa871874184908190981081a77194917487939783908398739173807387a180919731703171949174819397839873917387a197319174819397839873917387a19731917497838173))).map Grid.toRows)
private def box27686_14_gram574_run0 : Option (Grid 12) := box27686_14_gram574_run0Rows.map Grid.ofRows
private theorem box27686_14_gram574_run0_eq : (box27686_14_gram573_left.bind (run row27686Orientation.signs 32 0xa871874184908190981081a77194917487939783908398739173807387a180919731703171949174819397839873917387a197319174819397839873917387a19731917497838173)) = box27686_14_gram574_run0 := by decide +kernel

private def box27686_14_gram574_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram574_run0.bind (run row27686Orientation.signs 4 0xa871874184908190))).map Grid.toRows)
private def box27686_14_gram574_run32 : Option (Grid 12) := box27686_14_gram574_run32Rows.map Grid.ofRows
private theorem box27686_14_gram574_run32_eq : (box27686_14_gram574_run0.bind (run row27686Orientation.signs 4 0xa871874184908190)) = box27686_14_gram574_run32 := by decide +kernel

private theorem box27686_14_gram574_run : box27686_14_gram573_left.bind (run row27686Orientation.signs 36 0xa871874184908190981081a77194917487939783908398739173807387a180919731703171949174819397839873917387a197319174819397839873917387a19731917497838173) = box27686_14_gram574_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xa871874184908190981081a77194917487939783908398739173807387a180919731703171949174819397839873917387a197319174819397839873917387a19731917497838173 box27686_14_gram574_run0_eq (box27686_14_gram574_run32_eq)

def box27686_14_gram574 : Tree 12 := .close 36 0xa871874184908190981081a77194917487939783908398739173807387a180919731703171949174819397839873917387a197319174819397839873917387a19731917497838173
private theorem box27686_14_gram574_checked : box27686_14_gram574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram573_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram574_run (by decide +kernel)

private def box27686_14_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram573_right.bind (run row27686Orientation.signs 20 0x807387a180917031819098107194917497839173807387a190319174819397839873917397317031))).map Grid.toRows)
private def box27686_14_gram575_run0 : Option (Grid 12) := box27686_14_gram575_run0Rows.map Grid.ofRows
private theorem box27686_14_gram575_run0_eq : (box27686_14_gram573_right.bind (run row27686Orientation.signs 20 0x807387a180917031819098107194917497839173807387a190319174819397839873917397317031)) = box27686_14_gram575_run0 := by decide +kernel

private theorem box27686_14_gram575_run : box27686_14_gram573_right.bind (run row27686Orientation.signs 20 0x807387a180917031819098107194917497839173807387a190319174819397839873917397317031) = box27686_14_gram575_run0 :=
  box27686_14_gram575_run0_eq

def box27686_14_gram575 : Tree 12 := .close 20 0x807387a180917031819098107194917497839173807387a190319174819397839873917397317031
private theorem box27686_14_gram575_checked : box27686_14_gram575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram573_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram575_run (by decide +kernel)

def box27686_14_gram573 : Tree 12 := .split 33 0x9174978398109174978398109174978398109174978398109174978398408493984084939840849398308473807387a187a3a34140314371437575a154a1a471a371 3 7 (27071641644031) box27686_14_gram574 box27686_14_gram575
private theorem box27686_14_gram573_checked : box27686_14_gram573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram571_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram573_run box27686_14_gram573_left_eq box27686_14_gram573_right_eq box27686_14_gram574_checked box27686_14_gram575_checked

def box27686_14_gram571 : Tree 12 := .split 1 0x7031 1 10 (90676120585678) box27686_14_gram572 box27686_14_gram573
private theorem box27686_14_gram571_checked : box27686_14_gram571.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram567_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram571_run box27686_14_gram571_left_eq box27686_14_gram571_right_eq box27686_14_gram572_checked box27686_14_gram573_checked

def box27686_14_gram567 : Tree 12 := .split 0 0x0 1 7 (-90676120585679) box27686_14_gram568 box27686_14_gram571
private theorem box27686_14_gram567_checked : box27686_14_gram567.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram566_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram567_run box27686_14_gram567_left_eq box27686_14_gram567_right_eq box27686_14_gram568_checked box27686_14_gram571_checked

private theorem box27686_14_gram576_run : box27686_14_gram566_right.bind (run row27686Orientation.signs 0 0x0) = box27686_14_gram566_right :=
  run_from_zero row27686Orientation.signs 0 box27686_14_gram566_right

private def box27686_14_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram566_right 0 0 1 7 (-90676120585679) false).map Grid.toRows)
private def box27686_14_gram576_left : Option (Grid 12) := box27686_14_gram576_leftRows.map Grid.ofRows
private theorem box27686_14_gram576_left_eq : splitChild? row27686Orientation.signs box27686_14_gram566_right 0 0 1 7 (-90676120585679) false = box27686_14_gram576_left := by decide +kernel

private def box27686_14_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram566_right 0 0 1 7 (-90676120585679) true).map Grid.toRows)
private def box27686_14_gram576_right : Option (Grid 12) := box27686_14_gram576_rightRows.map Grid.ofRows
private theorem box27686_14_gram576_right_eq : splitChild? row27686Orientation.signs box27686_14_gram566_right 0 0 1 7 (-90676120585679) true = box27686_14_gram576_right := by decide +kernel

private def box27686_14_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram576_left.bind (run row27686Orientation.signs 3 0x974191737031))).map Grid.toRows)
private def box27686_14_gram577_run0 : Option (Grid 12) := box27686_14_gram577_run0Rows.map Grid.ofRows
private theorem box27686_14_gram577_run0_eq : (box27686_14_gram576_left.bind (run row27686Orientation.signs 3 0x974191737031)) = box27686_14_gram577_run0 := by decide +kernel

private theorem box27686_14_gram577_run : box27686_14_gram576_left.bind (run row27686Orientation.signs 3 0x974191737031) = box27686_14_gram577_run0 :=
  box27686_14_gram577_run0_eq

private def box27686_14_gram577_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram577_run0 0 0 1 10 (90676120585678) false).map Grid.toRows)
private def box27686_14_gram577_left : Option (Grid 12) := box27686_14_gram577_leftRows.map Grid.ofRows
private theorem box27686_14_gram577_left_eq : splitChild? row27686Orientation.signs box27686_14_gram577_run0 0 0 1 10 (90676120585678) false = box27686_14_gram577_left := by decide +kernel

private def box27686_14_gram577_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram577_run0 0 0 1 10 (90676120585678) true).map Grid.toRows)
private def box27686_14_gram577_right : Option (Grid 12) := box27686_14_gram577_rightRows.map Grid.ofRows
private theorem box27686_14_gram577_right_eq : splitChild? row27686Orientation.signs box27686_14_gram577_run0 0 0 1 10 (90676120585678) true = box27686_14_gram577_right := by decide +kernel

private def box27686_14_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram577_left.bind (run row27686Orientation.signs 18 0x874184a084908493807387a19871974084a787a3a051a341504140314371435154a1a471))).map Grid.toRows)
private def box27686_14_gram578_run0 : Option (Grid 12) := box27686_14_gram578_run0Rows.map Grid.ofRows
private theorem box27686_14_gram578_run0_eq : (box27686_14_gram577_left.bind (run row27686Orientation.signs 18 0x874184a084908493807387a19871974084a787a3a051a341504140314371435154a1a471)) = box27686_14_gram578_run0 := by decide +kernel

private theorem box27686_14_gram578_run : box27686_14_gram577_left.bind (run row27686Orientation.signs 18 0x874184a084908493807387a19871974084a787a3a051a341504140314371435154a1a471) = box27686_14_gram578_run0 :=
  box27686_14_gram578_run0_eq

def box27686_14_gram578 : Tree 12 := .close 18 0x874184a084908493807387a19871974084a787a3a051a341504140314371435154a1a471
private theorem box27686_14_gram578_checked : box27686_14_gram578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram577_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram578_run (by decide +kernel)

private def box27686_14_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram577_right.bind (run row27686Orientation.signs 15 0x817484718490984084a78493807387a187a3a34140314371435154a1a471))).map Grid.toRows)
private def box27686_14_gram579_run0 : Option (Grid 12) := box27686_14_gram579_run0Rows.map Grid.ofRows
private theorem box27686_14_gram579_run0_eq : (box27686_14_gram577_right.bind (run row27686Orientation.signs 15 0x817484718490984084a78493807387a187a3a34140314371435154a1a471)) = box27686_14_gram579_run0 := by decide +kernel

private theorem box27686_14_gram579_run : box27686_14_gram577_right.bind (run row27686Orientation.signs 15 0x817484718490984084a78493807387a187a3a34140314371435154a1a471) = box27686_14_gram579_run0 :=
  box27686_14_gram579_run0_eq

def box27686_14_gram579 : Tree 12 := .close 15 0x817484718490984084a78493807387a187a3a34140314371435154a1a471
private theorem box27686_14_gram579_checked : box27686_14_gram579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram577_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram579_run (by decide +kernel)

def box27686_14_gram577 : Tree 12 := .split 3 0x974191737031 1 10 (90676120585678) box27686_14_gram578 box27686_14_gram579
private theorem box27686_14_gram577_checked : box27686_14_gram577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram576_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram577_run box27686_14_gram577_left_eq box27686_14_gram577_right_eq box27686_14_gram578_checked box27686_14_gram579_checked

private def box27686_14_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram576_right.bind (run row27686Orientation.signs 3 0xa47184717031))).map Grid.toRows)
private def box27686_14_gram580_run0 : Option (Grid 12) := box27686_14_gram580_run0Rows.map Grid.ofRows
private theorem box27686_14_gram580_run0_eq : (box27686_14_gram576_right.bind (run row27686Orientation.signs 3 0xa47184717031)) = box27686_14_gram580_run0 := by decide +kernel

private theorem box27686_14_gram580_run : box27686_14_gram576_right.bind (run row27686Orientation.signs 3 0xa47184717031) = box27686_14_gram580_run0 :=
  box27686_14_gram580_run0_eq

private def box27686_14_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram580_run0 0 0 1 10 (90676120585678) false).map Grid.toRows)
private def box27686_14_gram580_left : Option (Grid 12) := box27686_14_gram580_leftRows.map Grid.ofRows
private theorem box27686_14_gram580_left_eq : splitChild? row27686Orientation.signs box27686_14_gram580_run0 0 0 1 10 (90676120585678) false = box27686_14_gram580_left := by decide +kernel

private def box27686_14_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram580_run0 0 0 1 10 (90676120585678) true).map Grid.toRows)
private def box27686_14_gram580_right : Option (Grid 12) := box27686_14_gram580_rightRows.map Grid.ofRows
private theorem box27686_14_gram580_right_eq : splitChild? row27686Orientation.signs box27686_14_gram580_run0 0 0 1 10 (90676120585678) true = box27686_14_gram580_right := by decide +kernel

private def box27686_14_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram580_left.bind (run row27686Orientation.signs 14 0x9871973181907194917497839180984084a7807387a187a3a471a371))).map Grid.toRows)
private def box27686_14_gram581_run0 : Option (Grid 12) := box27686_14_gram581_run0Rows.map Grid.ofRows
private theorem box27686_14_gram581_run0_eq : (box27686_14_gram580_left.bind (run row27686Orientation.signs 14 0x9871973181907194917497839180984084a7807387a187a3a471a371)) = box27686_14_gram581_run0 := by decide +kernel

private theorem box27686_14_gram581_run : box27686_14_gram580_left.bind (run row27686Orientation.signs 14 0x9871973181907194917497839180984084a7807387a187a3a471a371) = box27686_14_gram581_run0 :=
  box27686_14_gram581_run0_eq

def box27686_14_gram581 : Tree 12 := .close 14 0x9871973181907194917497839180984084a7807387a187a3a471a371
private theorem box27686_14_gram581_checked : box27686_14_gram581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram580_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram581_run (by decide +kernel)

private def box27686_14_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram580_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a941))).map Grid.toRows)
private def box27686_14_gram582_run0 : Option (Grid 12) := box27686_14_gram582_run0Rows.map Grid.ofRows
private theorem box27686_14_gram582_run0_eq : (box27686_14_gram580_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a941)) = box27686_14_gram582_run0 := by decide +kernel

private theorem box27686_14_gram582_run : box27686_14_gram580_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a941) = box27686_14_gram582_run0 :=
  box27686_14_gram582_run0_eq

private def box27686_14_gram582_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram582_run0 0 0 3 7 (51003243083561) false).map Grid.toRows)
private def box27686_14_gram582_left : Option (Grid 12) := box27686_14_gram582_leftRows.map Grid.ofRows
private theorem box27686_14_gram582_left_eq : splitChild? row27686Orientation.signs box27686_14_gram582_run0 0 0 3 7 (51003243083561) false = box27686_14_gram582_left := by decide +kernel

private def box27686_14_gram582_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram582_run0 0 0 3 7 (51003243083561) true).map Grid.toRows)
private def box27686_14_gram582_right : Option (Grid 12) := box27686_14_gram582_rightRows.map Grid.ofRows
private theorem box27686_14_gram582_right_eq : splitChild? row27686Orientation.signs box27686_14_gram582_run0 0 0 3 7 (51003243083561) true = box27686_14_gram582_right := by decide +kernel

private def box27686_14_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram582_left.bind (run row27686Orientation.signs 22 0x91749783917387a18741819397839173849098109174978398408473807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_14_gram583_run0 : Option (Grid 12) := box27686_14_gram583_run0Rows.map Grid.ofRows
private theorem box27686_14_gram583_run0_eq : (box27686_14_gram582_left.bind (run row27686Orientation.signs 22 0x91749783917387a18741819397839173849098109174978398408473807387a1403187a38493a37143717031)) = box27686_14_gram583_run0 := by decide +kernel

private theorem box27686_14_gram583_run : box27686_14_gram582_left.bind (run row27686Orientation.signs 22 0x91749783917387a18741819397839173849098109174978398408473807387a1403187a38493a37143717031) = box27686_14_gram583_run0 :=
  box27686_14_gram583_run0_eq

def box27686_14_gram583 : Tree 12 := .close 22 0x91749783917387a18741819397839173849098109174978398408473807387a1403187a38493a37143717031
private theorem box27686_14_gram583_checked : box27686_14_gram583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram582_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram583_run (by decide +kernel)

private def box27686_14_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram582_right.bind (run row27686Orientation.signs 25 0x7193978387a18190981091749783874198a08490a94098408473807387a1a051403187a38493a983a0735073a37143717031))).map Grid.toRows)
private def box27686_14_gram584_run0 : Option (Grid 12) := box27686_14_gram584_run0Rows.map Grid.ofRows
private theorem box27686_14_gram584_run0_eq : (box27686_14_gram582_right.bind (run row27686Orientation.signs 25 0x7193978387a18190981091749783874198a08490a94098408473807387a1a051403187a38493a983a0735073a37143717031)) = box27686_14_gram584_run0 := by decide +kernel

private theorem box27686_14_gram584_run : box27686_14_gram582_right.bind (run row27686Orientation.signs 25 0x7193978387a18190981091749783874198a08490a94098408473807387a1a051403187a38493a983a0735073a37143717031) = box27686_14_gram584_run0 :=
  box27686_14_gram584_run0_eq

def box27686_14_gram584 : Tree 12 := .close 25 0x7193978387a18190981091749783874198a08490a94098408473807387a1a051403187a38493a983a0735073a37143717031
private theorem box27686_14_gram584_checked : box27686_14_gram584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram582_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram584_run (by decide +kernel)

def box27686_14_gram582 : Tree 12 := .split 6 0xa3414371437575a154a1a941 3 7 (51003243083561) box27686_14_gram583 box27686_14_gram584
private theorem box27686_14_gram582_checked : box27686_14_gram582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram580_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram582_run box27686_14_gram582_left_eq box27686_14_gram582_right_eq box27686_14_gram583_checked box27686_14_gram584_checked

def box27686_14_gram580 : Tree 12 := .split 3 0xa47184717031 1 10 (90676120585678) box27686_14_gram581 box27686_14_gram582
private theorem box27686_14_gram580_checked : box27686_14_gram580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram576_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram580_run box27686_14_gram580_left_eq box27686_14_gram580_right_eq box27686_14_gram581_checked box27686_14_gram582_checked

def box27686_14_gram576 : Tree 12 := .split 0 0x0 1 7 (-90676120585679) box27686_14_gram577 box27686_14_gram580
private theorem box27686_14_gram576_checked : box27686_14_gram576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram566_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram576_run box27686_14_gram576_left_eq box27686_14_gram576_right_eq box27686_14_gram577_checked box27686_14_gram580_checked

def box27686_14_gram566 : Tree 12 := .split 0 0x0 3 7 (39037442363796) box27686_14_gram567 box27686_14_gram576
private theorem box27686_14_gram566_checked : box27686_14_gram566.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram542_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram566_run box27686_14_gram566_left_eq box27686_14_gram566_right_eq box27686_14_gram567_checked box27686_14_gram576_checked

def box27686_14_gram542 : Tree 12 := .split 0 0x0 1 10 (67499614214712) box27686_14_gram543 box27686_14_gram566
theorem box27686_14_gram542_checked : box27686_14_gram542.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram541_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram542_run box27686_14_gram542_left_eq box27686_14_gram542_right_eq box27686_14_gram543_checked box27686_14_gram566_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
