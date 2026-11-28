module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box11.Bounds

/-! # Gram checks for row 27686 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_11_gram496_run : box27686_11_gram495_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram495_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram495_left

private def box27686_11_gram496_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram495_left 0 0 1 10 (66143816184664) false).map Grid.toRows)
private def box27686_11_gram496_left : Option (Grid 12) := box27686_11_gram496_leftRows.map Grid.ofRows
private theorem box27686_11_gram496_left_eq : splitChild? row27686Orientation.signs box27686_11_gram495_left 0 0 1 10 (66143816184664) false = box27686_11_gram496_left := by decide +kernel

private def box27686_11_gram496_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram495_left 0 0 1 10 (66143816184664) true).map Grid.toRows)
private def box27686_11_gram496_right : Option (Grid 12) := box27686_11_gram496_rightRows.map Grid.ofRows
private theorem box27686_11_gram496_right_eq : splitChild? row27686Orientation.signs box27686_11_gram495_left 0 0 1 10 (66143816184664) true = box27686_11_gram496_right := by decide +kernel

private theorem box27686_11_gram497_run : box27686_11_gram496_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram496_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram496_left

private def box27686_11_gram497_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram496_left 0 0 3 7 (37895192257486) false).map Grid.toRows)
private def box27686_11_gram497_left : Option (Grid 12) := box27686_11_gram497_leftRows.map Grid.ofRows
private theorem box27686_11_gram497_left_eq : splitChild? row27686Orientation.signs box27686_11_gram496_left 0 0 3 7 (37895192257486) false = box27686_11_gram497_left := by decide +kernel

private def box27686_11_gram497_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram496_left 0 0 3 7 (37895192257486) true).map Grid.toRows)
private def box27686_11_gram497_right : Option (Grid 12) := box27686_11_gram497_rightRows.map Grid.ofRows
private theorem box27686_11_gram497_right_eq : splitChild? row27686Orientation.signs box27686_11_gram496_left 0 0 3 7 (37895192257486) true = box27686_11_gram497_right := by decide +kernel

private theorem box27686_11_gram498_run : box27686_11_gram497_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram497_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram497_left

private def box27686_11_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram497_left 0 0 1 7 (-89453929917239) false).map Grid.toRows)
private def box27686_11_gram498_left : Option (Grid 12) := box27686_11_gram498_leftRows.map Grid.ofRows
private theorem box27686_11_gram498_left_eq : splitChild? row27686Orientation.signs box27686_11_gram497_left 0 0 1 7 (-89453929917239) false = box27686_11_gram498_left := by decide +kernel

private def box27686_11_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram497_left 0 0 1 7 (-89453929917239) true).map Grid.toRows)
private def box27686_11_gram498_right : Option (Grid 12) := box27686_11_gram498_rightRows.map Grid.ofRows
private theorem box27686_11_gram498_right_eq : splitChild? row27686Orientation.signs box27686_11_gram497_left 0 0 1 7 (-89453929917239) true = box27686_11_gram498_right := by decide +kernel

private def box27686_11_gram499_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram498_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_11_gram499_run0 : Option (Grid 12) := box27686_11_gram499_run0Rows.map Grid.ofRows
private theorem box27686_11_gram499_run0_eq : (box27686_11_gram498_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_11_gram499_run0 := by decide +kernel

private theorem box27686_11_gram499_run : box27686_11_gram498_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_11_gram499_run0 :=
  box27686_11_gram499_run0_eq

private def box27686_11_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram499_run0 0 0 1 10 (42833702452090) false).map Grid.toRows)
private def box27686_11_gram499_left : Option (Grid 12) := box27686_11_gram499_leftRows.map Grid.ofRows
private theorem box27686_11_gram499_left_eq : splitChild? row27686Orientation.signs box27686_11_gram499_run0 0 0 1 10 (42833702452090) false = box27686_11_gram499_left := by decide +kernel

private def box27686_11_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram499_run0 0 0 1 10 (42833702452090) true).map Grid.toRows)
private def box27686_11_gram499_right : Option (Grid 12) := box27686_11_gram499_rightRows.map Grid.ofRows
private theorem box27686_11_gram499_right_eq : splitChild? row27686Orientation.signs box27686_11_gram499_run0 0 0 1 10 (42833702452090) true = box27686_11_gram499_right := by decide +kernel

private def box27686_11_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram499_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_11_gram500_run0 : Option (Grid 12) := box27686_11_gram500_run0Rows.map Grid.ofRows
private theorem box27686_11_gram500_run0_eq : (box27686_11_gram499_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471)) = box27686_11_gram500_run0 := by decide +kernel

private theorem box27686_11_gram500_run : box27686_11_gram499_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471) = box27686_11_gram500_run0 :=
  box27686_11_gram500_run0_eq

def box27686_11_gram500 : Tree 12 := .close 8 0x874184909840983084a7807387a1a471
private theorem box27686_11_gram500_checked : box27686_11_gram500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram499_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram500_run (by decide +kernel)

private def box27686_11_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram499_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_11_gram501_run0 : Option (Grid 12) := box27686_11_gram501_run0Rows.map Grid.ofRows
private theorem box27686_11_gram501_run0_eq : (box27686_11_gram499_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_11_gram501_run0 := by decide +kernel

private theorem box27686_11_gram501_run : box27686_11_gram499_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_11_gram501_run0 :=
  box27686_11_gram501_run0_eq

private def box27686_11_gram501_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram501_run0 0 0 3 7 (25887384663013) false).map Grid.toRows)
private def box27686_11_gram501_left : Option (Grid 12) := box27686_11_gram501_leftRows.map Grid.ofRows
private theorem box27686_11_gram501_left_eq : splitChild? row27686Orientation.signs box27686_11_gram501_run0 0 0 3 7 (25887384663013) false = box27686_11_gram501_left := by decide +kernel

private def box27686_11_gram501_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram501_run0 0 0 3 7 (25887384663013) true).map Grid.toRows)
private def box27686_11_gram501_right : Option (Grid 12) := box27686_11_gram501_rightRows.map Grid.ofRows
private theorem box27686_11_gram501_right_eq : splitChild? row27686Orientation.signs box27686_11_gram501_run0 0 0 3 7 (25887384663013) true = box27686_11_gram501_right := by decide +kernel

private def box27686_11_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram501_left.bind (run row27686Orientation.signs 10 0x87418490984084a7807387a187a38493a3714371))).map Grid.toRows)
private def box27686_11_gram502_run0 : Option (Grid 12) := box27686_11_gram502_run0Rows.map Grid.ofRows
private theorem box27686_11_gram502_run0_eq : (box27686_11_gram501_left.bind (run row27686Orientation.signs 10 0x87418490984084a7807387a187a38493a3714371)) = box27686_11_gram502_run0 := by decide +kernel

private theorem box27686_11_gram502_run : box27686_11_gram501_left.bind (run row27686Orientation.signs 10 0x87418490984084a7807387a187a38493a3714371) = box27686_11_gram502_run0 :=
  box27686_11_gram502_run0_eq

def box27686_11_gram502 : Tree 12 := .close 10 0x87418490984084a7807387a187a38493a3714371
private theorem box27686_11_gram502_checked : box27686_11_gram502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram501_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram502_run (by decide +kernel)

private def box27686_11_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram501_right.bind (run row27686Orientation.signs 10 0x87418490984084a7807387a187a38493a3714371))).map Grid.toRows)
private def box27686_11_gram503_run0 : Option (Grid 12) := box27686_11_gram503_run0Rows.map Grid.ofRows
private theorem box27686_11_gram503_run0_eq : (box27686_11_gram501_right.bind (run row27686Orientation.signs 10 0x87418490984084a7807387a187a38493a3714371)) = box27686_11_gram503_run0 := by decide +kernel

private theorem box27686_11_gram503_run : box27686_11_gram501_right.bind (run row27686Orientation.signs 10 0x87418490984084a7807387a187a38493a3714371) = box27686_11_gram503_run0 :=
  box27686_11_gram503_run0_eq

def box27686_11_gram503 : Tree 12 := .close 10 0x87418490984084a7807387a187a38493a3714371
private theorem box27686_11_gram503_checked : box27686_11_gram503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram501_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram503_run (by decide +kernel)

def box27686_11_gram501 : Tree 12 := .split 4 0x437575a154a1a471 3 7 (25887384663013) box27686_11_gram502 box27686_11_gram503
private theorem box27686_11_gram501_checked : box27686_11_gram501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram499_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram501_run box27686_11_gram501_left_eq box27686_11_gram501_right_eq box27686_11_gram502_checked box27686_11_gram503_checked

def box27686_11_gram499 : Tree 12 := .split 2 0x84717031 1 10 (42833702452090) box27686_11_gram500 box27686_11_gram501
private theorem box27686_11_gram499_checked : box27686_11_gram499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram498_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram499_run box27686_11_gram499_left_eq box27686_11_gram499_right_eq box27686_11_gram500_checked box27686_11_gram501_checked

private def box27686_11_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram498_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_11_gram504_run0 : Option (Grid 12) := box27686_11_gram504_run0Rows.map Grid.ofRows
private theorem box27686_11_gram504_run0_eq : (box27686_11_gram498_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_11_gram504_run0 := by decide +kernel

private theorem box27686_11_gram504_run : box27686_11_gram498_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_11_gram504_run0 :=
  box27686_11_gram504_run0_eq

private def box27686_11_gram504_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram504_run0 0 0 1 10 (42833702452090) false).map Grid.toRows)
private def box27686_11_gram504_left : Option (Grid 12) := box27686_11_gram504_leftRows.map Grid.ofRows
private theorem box27686_11_gram504_left_eq : splitChild? row27686Orientation.signs box27686_11_gram504_run0 0 0 1 10 (42833702452090) false = box27686_11_gram504_left := by decide +kernel

private def box27686_11_gram504_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram504_run0 0 0 1 10 (42833702452090) true).map Grid.toRows)
private def box27686_11_gram504_right : Option (Grid 12) := box27686_11_gram504_rightRows.map Grid.ofRows
private theorem box27686_11_gram504_right_eq : splitChild? row27686Orientation.signs box27686_11_gram504_run0 0 0 1 10 (42833702452090) true = box27686_11_gram504_right := by decide +kernel

private def box27686_11_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram504_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_11_gram505_run0 : Option (Grid 12) := box27686_11_gram505_run0Rows.map Grid.ofRows
private theorem box27686_11_gram505_run0_eq : (box27686_11_gram504_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_11_gram505_run0 := by decide +kernel

private theorem box27686_11_gram505_run : box27686_11_gram504_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_11_gram505_run0 :=
  box27686_11_gram505_run0_eq

def box27686_11_gram505 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_11_gram505_checked : box27686_11_gram505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram504_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram505_run (by decide +kernel)

private def box27686_11_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram504_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471))).map Grid.toRows)
private def box27686_11_gram506_run0 : Option (Grid 12) := box27686_11_gram506_run0Rows.map Grid.ofRows
private theorem box27686_11_gram506_run0_eq : (box27686_11_gram504_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471)) = box27686_11_gram506_run0 := by decide +kernel

private theorem box27686_11_gram506_run : box27686_11_gram504_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471) = box27686_11_gram506_run0 :=
  box27686_11_gram506_run0_eq

def box27686_11_gram506 : Tree 12 := .close 7 0x81748490984084a7807387a1a471
private theorem box27686_11_gram506_checked : box27686_11_gram506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram504_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram506_run (by decide +kernel)

def box27686_11_gram504 : Tree 12 := .split 2 0x84717031 1 10 (42833702452090) box27686_11_gram505 box27686_11_gram506
private theorem box27686_11_gram504_checked : box27686_11_gram504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram498_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram504_run box27686_11_gram504_left_eq box27686_11_gram504_right_eq box27686_11_gram505_checked box27686_11_gram506_checked

def box27686_11_gram498 : Tree 12 := .split 0 0x0 1 7 (-89453929917239) box27686_11_gram499 box27686_11_gram504
private theorem box27686_11_gram498_checked : box27686_11_gram498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram497_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram498_run box27686_11_gram498_left_eq box27686_11_gram498_right_eq box27686_11_gram499_checked box27686_11_gram504_checked

private theorem box27686_11_gram507_run : box27686_11_gram497_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram497_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram497_right

private def box27686_11_gram507_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram497_right 0 0 1 7 (-89453929917239) false).map Grid.toRows)
private def box27686_11_gram507_left : Option (Grid 12) := box27686_11_gram507_leftRows.map Grid.ofRows
private theorem box27686_11_gram507_left_eq : splitChild? row27686Orientation.signs box27686_11_gram497_right 0 0 1 7 (-89453929917239) false = box27686_11_gram507_left := by decide +kernel

private def box27686_11_gram507_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram497_right 0 0 1 7 (-89453929917239) true).map Grid.toRows)
private def box27686_11_gram507_right : Option (Grid 12) := box27686_11_gram507_rightRows.map Grid.ofRows
private theorem box27686_11_gram507_right_eq : splitChild? row27686Orientation.signs box27686_11_gram497_right 0 0 1 7 (-89453929917239) true = box27686_11_gram507_right := by decide +kernel

private def box27686_11_gram508_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram507_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_11_gram508_run0 : Option (Grid 12) := box27686_11_gram508_run0Rows.map Grid.ofRows
private theorem box27686_11_gram508_run0_eq : (box27686_11_gram507_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_11_gram508_run0 := by decide +kernel

private theorem box27686_11_gram508_run : box27686_11_gram507_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_11_gram508_run0 :=
  box27686_11_gram508_run0_eq

private def box27686_11_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram508_run0 0 0 1 10 (42833702452090) false).map Grid.toRows)
private def box27686_11_gram508_left : Option (Grid 12) := box27686_11_gram508_leftRows.map Grid.ofRows
private theorem box27686_11_gram508_left_eq : splitChild? row27686Orientation.signs box27686_11_gram508_run0 0 0 1 10 (42833702452090) false = box27686_11_gram508_left := by decide +kernel

private def box27686_11_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram508_run0 0 0 1 10 (42833702452090) true).map Grid.toRows)
private def box27686_11_gram508_right : Option (Grid 12) := box27686_11_gram508_rightRows.map Grid.ofRows
private theorem box27686_11_gram508_right_eq : splitChild? row27686Orientation.signs box27686_11_gram508_run0 0 0 1 10 (42833702452090) true = box27686_11_gram508_right := by decide +kernel

private def box27686_11_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram508_left.bind (run row27686Orientation.signs 6 0x8490984084a7807387a1a471))).map Grid.toRows)
private def box27686_11_gram509_run0 : Option (Grid 12) := box27686_11_gram509_run0Rows.map Grid.ofRows
private theorem box27686_11_gram509_run0_eq : (box27686_11_gram508_left.bind (run row27686Orientation.signs 6 0x8490984084a7807387a1a471)) = box27686_11_gram509_run0 := by decide +kernel

private theorem box27686_11_gram509_run : box27686_11_gram508_left.bind (run row27686Orientation.signs 6 0x8490984084a7807387a1a471) = box27686_11_gram509_run0 :=
  box27686_11_gram509_run0_eq

def box27686_11_gram509 : Tree 12 := .close 6 0x8490984084a7807387a1a471
private theorem box27686_11_gram509_checked : box27686_11_gram509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram508_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram509_run (by decide +kernel)

private def box27686_11_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram508_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_11_gram510_run0 : Option (Grid 12) := box27686_11_gram510_run0Rows.map Grid.ofRows
private theorem box27686_11_gram510_run0_eq : (box27686_11_gram508_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_11_gram510_run0 := by decide +kernel

private theorem box27686_11_gram510_run : box27686_11_gram508_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_11_gram510_run0 :=
  box27686_11_gram510_run0_eq

private def box27686_11_gram510_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram510_run0 0 0 3 7 (49902999851959) false).map Grid.toRows)
private def box27686_11_gram510_left : Option (Grid 12) := box27686_11_gram510_leftRows.map Grid.ofRows
private theorem box27686_11_gram510_left_eq : splitChild? row27686Orientation.signs box27686_11_gram510_run0 0 0 3 7 (49902999851959) false = box27686_11_gram510_left := by decide +kernel

private def box27686_11_gram510_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram510_run0 0 0 3 7 (49902999851959) true).map Grid.toRows)
private def box27686_11_gram510_right : Option (Grid 12) := box27686_11_gram510_rightRows.map Grid.ofRows
private theorem box27686_11_gram510_right_eq : splitChild? row27686Orientation.signs box27686_11_gram510_run0 0 0 3 7 (49902999851959) true = box27686_11_gram510_right := by decide +kernel

private def box27686_11_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram510_left.bind (run row27686Orientation.signs 12 0x84a084909830a073807387a1a341403187a3a37143717031))).map Grid.toRows)
private def box27686_11_gram511_run0 : Option (Grid 12) := box27686_11_gram511_run0Rows.map Grid.ofRows
private theorem box27686_11_gram511_run0_eq : (box27686_11_gram510_left.bind (run row27686Orientation.signs 12 0x84a084909830a073807387a1a341403187a3a37143717031)) = box27686_11_gram511_run0 := by decide +kernel

private theorem box27686_11_gram511_run : box27686_11_gram510_left.bind (run row27686Orientation.signs 12 0x84a084909830a073807387a1a341403187a3a37143717031) = box27686_11_gram511_run0 :=
  box27686_11_gram511_run0_eq

def box27686_11_gram511 : Tree 12 := .close 12 0x84a084909830a073807387a1a341403187a3a37143717031
private theorem box27686_11_gram511_checked : box27686_11_gram511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram510_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram511_run (by decide +kernel)

private def box27686_11_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram510_right.bind (run row27686Orientation.signs 11 0x84908470984084a7807387a1403187a3a37143717031))).map Grid.toRows)
private def box27686_11_gram512_run0 : Option (Grid 12) := box27686_11_gram512_run0Rows.map Grid.ofRows
private theorem box27686_11_gram512_run0_eq : (box27686_11_gram510_right.bind (run row27686Orientation.signs 11 0x84908470984084a7807387a1403187a3a37143717031)) = box27686_11_gram512_run0 := by decide +kernel

private theorem box27686_11_gram512_run : box27686_11_gram510_right.bind (run row27686Orientation.signs 11 0x84908470984084a7807387a1403187a3a37143717031) = box27686_11_gram512_run0 :=
  box27686_11_gram512_run0_eq

def box27686_11_gram512 : Tree 12 := .close 11 0x84908470984084a7807387a1403187a3a37143717031
private theorem box27686_11_gram512_checked : box27686_11_gram512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram510_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram512_run (by decide +kernel)

def box27686_11_gram510 : Tree 12 := .split 3 0x435154a1a471 3 7 (49902999851959) box27686_11_gram511 box27686_11_gram512
private theorem box27686_11_gram510_checked : box27686_11_gram510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram508_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram510_run box27686_11_gram510_left_eq box27686_11_gram510_right_eq box27686_11_gram511_checked box27686_11_gram512_checked

def box27686_11_gram508 : Tree 12 := .split 2 0x84717031 1 10 (42833702452090) box27686_11_gram509 box27686_11_gram510
private theorem box27686_11_gram508_checked : box27686_11_gram508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram507_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram508_run box27686_11_gram508_left_eq box27686_11_gram508_right_eq box27686_11_gram509_checked box27686_11_gram510_checked

private def box27686_11_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram507_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_11_gram513_run0 : Option (Grid 12) := box27686_11_gram513_run0Rows.map Grid.ofRows
private theorem box27686_11_gram513_run0_eq : (box27686_11_gram507_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_11_gram513_run0 := by decide +kernel

private theorem box27686_11_gram513_run : box27686_11_gram507_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_11_gram513_run0 :=
  box27686_11_gram513_run0_eq

private def box27686_11_gram513_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram513_run0 0 0 1 10 (42833702452090) false).map Grid.toRows)
private def box27686_11_gram513_left : Option (Grid 12) := box27686_11_gram513_leftRows.map Grid.ofRows
private theorem box27686_11_gram513_left_eq : splitChild? row27686Orientation.signs box27686_11_gram513_run0 0 0 1 10 (42833702452090) false = box27686_11_gram513_left := by decide +kernel

private def box27686_11_gram513_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram513_run0 0 0 1 10 (42833702452090) true).map Grid.toRows)
private def box27686_11_gram513_right : Option (Grid 12) := box27686_11_gram513_rightRows.map Grid.ofRows
private theorem box27686_11_gram513_right_eq : splitChild? row27686Orientation.signs box27686_11_gram513_run0 0 0 1 10 (42833702452090) true = box27686_11_gram513_right := by decide +kernel

private def box27686_11_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram513_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_11_gram514_run0 : Option (Grid 12) := box27686_11_gram514_run0Rows.map Grid.ofRows
private theorem box27686_11_gram514_run0_eq : (box27686_11_gram513_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_11_gram514_run0 := by decide +kernel

private theorem box27686_11_gram514_run : box27686_11_gram513_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_11_gram514_run0 :=
  box27686_11_gram514_run0_eq

def box27686_11_gram514 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_11_gram514_checked : box27686_11_gram514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram513_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram514_run (by decide +kernel)

private def box27686_11_gram515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram513_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_11_gram515_run0 : Option (Grid 12) := box27686_11_gram515_run0Rows.map Grid.ofRows
private theorem box27686_11_gram515_run0_eq : (box27686_11_gram513_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_11_gram515_run0 := by decide +kernel

private theorem box27686_11_gram515_run : box27686_11_gram513_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_11_gram515_run0 :=
  box27686_11_gram515_run0_eq

def box27686_11_gram515 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_11_gram515_checked : box27686_11_gram515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram513_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram515_run (by decide +kernel)

def box27686_11_gram513 : Tree 12 := .split 2 0x84717031 1 10 (42833702452090) box27686_11_gram514 box27686_11_gram515
private theorem box27686_11_gram513_checked : box27686_11_gram513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram507_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram513_run box27686_11_gram513_left_eq box27686_11_gram513_right_eq box27686_11_gram514_checked box27686_11_gram515_checked

def box27686_11_gram507 : Tree 12 := .split 0 0x0 1 7 (-89453929917239) box27686_11_gram508 box27686_11_gram513
private theorem box27686_11_gram507_checked : box27686_11_gram507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram497_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram507_run box27686_11_gram507_left_eq box27686_11_gram507_right_eq box27686_11_gram508_checked box27686_11_gram513_checked

def box27686_11_gram497 : Tree 12 := .split 0 0x0 3 7 (37895192257486) box27686_11_gram498 box27686_11_gram507
private theorem box27686_11_gram497_checked : box27686_11_gram497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram496_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram497_run box27686_11_gram497_left_eq box27686_11_gram497_right_eq box27686_11_gram498_checked box27686_11_gram507_checked

private theorem box27686_11_gram516_run : box27686_11_gram496_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram496_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram496_right

private def box27686_11_gram516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram496_right 0 0 3 7 (37895192257486) false).map Grid.toRows)
private def box27686_11_gram516_left : Option (Grid 12) := box27686_11_gram516_leftRows.map Grid.ofRows
private theorem box27686_11_gram516_left_eq : splitChild? row27686Orientation.signs box27686_11_gram496_right 0 0 3 7 (37895192257486) false = box27686_11_gram516_left := by decide +kernel

private def box27686_11_gram516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram496_right 0 0 3 7 (37895192257486) true).map Grid.toRows)
private def box27686_11_gram516_right : Option (Grid 12) := box27686_11_gram516_rightRows.map Grid.ofRows
private theorem box27686_11_gram516_right_eq : splitChild? row27686Orientation.signs box27686_11_gram496_right 0 0 3 7 (37895192257486) true = box27686_11_gram516_right := by decide +kernel

private theorem box27686_11_gram517_run : box27686_11_gram516_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram516_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram516_left

private def box27686_11_gram517_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram516_left 0 0 1 10 (89453929917238) false).map Grid.toRows)
private def box27686_11_gram517_left : Option (Grid 12) := box27686_11_gram517_leftRows.map Grid.ofRows
private theorem box27686_11_gram517_left_eq : splitChild? row27686Orientation.signs box27686_11_gram516_left 0 0 1 10 (89453929917238) false = box27686_11_gram517_left := by decide +kernel

private def box27686_11_gram517_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram516_left 0 0 1 10 (89453929917238) true).map Grid.toRows)
private def box27686_11_gram517_right : Option (Grid 12) := box27686_11_gram517_rightRows.map Grid.ofRows
private theorem box27686_11_gram517_right_eq : splitChild? row27686Orientation.signs box27686_11_gram516_left 0 0 1 10 (89453929917238) true = box27686_11_gram517_right := by decide +kernel

private theorem box27686_11_gram518_run : box27686_11_gram517_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram517_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram517_left

private def box27686_11_gram518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram517_left 0 0 1 7 (-89453929917239) false).map Grid.toRows)
private def box27686_11_gram518_left : Option (Grid 12) := box27686_11_gram518_leftRows.map Grid.ofRows
private theorem box27686_11_gram518_left_eq : splitChild? row27686Orientation.signs box27686_11_gram517_left 0 0 1 7 (-89453929917239) false = box27686_11_gram518_left := by decide +kernel

private def box27686_11_gram518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram517_left 0 0 1 7 (-89453929917239) true).map Grid.toRows)
private def box27686_11_gram518_right : Option (Grid 12) := box27686_11_gram518_rightRows.map Grid.ofRows
private theorem box27686_11_gram518_right_eq : splitChild? row27686Orientation.signs box27686_11_gram517_left 0 0 1 7 (-89453929917239) true = box27686_11_gram518_right := by decide +kernel

private def box27686_11_gram519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram518_left.bind (run row27686Orientation.signs 16 0x87418490984084a7807387a187a384934371a341437575a154a1a471a3717031))).map Grid.toRows)
private def box27686_11_gram519_run0 : Option (Grid 12) := box27686_11_gram519_run0Rows.map Grid.ofRows
private theorem box27686_11_gram519_run0_eq : (box27686_11_gram518_left.bind (run row27686Orientation.signs 16 0x87418490984084a7807387a187a384934371a341437575a154a1a471a3717031)) = box27686_11_gram519_run0 := by decide +kernel

private theorem box27686_11_gram519_run : box27686_11_gram518_left.bind (run row27686Orientation.signs 16 0x87418490984084a7807387a187a384934371a341437575a154a1a471a3717031) = box27686_11_gram519_run0 :=
  box27686_11_gram519_run0_eq

def box27686_11_gram519 : Tree 12 := .close 16 0x87418490984084a7807387a187a384934371a341437575a154a1a471a3717031
private theorem box27686_11_gram519_checked : box27686_11_gram519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram518_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram519_run (by decide +kernel)

private def box27686_11_gram520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram518_right.bind (run row27686Orientation.signs 28 0xa87187418490819098107194809491749783807387a1847197419180984084a784938173807387a14371437587a375a154a1a471a3717031))).map Grid.toRows)
private def box27686_11_gram520_run0 : Option (Grid 12) := box27686_11_gram520_run0Rows.map Grid.ofRows
private theorem box27686_11_gram520_run0_eq : (box27686_11_gram518_right.bind (run row27686Orientation.signs 28 0xa87187418490819098107194809491749783807387a1847197419180984084a784938173807387a14371437587a375a154a1a471a3717031)) = box27686_11_gram520_run0 := by decide +kernel

private theorem box27686_11_gram520_run : box27686_11_gram518_right.bind (run row27686Orientation.signs 28 0xa87187418490819098107194809491749783807387a1847197419180984084a784938173807387a14371437587a375a154a1a471a3717031) = box27686_11_gram520_run0 :=
  box27686_11_gram520_run0_eq

def box27686_11_gram520 : Tree 12 := .close 28 0xa87187418490819098107194809491749783807387a1847197419180984084a784938173807387a14371437587a375a154a1a471a3717031
private theorem box27686_11_gram520_checked : box27686_11_gram520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram518_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram520_run (by decide +kernel)

def box27686_11_gram518 : Tree 12 := .split 0 0x0 1 7 (-89453929917239) box27686_11_gram519 box27686_11_gram520
private theorem box27686_11_gram518_checked : box27686_11_gram518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram517_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram518_run box27686_11_gram518_left_eq box27686_11_gram518_right_eq box27686_11_gram519_checked box27686_11_gram520_checked

private def box27686_11_gram521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram517_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_11_gram521_run0 : Option (Grid 12) := box27686_11_gram521_run0Rows.map Grid.ofRows
private theorem box27686_11_gram521_run0_eq : (box27686_11_gram517_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_11_gram521_run0 := by decide +kernel

private theorem box27686_11_gram521_run : box27686_11_gram517_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_11_gram521_run0 :=
  box27686_11_gram521_run0_eq

private def box27686_11_gram521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram521_run0 0 0 1 7 (-89453929917239) false).map Grid.toRows)
private def box27686_11_gram521_left : Option (Grid 12) := box27686_11_gram521_leftRows.map Grid.ofRows
private theorem box27686_11_gram521_left_eq : splitChild? row27686Orientation.signs box27686_11_gram521_run0 0 0 1 7 (-89453929917239) false = box27686_11_gram521_left := by decide +kernel

private def box27686_11_gram521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram521_run0 0 0 1 7 (-89453929917239) true).map Grid.toRows)
private def box27686_11_gram521_right : Option (Grid 12) := box27686_11_gram521_rightRows.map Grid.ofRows
private theorem box27686_11_gram521_right_eq : splitChild? row27686Orientation.signs box27686_11_gram521_run0 0 0 1 7 (-89453929917239) true = box27686_11_gram521_right := by decide +kernel

private def box27686_11_gram522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram521_left.bind (run row27686Orientation.signs 21 0xa981a971a941973181909180981091749783984084a58573807387a187a3a341849354a1a47143717031))).map Grid.toRows)
private def box27686_11_gram522_run0 : Option (Grid 12) := box27686_11_gram522_run0Rows.map Grid.ofRows
private theorem box27686_11_gram522_run0_eq : (box27686_11_gram521_left.bind (run row27686Orientation.signs 21 0xa981a971a941973181909180981091749783984084a58573807387a187a3a341849354a1a47143717031)) = box27686_11_gram522_run0 := by decide +kernel

private theorem box27686_11_gram522_run : box27686_11_gram521_left.bind (run row27686Orientation.signs 21 0xa981a971a941973181909180981091749783984084a58573807387a187a3a341849354a1a47143717031) = box27686_11_gram522_run0 :=
  box27686_11_gram522_run0_eq

def box27686_11_gram522 : Tree 12 := .close 21 0xa981a971a941973181909180981091749783984084a58573807387a187a3a341849354a1a47143717031
private theorem box27686_11_gram522_checked : box27686_11_gram522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram521_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram522_run (by decide +kernel)

private def box27686_11_gram523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram521_right.bind (run row27686Orientation.signs 23 0x809197319174978398109174978398408493984098308473807387a187a3a3414031849375a1a471a37143717031))).map Grid.toRows)
private def box27686_11_gram523_run0 : Option (Grid 12) := box27686_11_gram523_run0Rows.map Grid.ofRows
private theorem box27686_11_gram523_run0_eq : (box27686_11_gram521_right.bind (run row27686Orientation.signs 23 0x809197319174978398109174978398408493984098308473807387a187a3a3414031849375a1a471a37143717031)) = box27686_11_gram523_run0 := by decide +kernel

private theorem box27686_11_gram523_run : box27686_11_gram521_right.bind (run row27686Orientation.signs 23 0x809197319174978398109174978398408493984098308473807387a187a3a3414031849375a1a471a37143717031) = box27686_11_gram523_run0 :=
  box27686_11_gram523_run0_eq

private def box27686_11_gram523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram523_run0 0 0 3 7 (25887384663013) false).map Grid.toRows)
private def box27686_11_gram523_left : Option (Grid 12) := box27686_11_gram523_leftRows.map Grid.ofRows
private theorem box27686_11_gram523_left_eq : splitChild? row27686Orientation.signs box27686_11_gram523_run0 0 0 3 7 (25887384663013) false = box27686_11_gram523_left := by decide +kernel

private def box27686_11_gram523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram523_run0 0 0 3 7 (25887384663013) true).map Grid.toRows)
private def box27686_11_gram523_right : Option (Grid 12) := box27686_11_gram523_rightRows.map Grid.ofRows
private theorem box27686_11_gram523_right_eq : splitChild? row27686Orientation.signs box27686_11_gram523_run0 0 0 3 7 (25887384663013) true = box27686_11_gram523_right := by decide +kernel

private def box27686_11_gram524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram523_left.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b75375a1b78153718741849081903270b398b198b794719470949174b19381939783908398739173807387a1809184719731b398917484939783987381737031))).map Grid.toRows)
private def box27686_11_gram524_run0 : Option (Grid 12) := box27686_11_gram524_run0Rows.map Grid.ofRows
private theorem box27686_11_gram524_run0_eq : (box27686_11_gram523_left.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b75375a1b78153718741849081903270b398b198b794719470949174b19381939783908398739173807387a1809184719731b398917484939783987381737031)) = box27686_11_gram524_run0 := by decide +kernel

private def box27686_11_gram524_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram524_run0.bind (run row27686Orientation.signs 4 0x52b6b573b2735273))).map Grid.toRows)
private def box27686_11_gram524_run32 : Option (Grid 12) := box27686_11_gram524_run32Rows.map Grid.ofRows
private theorem box27686_11_gram524_run32_eq : (box27686_11_gram524_run0.bind (run row27686Orientation.signs 4 0x52b6b573b2735273)) = box27686_11_gram524_run32 := by decide +kernel

private theorem box27686_11_gram524_run : box27686_11_gram523_left.bind (run row27686Orientation.signs 36 0x52b6b573b2735273b75375a1b78153718741849081903270b398b198b794719470949174b19381939783908398739173807387a1809184719731b398917484939783987381737031) = box27686_11_gram524_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x52b6b573b2735273b75375a1b78153718741849081903270b398b198b794719470949174b19381939783908398739173807387a1809184719731b398917484939783987381737031 box27686_11_gram524_run0_eq (box27686_11_gram524_run32_eq)

def box27686_11_gram524 : Tree 12 := .close 36 0x52b6b573b2735273b75375a1b78153718741849081903270b398b198b794719470949174b19381939783908398739173807387a1809184719731b398917484939783987381737031
private theorem box27686_11_gram524_checked : box27686_11_gram524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram523_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram524_run (by decide +kernel)

private def box27686_11_gram525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram523_right.bind (run row27686Orientation.signs 23 0x93a8a398a9749783987387a1a981a481a97184718741973184909174819397839083987391738073a37197317031))).map Grid.toRows)
private def box27686_11_gram525_run0 : Option (Grid 12) := box27686_11_gram525_run0Rows.map Grid.ofRows
private theorem box27686_11_gram525_run0_eq : (box27686_11_gram523_right.bind (run row27686Orientation.signs 23 0x93a8a398a9749783987387a1a981a481a97184718741973184909174819397839083987391738073a37197317031)) = box27686_11_gram525_run0 := by decide +kernel

private theorem box27686_11_gram525_run : box27686_11_gram523_right.bind (run row27686Orientation.signs 23 0x93a8a398a9749783987387a1a981a481a97184718741973184909174819397839083987391738073a37197317031) = box27686_11_gram525_run0 :=
  box27686_11_gram525_run0_eq

def box27686_11_gram525 : Tree 12 := .close 23 0x93a8a398a9749783987387a1a981a481a97184718741973184909174819397839083987391738073a37197317031
private theorem box27686_11_gram525_checked : box27686_11_gram525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram523_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram525_run (by decide +kernel)

def box27686_11_gram523 : Tree 12 := .split 23 0x809197319174978398109174978398408493984098308473807387a187a3a3414031849375a1a471a37143717031 3 7 (25887384663013) box27686_11_gram524 box27686_11_gram525
private theorem box27686_11_gram523_checked : box27686_11_gram523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram521_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram523_run box27686_11_gram523_left_eq box27686_11_gram523_right_eq box27686_11_gram524_checked box27686_11_gram525_checked

def box27686_11_gram521 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-89453929917239) box27686_11_gram522 box27686_11_gram523
private theorem box27686_11_gram521_checked : box27686_11_gram521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram517_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram521_run box27686_11_gram521_left_eq box27686_11_gram521_right_eq box27686_11_gram522_checked box27686_11_gram523_checked

def box27686_11_gram517 : Tree 12 := .split 0 0x0 1 10 (89453929917238) box27686_11_gram518 box27686_11_gram521
private theorem box27686_11_gram517_checked : box27686_11_gram517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram516_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram517_run box27686_11_gram517_left_eq box27686_11_gram517_right_eq box27686_11_gram518_checked box27686_11_gram521_checked

private theorem box27686_11_gram526_run : box27686_11_gram516_right.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram516_right :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram516_right

private def box27686_11_gram526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram516_right 0 0 1 10 (89453929917238) false).map Grid.toRows)
private def box27686_11_gram526_left : Option (Grid 12) := box27686_11_gram526_leftRows.map Grid.ofRows
private theorem box27686_11_gram526_left_eq : splitChild? row27686Orientation.signs box27686_11_gram516_right 0 0 1 10 (89453929917238) false = box27686_11_gram526_left := by decide +kernel

private def box27686_11_gram526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram516_right 0 0 1 10 (89453929917238) true).map Grid.toRows)
private def box27686_11_gram526_right : Option (Grid 12) := box27686_11_gram526_rightRows.map Grid.ofRows
private theorem box27686_11_gram526_right_eq : splitChild? row27686Orientation.signs box27686_11_gram516_right 0 0 1 10 (89453929917238) true = box27686_11_gram526_right := by decide +kernel

private theorem box27686_11_gram527_run : box27686_11_gram526_left.bind (run row27686Orientation.signs 0 0x0) = box27686_11_gram526_left :=
  run_from_zero row27686Orientation.signs 0 box27686_11_gram526_left

private def box27686_11_gram527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram526_left 0 0 1 7 (-89453929917239) false).map Grid.toRows)
private def box27686_11_gram527_left : Option (Grid 12) := box27686_11_gram527_leftRows.map Grid.ofRows
private theorem box27686_11_gram527_left_eq : splitChild? row27686Orientation.signs box27686_11_gram526_left 0 0 1 7 (-89453929917239) false = box27686_11_gram527_left := by decide +kernel

private def box27686_11_gram527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram526_left 0 0 1 7 (-89453929917239) true).map Grid.toRows)
private def box27686_11_gram527_right : Option (Grid 12) := box27686_11_gram527_rightRows.map Grid.ofRows
private theorem box27686_11_gram527_right_eq : splitChild? row27686Orientation.signs box27686_11_gram526_left 0 0 1 7 (-89453929917239) true = box27686_11_gram527_right := by decide +kernel

private def box27686_11_gram528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram527_left.bind (run row27686Orientation.signs 17 0x981091749783807387a19871974087a3a3414031437143519741917354a1a4717031))).map Grid.toRows)
private def box27686_11_gram528_run0 : Option (Grid 12) := box27686_11_gram528_run0Rows.map Grid.ofRows
private theorem box27686_11_gram528_run0_eq : (box27686_11_gram527_left.bind (run row27686Orientation.signs 17 0x981091749783807387a19871974087a3a3414031437143519741917354a1a4717031)) = box27686_11_gram528_run0 := by decide +kernel

private theorem box27686_11_gram528_run : box27686_11_gram527_left.bind (run row27686Orientation.signs 17 0x981091749783807387a19871974087a3a3414031437143519741917354a1a4717031) = box27686_11_gram528_run0 :=
  box27686_11_gram528_run0_eq

def box27686_11_gram528 : Tree 12 := .close 17 0x981091749783807387a19871974087a3a3414031437143519741917354a1a4717031
private theorem box27686_11_gram528_checked : box27686_11_gram528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram527_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram528_run (by decide +kernel)

private def box27686_11_gram529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram527_right.bind (run row27686Orientation.signs 12 0x981091749783984084a7807387a187a3a4718471a3717031))).map Grid.toRows)
private def box27686_11_gram529_run0 : Option (Grid 12) := box27686_11_gram529_run0Rows.map Grid.ofRows
private theorem box27686_11_gram529_run0_eq : (box27686_11_gram527_right.bind (run row27686Orientation.signs 12 0x981091749783984084a7807387a187a3a4718471a3717031)) = box27686_11_gram529_run0 := by decide +kernel

private theorem box27686_11_gram529_run : box27686_11_gram527_right.bind (run row27686Orientation.signs 12 0x981091749783984084a7807387a187a3a4718471a3717031) = box27686_11_gram529_run0 :=
  box27686_11_gram529_run0_eq

def box27686_11_gram529 : Tree 12 := .close 12 0x981091749783984084a7807387a187a3a4718471a3717031
private theorem box27686_11_gram529_checked : box27686_11_gram529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram527_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram529_run (by decide +kernel)

def box27686_11_gram527 : Tree 12 := .split 0 0x0 1 7 (-89453929917239) box27686_11_gram528 box27686_11_gram529
private theorem box27686_11_gram527_checked : box27686_11_gram527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram526_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram527_run box27686_11_gram527_left_eq box27686_11_gram527_right_eq box27686_11_gram528_checked box27686_11_gram529_checked

private def box27686_11_gram530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram526_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_11_gram530_run0 : Option (Grid 12) := box27686_11_gram530_run0Rows.map Grid.ofRows
private theorem box27686_11_gram530_run0_eq : (box27686_11_gram526_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_11_gram530_run0 := by decide +kernel

private theorem box27686_11_gram530_run : box27686_11_gram526_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_11_gram530_run0 :=
  box27686_11_gram530_run0_eq

private def box27686_11_gram530_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram530_run0 0 0 1 7 (-89453929917239) false).map Grid.toRows)
private def box27686_11_gram530_left : Option (Grid 12) := box27686_11_gram530_leftRows.map Grid.ofRows
private theorem box27686_11_gram530_left_eq : splitChild? row27686Orientation.signs box27686_11_gram530_run0 0 0 1 7 (-89453929917239) false = box27686_11_gram530_left := by decide +kernel

private def box27686_11_gram530_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_11_gram530_run0 0 0 1 7 (-89453929917239) true).map Grid.toRows)
private def box27686_11_gram530_right : Option (Grid 12) := box27686_11_gram530_rightRows.map Grid.ofRows
private theorem box27686_11_gram530_right_eq : splitChild? row27686Orientation.signs box27686_11_gram530_run0 0 0 1 7 (-89453929917239) true = box27686_11_gram530_right := by decide +kernel

private def box27686_11_gram531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram530_left.bind (run row27686Orientation.signs 19 0x817484a084908493807387a19871974084a787a3a0519741a341504140319173a47143717031))).map Grid.toRows)
private def box27686_11_gram531_run0 : Option (Grid 12) := box27686_11_gram531_run0Rows.map Grid.ofRows
private theorem box27686_11_gram531_run0_eq : (box27686_11_gram530_left.bind (run row27686Orientation.signs 19 0x817484a084908493807387a19871974084a787a3a0519741a341504140319173a47143717031)) = box27686_11_gram531_run0 := by decide +kernel

private theorem box27686_11_gram531_run : box27686_11_gram530_left.bind (run row27686Orientation.signs 19 0x817484a084908493807387a19871974084a787a3a0519741a341504140319173a47143717031) = box27686_11_gram531_run0 :=
  box27686_11_gram531_run0_eq

def box27686_11_gram531 : Tree 12 := .close 19 0x817484a084908493807387a19871974084a787a3a0519741a341504140319173a47143717031
private theorem box27686_11_gram531_checked : box27686_11_gram531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram530_left = true :=
  Tree.checkToFrom_close_eq box27686_11_gram531_run (by decide +kernel)

private def box27686_11_gram532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram530_right.bind (run row27686Orientation.signs 32 0x817487a1849081939173807387a180919031819098109174978387418490918098109174978384a098408473807387a187a3a073a051a3415041403184934371437575a1a4717031))).map Grid.toRows)
private def box27686_11_gram532_run0 : Option (Grid 12) := box27686_11_gram532_run0Rows.map Grid.ofRows
private theorem box27686_11_gram532_run0_eq : (box27686_11_gram530_right.bind (run row27686Orientation.signs 32 0x817487a1849081939173807387a180919031819098109174978387418490918098109174978384a098408473807387a187a3a073a051a3415041403184934371437575a1a4717031)) = box27686_11_gram532_run0 := by decide +kernel

private def box27686_11_gram532_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_11_gram532_run0.bind (run row27686Orientation.signs 4 0x817487a184908193))).map Grid.toRows)
private def box27686_11_gram532_run32 : Option (Grid 12) := box27686_11_gram532_run32Rows.map Grid.ofRows
private theorem box27686_11_gram532_run32_eq : (box27686_11_gram532_run0.bind (run row27686Orientation.signs 4 0x817487a184908193)) = box27686_11_gram532_run32 := by decide +kernel

private theorem box27686_11_gram532_run : box27686_11_gram530_right.bind (run row27686Orientation.signs 36 0x817487a1849081939173807387a180919031819098109174978387418490918098109174978384a098408473807387a187a3a073a051a3415041403184934371437575a1a4717031) = box27686_11_gram532_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x817487a1849081939173807387a180919031819098109174978387418490918098109174978384a098408473807387a187a3a073a051a3415041403184934371437575a1a4717031 box27686_11_gram532_run0_eq (box27686_11_gram532_run32_eq)

def box27686_11_gram532 : Tree 12 := .close 36 0x817487a1849081939173807387a180919031819098109174978387418490918098109174978384a098408473807387a187a3a073a051a3415041403184934371437575a1a4717031
private theorem box27686_11_gram532_checked : box27686_11_gram532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram530_right = true :=
  Tree.checkToFrom_close_eq box27686_11_gram532_run (by decide +kernel)

def box27686_11_gram530 : Tree 12 := .split 3 0x435154a1a471 1 7 (-89453929917239) box27686_11_gram531 box27686_11_gram532
private theorem box27686_11_gram530_checked : box27686_11_gram530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram526_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram530_run box27686_11_gram530_left_eq box27686_11_gram530_right_eq box27686_11_gram531_checked box27686_11_gram532_checked

def box27686_11_gram526 : Tree 12 := .split 0 0x0 1 10 (89453929917238) box27686_11_gram527 box27686_11_gram530
private theorem box27686_11_gram526_checked : box27686_11_gram526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram516_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram526_run box27686_11_gram526_left_eq box27686_11_gram526_right_eq box27686_11_gram527_checked box27686_11_gram530_checked

def box27686_11_gram516 : Tree 12 := .split 0 0x0 3 7 (37895192257486) box27686_11_gram517 box27686_11_gram526
private theorem box27686_11_gram516_checked : box27686_11_gram516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram496_right = true :=
  Tree.checkToFrom_split_eq box27686_11_gram516_run box27686_11_gram516_left_eq box27686_11_gram516_right_eq box27686_11_gram517_checked box27686_11_gram526_checked

def box27686_11_gram496 : Tree 12 := .split 0 0x0 1 10 (66143816184664) box27686_11_gram497 box27686_11_gram516
theorem box27686_11_gram496_checked : box27686_11_gram496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_11_gram495_left = true :=
  Tree.checkToFrom_split_eq box27686_11_gram496_run box27686_11_gram496_left_eq box27686_11_gram496_right_eq box27686_11_gram497_checked box27686_11_gram516_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
