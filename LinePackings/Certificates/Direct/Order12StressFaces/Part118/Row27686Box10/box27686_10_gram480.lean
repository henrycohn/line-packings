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
private theorem box27686_10_gram480_run : box27686_10_gram479_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram479_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram479_left

private def box27686_10_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram479_left 0 0 1 10 (65692610834925) false).map Grid.toRows)
private def box27686_10_gram480_left : Option (Grid 12) := box27686_10_gram480_leftRows.map Grid.ofRows
private theorem box27686_10_gram480_left_eq : splitChild? row27686Orientation.signs box27686_10_gram479_left 0 0 1 10 (65692610834925) false = box27686_10_gram480_left := by decide +kernel

private def box27686_10_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram479_left 0 0 1 10 (65692610834925) true).map Grid.toRows)
private def box27686_10_gram480_right : Option (Grid 12) := box27686_10_gram480_rightRows.map Grid.ofRows
private theorem box27686_10_gram480_right_eq : splitChild? row27686Orientation.signs box27686_10_gram479_left 0 0 1 10 (65692610834925) true = box27686_10_gram480_right := by decide +kernel

private theorem box27686_10_gram481_run : box27686_10_gram480_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram480_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram480_left

private def box27686_10_gram481_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram480_left 0 0 3 7 (37516303597493) false).map Grid.toRows)
private def box27686_10_gram481_left : Option (Grid 12) := box27686_10_gram481_leftRows.map Grid.ofRows
private theorem box27686_10_gram481_left_eq : splitChild? row27686Orientation.signs box27686_10_gram480_left 0 0 3 7 (37516303597493) false = box27686_10_gram481_left := by decide +kernel

private def box27686_10_gram481_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram480_left 0 0 3 7 (37516303597493) true).map Grid.toRows)
private def box27686_10_gram481_right : Option (Grid 12) := box27686_10_gram481_rightRows.map Grid.ofRows
private theorem box27686_10_gram481_right_eq : splitChild? row27686Orientation.signs box27686_10_gram480_left 0 0 3 7 (37516303597493) true = box27686_10_gram481_right := by decide +kernel

private theorem box27686_10_gram482_run : box27686_10_gram481_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram481_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram481_left

private def box27686_10_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram481_left 0 0 1 7 (-89047139133546) false).map Grid.toRows)
private def box27686_10_gram482_left : Option (Grid 12) := box27686_10_gram482_leftRows.map Grid.ofRows
private theorem box27686_10_gram482_left_eq : splitChild? row27686Orientation.signs box27686_10_gram481_left 0 0 1 7 (-89047139133546) false = box27686_10_gram482_left := by decide +kernel

private def box27686_10_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram481_left 0 0 1 7 (-89047139133546) true).map Grid.toRows)
private def box27686_10_gram482_right : Option (Grid 12) := box27686_10_gram482_rightRows.map Grid.ofRows
private theorem box27686_10_gram482_right_eq : splitChild? row27686Orientation.signs box27686_10_gram481_left 0 0 1 7 (-89047139133546) true = box27686_10_gram482_right := by decide +kernel

private def box27686_10_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram482_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_10_gram483_run0 : Option (Grid 12) := box27686_10_gram483_run0Rows.map Grid.ofRows
private theorem box27686_10_gram483_run0_eq : (box27686_10_gram482_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_10_gram483_run0 := by decide +kernel

private theorem box27686_10_gram483_run : box27686_10_gram482_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_10_gram483_run0 :=
  box27686_10_gram483_run0_eq

private def box27686_10_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram483_run0 0 0 1 10 (42338082536305) false).map Grid.toRows)
private def box27686_10_gram483_left : Option (Grid 12) := box27686_10_gram483_leftRows.map Grid.ofRows
private theorem box27686_10_gram483_left_eq : splitChild? row27686Orientation.signs box27686_10_gram483_run0 0 0 1 10 (42338082536305) false = box27686_10_gram483_left := by decide +kernel

private def box27686_10_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram483_run0 0 0 1 10 (42338082536305) true).map Grid.toRows)
private def box27686_10_gram483_right : Option (Grid 12) := box27686_10_gram483_rightRows.map Grid.ofRows
private theorem box27686_10_gram483_right_eq : splitChild? row27686Orientation.signs box27686_10_gram483_run0 0 0 1 10 (42338082536305) true = box27686_10_gram483_right := by decide +kernel

private def box27686_10_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram483_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_10_gram484_run0 : Option (Grid 12) := box27686_10_gram484_run0Rows.map Grid.ofRows
private theorem box27686_10_gram484_run0_eq : (box27686_10_gram483_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471)) = box27686_10_gram484_run0 := by decide +kernel

private theorem box27686_10_gram484_run : box27686_10_gram483_left.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471) = box27686_10_gram484_run0 :=
  box27686_10_gram484_run0_eq

def box27686_10_gram484 : Tree 12 := .close 8 0x874184909840983084a7807387a1a471
private theorem box27686_10_gram484_checked : box27686_10_gram484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram483_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram484_run (by decide +kernel)

private def box27686_10_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram483_right.bind (run row27686Orientation.signs 14 0x874184909840983084a7807387a187a3a3414371437575a154a1a471))).map Grid.toRows)
private def box27686_10_gram485_run0 : Option (Grid 12) := box27686_10_gram485_run0Rows.map Grid.ofRows
private theorem box27686_10_gram485_run0_eq : (box27686_10_gram483_right.bind (run row27686Orientation.signs 14 0x874184909840983084a7807387a187a3a3414371437575a154a1a471)) = box27686_10_gram485_run0 := by decide +kernel

private theorem box27686_10_gram485_run : box27686_10_gram483_right.bind (run row27686Orientation.signs 14 0x874184909840983084a7807387a187a3a3414371437575a154a1a471) = box27686_10_gram485_run0 :=
  box27686_10_gram485_run0_eq

def box27686_10_gram485 : Tree 12 := .close 14 0x874184909840983084a7807387a187a3a3414371437575a154a1a471
private theorem box27686_10_gram485_checked : box27686_10_gram485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram483_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram485_run (by decide +kernel)

def box27686_10_gram483 : Tree 12 := .split 2 0x84717031 1 10 (42338082536305) box27686_10_gram484 box27686_10_gram485
private theorem box27686_10_gram483_checked : box27686_10_gram483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram482_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram483_run box27686_10_gram483_left_eq box27686_10_gram483_right_eq box27686_10_gram484_checked box27686_10_gram485_checked

private def box27686_10_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram482_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_10_gram486_run0 : Option (Grid 12) := box27686_10_gram486_run0Rows.map Grid.ofRows
private theorem box27686_10_gram486_run0_eq : (box27686_10_gram482_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_10_gram486_run0 := by decide +kernel

private theorem box27686_10_gram486_run : box27686_10_gram482_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_10_gram486_run0 :=
  box27686_10_gram486_run0_eq

private def box27686_10_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram486_run0 0 0 1 10 (42338082536305) false).map Grid.toRows)
private def box27686_10_gram486_left : Option (Grid 12) := box27686_10_gram486_leftRows.map Grid.ofRows
private theorem box27686_10_gram486_left_eq : splitChild? row27686Orientation.signs box27686_10_gram486_run0 0 0 1 10 (42338082536305) false = box27686_10_gram486_left := by decide +kernel

private def box27686_10_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram486_run0 0 0 1 10 (42338082536305) true).map Grid.toRows)
private def box27686_10_gram486_right : Option (Grid 12) := box27686_10_gram486_rightRows.map Grid.ofRows
private theorem box27686_10_gram486_right_eq : splitChild? row27686Orientation.signs box27686_10_gram486_run0 0 0 1 10 (42338082536305) true = box27686_10_gram486_right := by decide +kernel

private def box27686_10_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram486_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_10_gram487_run0 : Option (Grid 12) := box27686_10_gram487_run0Rows.map Grid.ofRows
private theorem box27686_10_gram487_run0_eq : (box27686_10_gram486_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_10_gram487_run0 := by decide +kernel

private theorem box27686_10_gram487_run : box27686_10_gram486_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_10_gram487_run0 :=
  box27686_10_gram487_run0_eq

def box27686_10_gram487 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_10_gram487_checked : box27686_10_gram487.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram486_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram487_run (by decide +kernel)

private def box27686_10_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram486_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471))).map Grid.toRows)
private def box27686_10_gram488_run0 : Option (Grid 12) := box27686_10_gram488_run0Rows.map Grid.ofRows
private theorem box27686_10_gram488_run0_eq : (box27686_10_gram486_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471)) = box27686_10_gram488_run0 := by decide +kernel

private theorem box27686_10_gram488_run : box27686_10_gram486_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471) = box27686_10_gram488_run0 :=
  box27686_10_gram488_run0_eq

def box27686_10_gram488 : Tree 12 := .close 7 0x81748490984084a7807387a1a471
private theorem box27686_10_gram488_checked : box27686_10_gram488.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram486_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram488_run (by decide +kernel)

def box27686_10_gram486 : Tree 12 := .split 2 0x84717031 1 10 (42338082536305) box27686_10_gram487 box27686_10_gram488
private theorem box27686_10_gram486_checked : box27686_10_gram486.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram482_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram486_run box27686_10_gram486_left_eq box27686_10_gram486_right_eq box27686_10_gram487_checked box27686_10_gram488_checked

def box27686_10_gram482 : Tree 12 := .split 0 0x0 1 7 (-89047139133546) box27686_10_gram483 box27686_10_gram486
private theorem box27686_10_gram482_checked : box27686_10_gram482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram481_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram482_run box27686_10_gram482_left_eq box27686_10_gram482_right_eq box27686_10_gram483_checked box27686_10_gram486_checked

private theorem box27686_10_gram489_run : box27686_10_gram481_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram481_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram481_right

private def box27686_10_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram481_right 0 0 1 7 (-89047139133546) false).map Grid.toRows)
private def box27686_10_gram489_left : Option (Grid 12) := box27686_10_gram489_leftRows.map Grid.ofRows
private theorem box27686_10_gram489_left_eq : splitChild? row27686Orientation.signs box27686_10_gram481_right 0 0 1 7 (-89047139133546) false = box27686_10_gram489_left := by decide +kernel

private def box27686_10_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram481_right 0 0 1 7 (-89047139133546) true).map Grid.toRows)
private def box27686_10_gram489_right : Option (Grid 12) := box27686_10_gram489_rightRows.map Grid.ofRows
private theorem box27686_10_gram489_right_eq : splitChild? row27686Orientation.signs box27686_10_gram481_right 0 0 1 7 (-89047139133546) true = box27686_10_gram489_right := by decide +kernel

private def box27686_10_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram489_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_10_gram490_run0 : Option (Grid 12) := box27686_10_gram490_run0Rows.map Grid.ofRows
private theorem box27686_10_gram490_run0_eq : (box27686_10_gram489_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_10_gram490_run0 := by decide +kernel

private theorem box27686_10_gram490_run : box27686_10_gram489_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_10_gram490_run0 :=
  box27686_10_gram490_run0_eq

private def box27686_10_gram490_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram490_run0 0 0 1 10 (42338082536305) false).map Grid.toRows)
private def box27686_10_gram490_left : Option (Grid 12) := box27686_10_gram490_leftRows.map Grid.ofRows
private theorem box27686_10_gram490_left_eq : splitChild? row27686Orientation.signs box27686_10_gram490_run0 0 0 1 10 (42338082536305) false = box27686_10_gram490_left := by decide +kernel

private def box27686_10_gram490_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram490_run0 0 0 1 10 (42338082536305) true).map Grid.toRows)
private def box27686_10_gram490_right : Option (Grid 12) := box27686_10_gram490_rightRows.map Grid.ofRows
private theorem box27686_10_gram490_right_eq : splitChild? row27686Orientation.signs box27686_10_gram490_run0 0 0 1 10 (42338082536305) true = box27686_10_gram490_right := by decide +kernel

private def box27686_10_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram490_left.bind (run row27686Orientation.signs 6 0x8490984084a7807387a1a471))).map Grid.toRows)
private def box27686_10_gram491_run0 : Option (Grid 12) := box27686_10_gram491_run0Rows.map Grid.ofRows
private theorem box27686_10_gram491_run0_eq : (box27686_10_gram490_left.bind (run row27686Orientation.signs 6 0x8490984084a7807387a1a471)) = box27686_10_gram491_run0 := by decide +kernel

private theorem box27686_10_gram491_run : box27686_10_gram490_left.bind (run row27686Orientation.signs 6 0x8490984084a7807387a1a471) = box27686_10_gram491_run0 :=
  box27686_10_gram491_run0_eq

def box27686_10_gram491 : Tree 12 := .close 6 0x8490984084a7807387a1a471
private theorem box27686_10_gram491_checked : box27686_10_gram491.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram490_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram491_run (by decide +kernel)

private def box27686_10_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram490_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_10_gram492_run0 : Option (Grid 12) := box27686_10_gram492_run0Rows.map Grid.ofRows
private theorem box27686_10_gram492_run0_eq : (box27686_10_gram490_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_10_gram492_run0 := by decide +kernel

private theorem box27686_10_gram492_run : box27686_10_gram490_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_10_gram492_run0 :=
  box27686_10_gram492_run0_eq

private def box27686_10_gram492_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram492_run0 0 0 3 7 (49537980528146) false).map Grid.toRows)
private def box27686_10_gram492_left : Option (Grid 12) := box27686_10_gram492_leftRows.map Grid.ofRows
private theorem box27686_10_gram492_left_eq : splitChild? row27686Orientation.signs box27686_10_gram492_run0 0 0 3 7 (49537980528146) false = box27686_10_gram492_left := by decide +kernel

private def box27686_10_gram492_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram492_run0 0 0 3 7 (49537980528146) true).map Grid.toRows)
private def box27686_10_gram492_right : Option (Grid 12) := box27686_10_gram492_rightRows.map Grid.ofRows
private theorem box27686_10_gram492_right_eq : splitChild? row27686Orientation.signs box27686_10_gram492_run0 0 0 3 7 (49537980528146) true = box27686_10_gram492_right := by decide +kernel

private def box27686_10_gram493_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram492_left.bind (run row27686Orientation.signs 12 0x84a084909830a073807387a1a341403187a3a37143717031))).map Grid.toRows)
private def box27686_10_gram493_run0 : Option (Grid 12) := box27686_10_gram493_run0Rows.map Grid.ofRows
private theorem box27686_10_gram493_run0_eq : (box27686_10_gram492_left.bind (run row27686Orientation.signs 12 0x84a084909830a073807387a1a341403187a3a37143717031)) = box27686_10_gram493_run0 := by decide +kernel

private theorem box27686_10_gram493_run : box27686_10_gram492_left.bind (run row27686Orientation.signs 12 0x84a084909830a073807387a1a341403187a3a37143717031) = box27686_10_gram493_run0 :=
  box27686_10_gram493_run0_eq

def box27686_10_gram493 : Tree 12 := .close 12 0x84a084909830a073807387a1a341403187a3a37143717031
private theorem box27686_10_gram493_checked : box27686_10_gram493.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram492_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram493_run (by decide +kernel)

private def box27686_10_gram494_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram492_right.bind (run row27686Orientation.signs 13 0x84908470981084a7807387a1403187a384939143a37143717031))).map Grid.toRows)
private def box27686_10_gram494_run0 : Option (Grid 12) := box27686_10_gram494_run0Rows.map Grid.ofRows
private theorem box27686_10_gram494_run0_eq : (box27686_10_gram492_right.bind (run row27686Orientation.signs 13 0x84908470981084a7807387a1403187a384939143a37143717031)) = box27686_10_gram494_run0 := by decide +kernel

private theorem box27686_10_gram494_run : box27686_10_gram492_right.bind (run row27686Orientation.signs 13 0x84908470981084a7807387a1403187a384939143a37143717031) = box27686_10_gram494_run0 :=
  box27686_10_gram494_run0_eq

def box27686_10_gram494 : Tree 12 := .close 13 0x84908470981084a7807387a1403187a384939143a37143717031
private theorem box27686_10_gram494_checked : box27686_10_gram494.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram492_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram494_run (by decide +kernel)

def box27686_10_gram492 : Tree 12 := .split 3 0x435154a1a471 3 7 (49537980528146) box27686_10_gram493 box27686_10_gram494
private theorem box27686_10_gram492_checked : box27686_10_gram492.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram490_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram492_run box27686_10_gram492_left_eq box27686_10_gram492_right_eq box27686_10_gram493_checked box27686_10_gram494_checked

def box27686_10_gram490 : Tree 12 := .split 2 0x84717031 1 10 (42338082536305) box27686_10_gram491 box27686_10_gram492
private theorem box27686_10_gram490_checked : box27686_10_gram490.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram489_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram490_run box27686_10_gram490_left_eq box27686_10_gram490_right_eq box27686_10_gram491_checked box27686_10_gram492_checked

private def box27686_10_gram495_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram489_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_10_gram495_run0 : Option (Grid 12) := box27686_10_gram495_run0Rows.map Grid.ofRows
private theorem box27686_10_gram495_run0_eq : (box27686_10_gram489_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_10_gram495_run0 := by decide +kernel

private theorem box27686_10_gram495_run : box27686_10_gram489_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_10_gram495_run0 :=
  box27686_10_gram495_run0_eq

private def box27686_10_gram495_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram495_run0 0 0 1 10 (42338082536305) false).map Grid.toRows)
private def box27686_10_gram495_left : Option (Grid 12) := box27686_10_gram495_leftRows.map Grid.ofRows
private theorem box27686_10_gram495_left_eq : splitChild? row27686Orientation.signs box27686_10_gram495_run0 0 0 1 10 (42338082536305) false = box27686_10_gram495_left := by decide +kernel

private def box27686_10_gram495_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram495_run0 0 0 1 10 (42338082536305) true).map Grid.toRows)
private def box27686_10_gram495_right : Option (Grid 12) := box27686_10_gram495_rightRows.map Grid.ofRows
private theorem box27686_10_gram495_right_eq : splitChild? row27686Orientation.signs box27686_10_gram495_run0 0 0 1 10 (42338082536305) true = box27686_10_gram495_right := by decide +kernel

private def box27686_10_gram496_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram495_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_10_gram496_run0 : Option (Grid 12) := box27686_10_gram496_run0Rows.map Grid.ofRows
private theorem box27686_10_gram496_run0_eq : (box27686_10_gram495_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_10_gram496_run0 := by decide +kernel

private theorem box27686_10_gram496_run : box27686_10_gram495_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_10_gram496_run0 :=
  box27686_10_gram496_run0_eq

def box27686_10_gram496 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_10_gram496_checked : box27686_10_gram496.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram495_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram496_run (by decide +kernel)

private def box27686_10_gram497_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram495_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_10_gram497_run0 : Option (Grid 12) := box27686_10_gram497_run0Rows.map Grid.ofRows
private theorem box27686_10_gram497_run0_eq : (box27686_10_gram495_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_10_gram497_run0 := by decide +kernel

private theorem box27686_10_gram497_run : box27686_10_gram495_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_10_gram497_run0 :=
  box27686_10_gram497_run0_eq

def box27686_10_gram497 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_10_gram497_checked : box27686_10_gram497.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram495_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram497_run (by decide +kernel)

def box27686_10_gram495 : Tree 12 := .split 2 0x84717031 1 10 (42338082536305) box27686_10_gram496 box27686_10_gram497
private theorem box27686_10_gram495_checked : box27686_10_gram495.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram489_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram495_run box27686_10_gram495_left_eq box27686_10_gram495_right_eq box27686_10_gram496_checked box27686_10_gram497_checked

def box27686_10_gram489 : Tree 12 := .split 0 0x0 1 7 (-89047139133546) box27686_10_gram490 box27686_10_gram495
private theorem box27686_10_gram489_checked : box27686_10_gram489.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram481_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram489_run box27686_10_gram489_left_eq box27686_10_gram489_right_eq box27686_10_gram490_checked box27686_10_gram495_checked

def box27686_10_gram481 : Tree 12 := .split 0 0x0 3 7 (37516303597493) box27686_10_gram482 box27686_10_gram489
private theorem box27686_10_gram481_checked : box27686_10_gram481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram480_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram481_run box27686_10_gram481_left_eq box27686_10_gram481_right_eq box27686_10_gram482_checked box27686_10_gram489_checked

private theorem box27686_10_gram498_run : box27686_10_gram480_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram480_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram480_right

private def box27686_10_gram498_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram480_right 0 0 3 7 (37516303597493) false).map Grid.toRows)
private def box27686_10_gram498_left : Option (Grid 12) := box27686_10_gram498_leftRows.map Grid.ofRows
private theorem box27686_10_gram498_left_eq : splitChild? row27686Orientation.signs box27686_10_gram480_right 0 0 3 7 (37516303597493) false = box27686_10_gram498_left := by decide +kernel

private def box27686_10_gram498_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram480_right 0 0 3 7 (37516303597493) true).map Grid.toRows)
private def box27686_10_gram498_right : Option (Grid 12) := box27686_10_gram498_rightRows.map Grid.ofRows
private theorem box27686_10_gram498_right_eq : splitChild? row27686Orientation.signs box27686_10_gram480_right 0 0 3 7 (37516303597493) true = box27686_10_gram498_right := by decide +kernel

private theorem box27686_10_gram499_run : box27686_10_gram498_left.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram498_left :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram498_left

private def box27686_10_gram499_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram498_left 0 0 1 7 (-89047139133546) false).map Grid.toRows)
private def box27686_10_gram499_left : Option (Grid 12) := box27686_10_gram499_leftRows.map Grid.ofRows
private theorem box27686_10_gram499_left_eq : splitChild? row27686Orientation.signs box27686_10_gram498_left 0 0 1 7 (-89047139133546) false = box27686_10_gram499_left := by decide +kernel

private def box27686_10_gram499_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram498_left 0 0 1 7 (-89047139133546) true).map Grid.toRows)
private def box27686_10_gram499_right : Option (Grid 12) := box27686_10_gram499_rightRows.map Grid.ofRows
private theorem box27686_10_gram499_right_eq : splitChild? row27686Orientation.signs box27686_10_gram498_left 0 0 1 7 (-89047139133546) true = box27686_10_gram499_right := by decide +kernel

private def box27686_10_gram500_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram499_left.bind (run row27686Orientation.signs 6 0x849343714351547175a17031))).map Grid.toRows)
private def box27686_10_gram500_run0 : Option (Grid 12) := box27686_10_gram500_run0Rows.map Grid.ofRows
private theorem box27686_10_gram500_run0_eq : (box27686_10_gram499_left.bind (run row27686Orientation.signs 6 0x849343714351547175a17031)) = box27686_10_gram500_run0 := by decide +kernel

private theorem box27686_10_gram500_run : box27686_10_gram499_left.bind (run row27686Orientation.signs 6 0x849343714351547175a17031) = box27686_10_gram500_run0 :=
  box27686_10_gram500_run0_eq

private def box27686_10_gram500_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram500_run0 0 0 1 10 (89047139133544) false).map Grid.toRows)
private def box27686_10_gram500_left : Option (Grid 12) := box27686_10_gram500_leftRows.map Grid.ofRows
private theorem box27686_10_gram500_left_eq : splitChild? row27686Orientation.signs box27686_10_gram500_run0 0 0 1 10 (89047139133544) false = box27686_10_gram500_left := by decide +kernel

private def box27686_10_gram500_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram500_run0 0 0 1 10 (89047139133544) true).map Grid.toRows)
private def box27686_10_gram500_right : Option (Grid 12) := box27686_10_gram500_rightRows.map Grid.ofRows
private theorem box27686_10_gram500_right_eq : splitChild? row27686Orientation.signs box27686_10_gram500_run0 0 0 1 10 (89047139133544) true = box27686_10_gram500_right := by decide +kernel

private def box27686_10_gram501_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram500_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a471a371))).map Grid.toRows)
private def box27686_10_gram501_run0 : Option (Grid 12) := box27686_10_gram501_run0Rows.map Grid.ofRows
private theorem box27686_10_gram501_run0_eq : (box27686_10_gram500_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a471a371)) = box27686_10_gram501_run0 := by decide +kernel

private theorem box27686_10_gram501_run : box27686_10_gram500_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a471a371) = box27686_10_gram501_run0 :=
  box27686_10_gram501_run0_eq

def box27686_10_gram501 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a471a371
private theorem box27686_10_gram501_checked : box27686_10_gram501.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram500_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram501_run (by decide +kernel)

private def box27686_10_gram502_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram500_right.bind (run row27686Orientation.signs 22 0xa87187418490819098107194809491748493978384719180984084a58573807387a187a3a34175a154a1a471))).map Grid.toRows)
private def box27686_10_gram502_run0 : Option (Grid 12) := box27686_10_gram502_run0Rows.map Grid.ofRows
private theorem box27686_10_gram502_run0_eq : (box27686_10_gram500_right.bind (run row27686Orientation.signs 22 0xa87187418490819098107194809491748493978384719180984084a58573807387a187a3a34175a154a1a471)) = box27686_10_gram502_run0 := by decide +kernel

private theorem box27686_10_gram502_run : box27686_10_gram500_right.bind (run row27686Orientation.signs 22 0xa87187418490819098107194809491748493978384719180984084a58573807387a187a3a34175a154a1a471) = box27686_10_gram502_run0 :=
  box27686_10_gram502_run0_eq

def box27686_10_gram502 : Tree 12 := .close 22 0xa87187418490819098107194809491748493978384719180984084a58573807387a187a3a34175a154a1a471
private theorem box27686_10_gram502_checked : box27686_10_gram502.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram500_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram502_run (by decide +kernel)

def box27686_10_gram500 : Tree 12 := .split 6 0x849343714351547175a17031 1 10 (89047139133544) box27686_10_gram501 box27686_10_gram502
private theorem box27686_10_gram500_checked : box27686_10_gram500.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram499_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram500_run box27686_10_gram500_left_eq box27686_10_gram500_right_eq box27686_10_gram501_checked box27686_10_gram502_checked

private def box27686_10_gram503_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram499_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_10_gram503_run0 : Option (Grid 12) := box27686_10_gram503_run0Rows.map Grid.ofRows
private theorem box27686_10_gram503_run0_eq : (box27686_10_gram499_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_10_gram503_run0 := by decide +kernel

private theorem box27686_10_gram503_run : box27686_10_gram499_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_10_gram503_run0 :=
  box27686_10_gram503_run0_eq

private def box27686_10_gram503_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram503_run0 0 0 1 10 (89047139133544) false).map Grid.toRows)
private def box27686_10_gram503_left : Option (Grid 12) := box27686_10_gram503_leftRows.map Grid.ofRows
private theorem box27686_10_gram503_left_eq : splitChild? row27686Orientation.signs box27686_10_gram503_run0 0 0 1 10 (89047139133544) false = box27686_10_gram503_left := by decide +kernel

private def box27686_10_gram503_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram503_run0 0 0 1 10 (89047139133544) true).map Grid.toRows)
private def box27686_10_gram503_right : Option (Grid 12) := box27686_10_gram503_rightRows.map Grid.ofRows
private theorem box27686_10_gram503_right_eq : splitChild? row27686Orientation.signs box27686_10_gram503_run0 0 0 1 10 (89047139133544) true = box27686_10_gram503_right := by decide +kernel

private def box27686_10_gram504_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram503_left.bind (run row27686Orientation.signs 22 0x98719731819071949174978387a197419180984084a784938173807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_10_gram504_run0 : Option (Grid 12) := box27686_10_gram504_run0Rows.map Grid.ofRows
private theorem box27686_10_gram504_run0_eq : (box27686_10_gram503_left.bind (run row27686Orientation.signs 22 0x98719731819071949174978387a197419180984084a784938173807387a14371437587a375a154a1a471a371)) = box27686_10_gram504_run0 := by decide +kernel

private theorem box27686_10_gram504_run : box27686_10_gram503_left.bind (run row27686Orientation.signs 22 0x98719731819071949174978387a197419180984084a784938173807387a14371437587a375a154a1a471a371) = box27686_10_gram504_run0 :=
  box27686_10_gram504_run0_eq

def box27686_10_gram504 : Tree 12 := .close 22 0x98719731819071949174978387a197419180984084a784938173807387a14371437587a375a154a1a471a371
private theorem box27686_10_gram504_checked : box27686_10_gram504.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram503_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram504_run (by decide +kernel)

private def box27686_10_gram505_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram503_right.bind (run row27686Orientation.signs 32 0x7194917497839173807387a180918130917497839173807387a18091917481939783917387a19810917497838173807387a18091874191749783817387a1874181738471874184939810917497839173981091749783984084939840983084938473807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_10_gram505_run0 : Option (Grid 12) := box27686_10_gram505_run0Rows.map Grid.ofRows
private theorem box27686_10_gram505_run0_eq : (box27686_10_gram503_right.bind (run row27686Orientation.signs 32 0x7194917497839173807387a180918130917497839173807387a18091917481939783917387a19810917497838173807387a18091874191749783817387a1874181738471874184939810917497839173981091749783984084939840983084938473807387a14371437587a375a154a1a471a371)) = box27686_10_gram505_run0 := by decide +kernel

private def box27686_10_gram505_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram505_run0.bind (run row27686Orientation.signs 26 0x7194917497839173807387a180918130917497839173807387a18091917481939783917387a19810917497838173807387a18091))).map Grid.toRows)
private def box27686_10_gram505_run32 : Option (Grid 12) := box27686_10_gram505_run32Rows.map Grid.ofRows
private theorem box27686_10_gram505_run32_eq : (box27686_10_gram505_run0.bind (run row27686Orientation.signs 26 0x7194917497839173807387a180918130917497839173807387a18091917481939783917387a19810917497838173807387a18091)) = box27686_10_gram505_run32 := by decide +kernel

private theorem box27686_10_gram505_run : box27686_10_gram503_right.bind (run row27686Orientation.signs 58 0x7194917497839173807387a180918130917497839173807387a18091917481939783917387a19810917497838173807387a18091874191749783817387a1874181738471874184939810917497839173981091749783984084939840983084938473807387a14371437587a375a154a1a471a371) = box27686_10_gram505_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x7194917497839173807387a180918130917497839173807387a18091917481939783917387a19810917497838173807387a18091874191749783817387a1874181738471874184939810917497839173981091749783984084939840983084938473807387a14371437587a375a154a1a471a371 box27686_10_gram505_run0_eq (box27686_10_gram505_run32_eq)

private def box27686_10_gram505_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram505_run32 0 0 3 7 (25494626666839) false).map Grid.toRows)
private def box27686_10_gram505_left : Option (Grid 12) := box27686_10_gram505_leftRows.map Grid.ofRows
private theorem box27686_10_gram505_left_eq : splitChild? row27686Orientation.signs box27686_10_gram505_run32 0 0 3 7 (25494626666839) false = box27686_10_gram505_left := by decide +kernel

private def box27686_10_gram505_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram505_run32 0 0 3 7 (25494626666839) true).map Grid.toRows)
private def box27686_10_gram505_right : Option (Grid 12) := box27686_10_gram505_rightRows.map Grid.ofRows
private theorem box27686_10_gram505_right_eq : splitChild? row27686Orientation.signs box27686_10_gram505_run32 0 0 3 7 (25494626666839) true = box27686_10_gram505_right := by decide +kernel

private def box27686_10_gram506_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram505_left.bind (run row27686Orientation.signs 5 0x91749783917387a18130))).map Grid.toRows)
private def box27686_10_gram506_run0 : Option (Grid 12) := box27686_10_gram506_run0Rows.map Grid.ofRows
private theorem box27686_10_gram506_run0_eq : (box27686_10_gram505_left.bind (run row27686Orientation.signs 5 0x91749783917387a18130)) = box27686_10_gram506_run0 := by decide +kernel

private theorem box27686_10_gram506_run : box27686_10_gram505_left.bind (run row27686Orientation.signs 5 0x91749783917387a18130) = box27686_10_gram506_run0 :=
  box27686_10_gram506_run0_eq

def box27686_10_gram506 : Tree 12 := .close 5 0x91749783917387a18130
private theorem box27686_10_gram506_checked : box27686_10_gram506.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram505_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram506_run (by decide +kernel)

private def box27686_10_gram507_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram505_right.bind (run row27686Orientation.signs 5 0x807387a1809170318130))).map Grid.toRows)
private def box27686_10_gram507_run0 : Option (Grid 12) := box27686_10_gram507_run0Rows.map Grid.ofRows
private theorem box27686_10_gram507_run0_eq : (box27686_10_gram505_right.bind (run row27686Orientation.signs 5 0x807387a1809170318130)) = box27686_10_gram507_run0 := by decide +kernel

private theorem box27686_10_gram507_run : box27686_10_gram505_right.bind (run row27686Orientation.signs 5 0x807387a1809170318130) = box27686_10_gram507_run0 :=
  box27686_10_gram507_run0_eq

def box27686_10_gram507 : Tree 12 := .close 5 0x807387a1809170318130
private theorem box27686_10_gram507_checked : box27686_10_gram507.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram505_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram507_run (by decide +kernel)

def box27686_10_gram505 : Tree 12 := .split 58 0x7194917497839173807387a180918130917497839173807387a18091917481939783917387a19810917497838173807387a18091874191749783817387a1874181738471874184939810917497839173981091749783984084939840983084938473807387a14371437587a375a154a1a471a371 3 7 (25494626666839) box27686_10_gram506 box27686_10_gram507
private theorem box27686_10_gram505_checked : box27686_10_gram505.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram503_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram505_run box27686_10_gram505_left_eq box27686_10_gram505_right_eq box27686_10_gram506_checked box27686_10_gram507_checked

def box27686_10_gram503 : Tree 12 := .split 1 0x7031 1 10 (89047139133544) box27686_10_gram504 box27686_10_gram505
private theorem box27686_10_gram503_checked : box27686_10_gram503.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram499_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram503_run box27686_10_gram503_left_eq box27686_10_gram503_right_eq box27686_10_gram504_checked box27686_10_gram505_checked

def box27686_10_gram499 : Tree 12 := .split 0 0x0 1 7 (-89047139133546) box27686_10_gram500 box27686_10_gram503
private theorem box27686_10_gram499_checked : box27686_10_gram499.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram498_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram499_run box27686_10_gram499_left_eq box27686_10_gram499_right_eq box27686_10_gram500_checked box27686_10_gram503_checked

private theorem box27686_10_gram508_run : box27686_10_gram498_right.bind (run row27686Orientation.signs 0 0x0) = box27686_10_gram498_right :=
  run_from_zero row27686Orientation.signs 0 box27686_10_gram498_right

private def box27686_10_gram508_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram498_right 0 0 1 7 (-89047139133546) false).map Grid.toRows)
private def box27686_10_gram508_left : Option (Grid 12) := box27686_10_gram508_leftRows.map Grid.ofRows
private theorem box27686_10_gram508_left_eq : splitChild? row27686Orientation.signs box27686_10_gram498_right 0 0 1 7 (-89047139133546) false = box27686_10_gram508_left := by decide +kernel

private def box27686_10_gram508_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram498_right 0 0 1 7 (-89047139133546) true).map Grid.toRows)
private def box27686_10_gram508_right : Option (Grid 12) := box27686_10_gram508_rightRows.map Grid.ofRows
private theorem box27686_10_gram508_right_eq : splitChild? row27686Orientation.signs box27686_10_gram498_right 0 0 1 7 (-89047139133546) true = box27686_10_gram508_right := by decide +kernel

private def box27686_10_gram509_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram508_left.bind (run row27686Orientation.signs 6 0x43714351547175a1a4717031))).map Grid.toRows)
private def box27686_10_gram509_run0 : Option (Grid 12) := box27686_10_gram509_run0Rows.map Grid.ofRows
private theorem box27686_10_gram509_run0_eq : (box27686_10_gram508_left.bind (run row27686Orientation.signs 6 0x43714351547175a1a4717031)) = box27686_10_gram509_run0 := by decide +kernel

private theorem box27686_10_gram509_run : box27686_10_gram508_left.bind (run row27686Orientation.signs 6 0x43714351547175a1a4717031) = box27686_10_gram509_run0 :=
  box27686_10_gram509_run0_eq

private def box27686_10_gram509_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram509_run0 0 0 1 10 (89047139133544) false).map Grid.toRows)
private def box27686_10_gram509_left : Option (Grid 12) := box27686_10_gram509_leftRows.map Grid.ofRows
private theorem box27686_10_gram509_left_eq : splitChild? row27686Orientation.signs box27686_10_gram509_run0 0 0 1 10 (89047139133544) false = box27686_10_gram509_left := by decide +kernel

private def box27686_10_gram509_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram509_run0 0 0 1 10 (89047139133544) true).map Grid.toRows)
private def box27686_10_gram509_right : Option (Grid 12) := box27686_10_gram509_rightRows.map Grid.ofRows
private theorem box27686_10_gram509_right_eq : splitChild? row27686Orientation.signs box27686_10_gram509_run0 0 0 1 10 (89047139133544) true = box27686_10_gram509_right := by decide +kernel

private def box27686_10_gram510_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram509_left.bind (run row27686Orientation.signs 9 0x87418490984084a78493807387a187a3a341))).map Grid.toRows)
private def box27686_10_gram510_run0 : Option (Grid 12) := box27686_10_gram510_run0Rows.map Grid.ofRows
private theorem box27686_10_gram510_run0_eq : (box27686_10_gram509_left.bind (run row27686Orientation.signs 9 0x87418490984084a78493807387a187a3a341)) = box27686_10_gram510_run0 := by decide +kernel

private theorem box27686_10_gram510_run : box27686_10_gram509_left.bind (run row27686Orientation.signs 9 0x87418490984084a78493807387a187a3a341) = box27686_10_gram510_run0 :=
  box27686_10_gram510_run0_eq

def box27686_10_gram510 : Tree 12 := .close 9 0x87418490984084a78493807387a187a3a341
private theorem box27686_10_gram510_checked : box27686_10_gram510.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram509_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram510_run (by decide +kernel)

private def box27686_10_gram511_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram509_right.bind (run row27686Orientation.signs 9 0x81748490983084a78493807387a187a3a341))).map Grid.toRows)
private def box27686_10_gram511_run0 : Option (Grid 12) := box27686_10_gram511_run0Rows.map Grid.ofRows
private theorem box27686_10_gram511_run0_eq : (box27686_10_gram509_right.bind (run row27686Orientation.signs 9 0x81748490983084a78493807387a187a3a341)) = box27686_10_gram511_run0 := by decide +kernel

private theorem box27686_10_gram511_run : box27686_10_gram509_right.bind (run row27686Orientation.signs 9 0x81748490983084a78493807387a187a3a341) = box27686_10_gram511_run0 :=
  box27686_10_gram511_run0_eq

def box27686_10_gram511 : Tree 12 := .close 9 0x81748490983084a78493807387a187a3a341
private theorem box27686_10_gram511_checked : box27686_10_gram511.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram509_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram511_run (by decide +kernel)

def box27686_10_gram509 : Tree 12 := .split 6 0x43714351547175a1a4717031 1 10 (89047139133544) box27686_10_gram510 box27686_10_gram511
private theorem box27686_10_gram509_checked : box27686_10_gram509.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram508_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram509_run box27686_10_gram509_left_eq box27686_10_gram509_right_eq box27686_10_gram510_checked box27686_10_gram511_checked

private def box27686_10_gram512_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram508_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_10_gram512_run0 : Option (Grid 12) := box27686_10_gram512_run0Rows.map Grid.ofRows
private theorem box27686_10_gram512_run0_eq : (box27686_10_gram508_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_10_gram512_run0 := by decide +kernel

private theorem box27686_10_gram512_run : box27686_10_gram508_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_10_gram512_run0 :=
  box27686_10_gram512_run0_eq

private def box27686_10_gram512_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram512_run0 0 0 1 10 (89047139133544) false).map Grid.toRows)
private def box27686_10_gram512_left : Option (Grid 12) := box27686_10_gram512_leftRows.map Grid.ofRows
private theorem box27686_10_gram512_left_eq : splitChild? row27686Orientation.signs box27686_10_gram512_run0 0 0 1 10 (89047139133544) false = box27686_10_gram512_left := by decide +kernel

private def box27686_10_gram512_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_10_gram512_run0 0 0 1 10 (89047139133544) true).map Grid.toRows)
private def box27686_10_gram512_right : Option (Grid 12) := box27686_10_gram512_rightRows.map Grid.ofRows
private theorem box27686_10_gram512_right_eq : splitChild? row27686Orientation.signs box27686_10_gram512_run0 0 0 1 10 (89047139133544) true = box27686_10_gram512_right := by decide +kernel

private def box27686_10_gram513_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram512_left.bind (run row27686Orientation.signs 17 0xa1848174847187418490984084938473807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_10_gram513_run0 : Option (Grid 12) := box27686_10_gram513_run0Rows.map Grid.ofRows
private theorem box27686_10_gram513_run0_eq : (box27686_10_gram512_left.bind (run row27686Orientation.signs 17 0xa1848174847187418490984084938473807387a14371437587a375a154a1a471a371)) = box27686_10_gram513_run0 := by decide +kernel

private theorem box27686_10_gram513_run : box27686_10_gram512_left.bind (run row27686Orientation.signs 17 0xa1848174847187418490984084938473807387a14371437587a375a154a1a471a371) = box27686_10_gram513_run0 :=
  box27686_10_gram513_run0_eq

def box27686_10_gram513 : Tree 12 := .close 17 0xa1848174847187418490984084938473807387a14371437587a375a154a1a471a371
private theorem box27686_10_gram513_checked : box27686_10_gram513.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram512_left = true :=
  Tree.checkToFrom_close_eq box27686_10_gram513_run (by decide +kernel)

private def box27686_10_gram514_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram512_right.bind (run row27686Orientation.signs 32 0x87a187418490981084a79174819397839173807387a18091a48184718741903184908190981084a7917497839173809187418490918098109174978384a0984084a7807387a187a3a073a051a3414031849343714375507375a154a1a471))).map Grid.toRows)
private def box27686_10_gram514_run0 : Option (Grid 12) := box27686_10_gram514_run0Rows.map Grid.ofRows
private theorem box27686_10_gram514_run0_eq : (box27686_10_gram512_right.bind (run row27686Orientation.signs 32 0x87a187418490981084a79174819397839173807387a18091a48184718741903184908190981084a7917497839173809187418490918098109174978384a0984084a7807387a187a3a073a051a3414031849343714375507375a154a1a471)) = box27686_10_gram514_run0 := by decide +kernel

private def box27686_10_gram514_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_10_gram514_run0.bind (run row27686Orientation.signs 15 0x87a187418490981084a79174819397839173807387a18091a48184718741))).map Grid.toRows)
private def box27686_10_gram514_run32 : Option (Grid 12) := box27686_10_gram514_run32Rows.map Grid.ofRows
private theorem box27686_10_gram514_run32_eq : (box27686_10_gram514_run0.bind (run row27686Orientation.signs 15 0x87a187418490981084a79174819397839173807387a18091a48184718741)) = box27686_10_gram514_run32 := by decide +kernel

private theorem box27686_10_gram514_run : box27686_10_gram512_right.bind (run row27686Orientation.signs 47 0x87a187418490981084a79174819397839173807387a18091a48184718741903184908190981084a7917497839173809187418490918098109174978384a0984084a7807387a187a3a073a051a3414031849343714375507375a154a1a471) = box27686_10_gram514_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x87a187418490981084a79174819397839173807387a18091a48184718741903184908190981084a7917497839173809187418490918098109174978384a0984084a7807387a187a3a073a051a3414031849343714375507375a154a1a471 box27686_10_gram514_run0_eq (box27686_10_gram514_run32_eq)

def box27686_10_gram514 : Tree 12 := .close 47 0x87a187418490981084a79174819397839173807387a18091a48184718741903184908190981084a7917497839173809187418490918098109174978384a0984084a7807387a187a3a073a051a3414031849343714375507375a154a1a471
private theorem box27686_10_gram514_checked : box27686_10_gram514.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram512_right = true :=
  Tree.checkToFrom_close_eq box27686_10_gram514_run (by decide +kernel)

def box27686_10_gram512 : Tree 12 := .split 1 0x7031 1 10 (89047139133544) box27686_10_gram513 box27686_10_gram514
private theorem box27686_10_gram512_checked : box27686_10_gram512.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram508_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram512_run box27686_10_gram512_left_eq box27686_10_gram512_right_eq box27686_10_gram513_checked box27686_10_gram514_checked

def box27686_10_gram508 : Tree 12 := .split 0 0x0 1 7 (-89047139133546) box27686_10_gram509 box27686_10_gram512
private theorem box27686_10_gram508_checked : box27686_10_gram508.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram498_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram508_run box27686_10_gram508_left_eq box27686_10_gram508_right_eq box27686_10_gram509_checked box27686_10_gram512_checked

def box27686_10_gram498 : Tree 12 := .split 0 0x0 3 7 (37516303597493) box27686_10_gram499 box27686_10_gram508
private theorem box27686_10_gram498_checked : box27686_10_gram498.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram480_right = true :=
  Tree.checkToFrom_split_eq box27686_10_gram498_run box27686_10_gram498_left_eq box27686_10_gram498_right_eq box27686_10_gram499_checked box27686_10_gram508_checked

def box27686_10_gram480 : Tree 12 := .split 0 0x0 1 10 (65692610834925) box27686_10_gram481 box27686_10_gram498
theorem box27686_10_gram480_checked : box27686_10_gram480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_10_gram479_left = true :=
  Tree.checkToFrom_split_eq box27686_10_gram480_run box27686_10_gram480_left_eq box27686_10_gram480_right_eq box27686_10_gram481_checked box27686_10_gram498_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
