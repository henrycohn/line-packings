module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box16.Bounds

/-! # Gram checks for row 27686 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_16_gram598_run : box27686_16_gram597_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram597_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram597_left

private def box27686_16_gram598_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram597_left 0 0 1 10 (68405297885429) false).map Grid.toRows)
private def box27686_16_gram598_left : Option (Grid 12) := box27686_16_gram598_leftRows.map Grid.ofRows
private theorem box27686_16_gram598_left_eq : splitChild? row27686Orientation.signs box27686_16_gram597_left 0 0 1 10 (68405297885429) false = box27686_16_gram598_left := by decide +kernel

private def box27686_16_gram598_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram597_left 0 0 1 10 (68405297885429) true).map Grid.toRows)
private def box27686_16_gram598_right : Option (Grid 12) := box27686_16_gram598_rightRows.map Grid.ofRows
private theorem box27686_16_gram598_right_eq : splitChild? row27686Orientation.signs box27686_16_gram597_left 0 0 1 10 (68405297885429) true = box27686_16_gram598_right := by decide +kernel

private theorem box27686_16_gram599_run : box27686_16_gram598_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram598_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram598_left

private def box27686_16_gram599_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram598_left 0 0 3 7 (39803604224388) false).map Grid.toRows)
private def box27686_16_gram599_left : Option (Grid 12) := box27686_16_gram599_leftRows.map Grid.ofRows
private theorem box27686_16_gram599_left_eq : splitChild? row27686Orientation.signs box27686_16_gram598_left 0 0 3 7 (39803604224388) false = box27686_16_gram599_left := by decide +kernel

private def box27686_16_gram599_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram598_left 0 0 3 7 (39803604224388) true).map Grid.toRows)
private def box27686_16_gram599_right : Option (Grid 12) := box27686_16_gram599_rightRows.map Grid.ofRows
private theorem box27686_16_gram599_right_eq : splitChild? row27686Orientation.signs box27686_16_gram598_left 0 0 3 7 (39803604224388) true = box27686_16_gram599_right := by decide +kernel

private theorem box27686_16_gram600_run : box27686_16_gram599_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram599_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram599_left

private def box27686_16_gram600_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram599_left 0 0 1 7 (-91492429629099) false).map Grid.toRows)
private def box27686_16_gram600_left : Option (Grid 12) := box27686_16_gram600_leftRows.map Grid.ofRows
private theorem box27686_16_gram600_left_eq : splitChild? row27686Orientation.signs box27686_16_gram599_left 0 0 1 7 (-91492429629099) false = box27686_16_gram600_left := by decide +kernel

private def box27686_16_gram600_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram599_left 0 0 1 7 (-91492429629099) true).map Grid.toRows)
private def box27686_16_gram600_right : Option (Grid 12) := box27686_16_gram600_rightRows.map Grid.ofRows
private theorem box27686_16_gram600_right_eq : splitChild? row27686Orientation.signs box27686_16_gram599_left 0 0 1 7 (-91492429629099) true = box27686_16_gram600_right := by decide +kernel

private def box27686_16_gram601_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram600_left.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
private def box27686_16_gram601_run0 : Option (Grid 12) := box27686_16_gram601_run0Rows.map Grid.ofRows
private theorem box27686_16_gram601_run0_eq : (box27686_16_gram600_left.bind (run row27686Orientation.signs 1 0x8471)) = box27686_16_gram601_run0 := by decide +kernel

private theorem box27686_16_gram601_run : box27686_16_gram600_left.bind (run row27686Orientation.signs 1 0x8471) = box27686_16_gram601_run0 :=
  box27686_16_gram601_run0_eq

private def box27686_16_gram601_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram601_run0 0 0 1 10 (45318166141760) false).map Grid.toRows)
private def box27686_16_gram601_left : Option (Grid 12) := box27686_16_gram601_leftRows.map Grid.ofRows
private theorem box27686_16_gram601_left_eq : splitChild? row27686Orientation.signs box27686_16_gram601_run0 0 0 1 10 (45318166141760) false = box27686_16_gram601_left := by decide +kernel

private def box27686_16_gram601_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram601_run0 0 0 1 10 (45318166141760) true).map Grid.toRows)
private def box27686_16_gram601_right : Option (Grid 12) := box27686_16_gram601_rightRows.map Grid.ofRows
private theorem box27686_16_gram601_right_eq : splitChild? row27686Orientation.signs box27686_16_gram601_run0 0 0 1 10 (45318166141760) true = box27686_16_gram601_right := by decide +kernel

private def box27686_16_gram602_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram601_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_16_gram602_run0 : Option (Grid 12) := box27686_16_gram602_run0Rows.map Grid.ofRows
private theorem box27686_16_gram602_run0_eq : (box27686_16_gram601_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_16_gram602_run0 := by decide +kernel

private theorem box27686_16_gram602_run : box27686_16_gram601_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_16_gram602_run0 :=
  box27686_16_gram602_run0_eq

private def box27686_16_gram602_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram602_run0 0 0 3 7 (27866141072741) false).map Grid.toRows)
private def box27686_16_gram602_left : Option (Grid 12) := box27686_16_gram602_leftRows.map Grid.ofRows
private theorem box27686_16_gram602_left_eq : splitChild? row27686Orientation.signs box27686_16_gram602_run0 0 0 3 7 (27866141072741) false = box27686_16_gram602_left := by decide +kernel

private def box27686_16_gram602_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram602_run0 0 0 3 7 (27866141072741) true).map Grid.toRows)
private def box27686_16_gram602_right : Option (Grid 12) := box27686_16_gram602_rightRows.map Grid.ofRows
private theorem box27686_16_gram602_right_eq : splitChild? row27686Orientation.signs box27686_16_gram602_run0 0 0 3 7 (27866141072741) true = box27686_16_gram602_right := by decide +kernel

private def box27686_16_gram603_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram602_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_16_gram603_run0 : Option (Grid 12) := box27686_16_gram603_run0Rows.map Grid.ofRows
private theorem box27686_16_gram603_run0_eq : (box27686_16_gram602_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031)) = box27686_16_gram603_run0 := by decide +kernel

private theorem box27686_16_gram603_run : box27686_16_gram602_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031) = box27686_16_gram603_run0 :=
  box27686_16_gram603_run0_eq

def box27686_16_gram603 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a3717031
private theorem box27686_16_gram603_checked : box27686_16_gram603.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram602_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram603_run (by decide +kernel)

private def box27686_16_gram604_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram602_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_16_gram604_run0 : Option (Grid 12) := box27686_16_gram604_run0Rows.map Grid.ofRows
private theorem box27686_16_gram604_run0_eq : (box27686_16_gram602_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_16_gram604_run0 := by decide +kernel

private theorem box27686_16_gram604_run : box27686_16_gram602_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_16_gram604_run0 :=
  box27686_16_gram604_run0_eq

def box27686_16_gram604 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_16_gram604_checked : box27686_16_gram604.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram602_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram604_run (by decide +kernel)

def box27686_16_gram602 : Tree 12 := .split 1 0xa471 3 7 (27866141072741) box27686_16_gram603 box27686_16_gram604
private theorem box27686_16_gram602_checked : box27686_16_gram602.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram601_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram602_run box27686_16_gram602_left_eq box27686_16_gram602_right_eq box27686_16_gram603_checked box27686_16_gram604_checked

private def box27686_16_gram605_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram601_right.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_16_gram605_run0 : Option (Grid 12) := box27686_16_gram605_run0Rows.map Grid.ofRows
private theorem box27686_16_gram605_run0_eq : (box27686_16_gram601_right.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_16_gram605_run0 := by decide +kernel

private theorem box27686_16_gram605_run : box27686_16_gram601_right.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_16_gram605_run0 :=
  box27686_16_gram605_run0_eq

private def box27686_16_gram605_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram605_run0 0 0 3 7 (27866141072741) false).map Grid.toRows)
private def box27686_16_gram605_left : Option (Grid 12) := box27686_16_gram605_leftRows.map Grid.ofRows
private theorem box27686_16_gram605_left_eq : splitChild? row27686Orientation.signs box27686_16_gram605_run0 0 0 3 7 (27866141072741) false = box27686_16_gram605_left := by decide +kernel

private def box27686_16_gram605_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram605_run0 0 0 3 7 (27866141072741) true).map Grid.toRows)
private def box27686_16_gram605_right : Option (Grid 12) := box27686_16_gram605_rightRows.map Grid.ofRows
private theorem box27686_16_gram605_right_eq : splitChild? row27686Orientation.signs box27686_16_gram605_run0 0 0 3 7 (27866141072741) true = box27686_16_gram605_right := by decide +kernel

private def box27686_16_gram606_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram605_left.bind (run row27686Orientation.signs 12 0x87418490984084a78493807387a14371437587a3a3717031))).map Grid.toRows)
private def box27686_16_gram606_run0 : Option (Grid 12) := box27686_16_gram606_run0Rows.map Grid.ofRows
private theorem box27686_16_gram606_run0_eq : (box27686_16_gram605_left.bind (run row27686Orientation.signs 12 0x87418490984084a78493807387a14371437587a3a3717031)) = box27686_16_gram606_run0 := by decide +kernel

private theorem box27686_16_gram606_run : box27686_16_gram605_left.bind (run row27686Orientation.signs 12 0x87418490984084a78493807387a14371437587a3a3717031) = box27686_16_gram606_run0 :=
  box27686_16_gram606_run0_eq

def box27686_16_gram606 : Tree 12 := .close 12 0x87418490984084a78493807387a14371437587a3a3717031
private theorem box27686_16_gram606_checked : box27686_16_gram606.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram605_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram606_run (by decide +kernel)

private def box27686_16_gram607_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram605_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_16_gram607_run0 : Option (Grid 12) := box27686_16_gram607_run0Rows.map Grid.ofRows
private theorem box27686_16_gram607_run0_eq : (box27686_16_gram605_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031)) = box27686_16_gram607_run0 := by decide +kernel

private theorem box27686_16_gram607_run : box27686_16_gram605_right.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031) = box27686_16_gram607_run0 :=
  box27686_16_gram607_run0_eq

def box27686_16_gram607 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a3717031
private theorem box27686_16_gram607_checked : box27686_16_gram607.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram605_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram607_run (by decide +kernel)

def box27686_16_gram605 : Tree 12 := .split 3 0x75a154a1a471 3 7 (27866141072741) box27686_16_gram606 box27686_16_gram607
private theorem box27686_16_gram605_checked : box27686_16_gram605.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram601_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram605_run box27686_16_gram605_left_eq box27686_16_gram605_right_eq box27686_16_gram606_checked box27686_16_gram607_checked

def box27686_16_gram601 : Tree 12 := .split 1 0x8471 1 10 (45318166141760) box27686_16_gram602 box27686_16_gram605
private theorem box27686_16_gram601_checked : box27686_16_gram601.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram600_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram601_run box27686_16_gram601_left_eq box27686_16_gram601_right_eq box27686_16_gram602_checked box27686_16_gram605_checked

private def box27686_16_gram608_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram600_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_16_gram608_run0 : Option (Grid 12) := box27686_16_gram608_run0Rows.map Grid.ofRows
private theorem box27686_16_gram608_run0_eq : (box27686_16_gram600_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_16_gram608_run0 := by decide +kernel

private theorem box27686_16_gram608_run : box27686_16_gram600_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_16_gram608_run0 :=
  box27686_16_gram608_run0_eq

private def box27686_16_gram608_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram608_run0 0 0 1 10 (45318166141760) false).map Grid.toRows)
private def box27686_16_gram608_left : Option (Grid 12) := box27686_16_gram608_leftRows.map Grid.ofRows
private theorem box27686_16_gram608_left_eq : splitChild? row27686Orientation.signs box27686_16_gram608_run0 0 0 1 10 (45318166141760) false = box27686_16_gram608_left := by decide +kernel

private def box27686_16_gram608_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram608_run0 0 0 1 10 (45318166141760) true).map Grid.toRows)
private def box27686_16_gram608_right : Option (Grid 12) := box27686_16_gram608_rightRows.map Grid.ofRows
private theorem box27686_16_gram608_right_eq : splitChild? row27686Orientation.signs box27686_16_gram608_run0 0 0 1 10 (45318166141760) true = box27686_16_gram608_right := by decide +kernel

private def box27686_16_gram609_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram608_left.bind (run row27686Orientation.signs 9 0x87a187418490984084a78173807387a1a471))).map Grid.toRows)
private def box27686_16_gram609_run0 : Option (Grid 12) := box27686_16_gram609_run0Rows.map Grid.ofRows
private theorem box27686_16_gram609_run0_eq : (box27686_16_gram608_left.bind (run row27686Orientation.signs 9 0x87a187418490984084a78173807387a1a471)) = box27686_16_gram609_run0 := by decide +kernel

private theorem box27686_16_gram609_run : box27686_16_gram608_left.bind (run row27686Orientation.signs 9 0x87a187418490984084a78173807387a1a471) = box27686_16_gram609_run0 :=
  box27686_16_gram609_run0_eq

def box27686_16_gram609 : Tree 12 := .close 9 0x87a187418490984084a78173807387a1a471
private theorem box27686_16_gram609_checked : box27686_16_gram609.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram608_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram609_run (by decide +kernel)

private def box27686_16_gram610_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram608_right.bind (run row27686Orientation.signs 10 0x9174978387a19180984084a78173807387a1a471))).map Grid.toRows)
private def box27686_16_gram610_run0 : Option (Grid 12) := box27686_16_gram610_run0Rows.map Grid.ofRows
private theorem box27686_16_gram610_run0_eq : (box27686_16_gram608_right.bind (run row27686Orientation.signs 10 0x9174978387a19180984084a78173807387a1a471)) = box27686_16_gram610_run0 := by decide +kernel

private theorem box27686_16_gram610_run : box27686_16_gram608_right.bind (run row27686Orientation.signs 10 0x9174978387a19180984084a78173807387a1a471) = box27686_16_gram610_run0 :=
  box27686_16_gram610_run0_eq

def box27686_16_gram610 : Tree 12 := .close 10 0x9174978387a19180984084a78173807387a1a471
private theorem box27686_16_gram610_checked : box27686_16_gram610.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram608_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram610_run (by decide +kernel)

def box27686_16_gram608 : Tree 12 := .split 2 0x84717031 1 10 (45318166141760) box27686_16_gram609 box27686_16_gram610
private theorem box27686_16_gram608_checked : box27686_16_gram608.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram600_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram608_run box27686_16_gram608_left_eq box27686_16_gram608_right_eq box27686_16_gram609_checked box27686_16_gram610_checked

def box27686_16_gram600 : Tree 12 := .split 0 0x0 1 7 (-91492429629099) box27686_16_gram601 box27686_16_gram608
private theorem box27686_16_gram600_checked : box27686_16_gram600.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram599_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram600_run box27686_16_gram600_left_eq box27686_16_gram600_right_eq box27686_16_gram601_checked box27686_16_gram608_checked

private theorem box27686_16_gram611_run : box27686_16_gram599_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram599_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram599_right

private def box27686_16_gram611_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram599_right 0 0 1 7 (-91492429629099) false).map Grid.toRows)
private def box27686_16_gram611_left : Option (Grid 12) := box27686_16_gram611_leftRows.map Grid.ofRows
private theorem box27686_16_gram611_left_eq : splitChild? row27686Orientation.signs box27686_16_gram599_right 0 0 1 7 (-91492429629099) false = box27686_16_gram611_left := by decide +kernel

private def box27686_16_gram611_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram599_right 0 0 1 7 (-91492429629099) true).map Grid.toRows)
private def box27686_16_gram611_right : Option (Grid 12) := box27686_16_gram611_rightRows.map Grid.ofRows
private theorem box27686_16_gram611_right_eq : splitChild? row27686Orientation.signs box27686_16_gram599_right 0 0 1 7 (-91492429629099) true = box27686_16_gram611_right := by decide +kernel

private def box27686_16_gram612_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram611_left.bind (run row27686Orientation.signs 3 0xa47184714371))).map Grid.toRows)
private def box27686_16_gram612_run0 : Option (Grid 12) := box27686_16_gram612_run0Rows.map Grid.ofRows
private theorem box27686_16_gram612_run0_eq : (box27686_16_gram611_left.bind (run row27686Orientation.signs 3 0xa47184714371)) = box27686_16_gram612_run0 := by decide +kernel

private theorem box27686_16_gram612_run : box27686_16_gram611_left.bind (run row27686Orientation.signs 3 0xa47184714371) = box27686_16_gram612_run0 :=
  box27686_16_gram612_run0_eq

private def box27686_16_gram612_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram612_run0 0 0 1 10 (45318166141760) false).map Grid.toRows)
private def box27686_16_gram612_left : Option (Grid 12) := box27686_16_gram612_leftRows.map Grid.ofRows
private theorem box27686_16_gram612_left_eq : splitChild? row27686Orientation.signs box27686_16_gram612_run0 0 0 1 10 (45318166141760) false = box27686_16_gram612_left := by decide +kernel

private def box27686_16_gram612_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram612_run0 0 0 1 10 (45318166141760) true).map Grid.toRows)
private def box27686_16_gram612_right : Option (Grid 12) := box27686_16_gram612_rightRows.map Grid.ofRows
private theorem box27686_16_gram612_right_eq : splitChild? row27686Orientation.signs box27686_16_gram612_run0 0 0 1 10 (45318166141760) true = box27686_16_gram612_right := by decide +kernel

private def box27686_16_gram613_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram612_left.bind (run row27686Orientation.signs 2 0xa471a341))).map Grid.toRows)
private def box27686_16_gram613_run0 : Option (Grid 12) := box27686_16_gram613_run0Rows.map Grid.ofRows
private theorem box27686_16_gram613_run0_eq : (box27686_16_gram612_left.bind (run row27686Orientation.signs 2 0xa471a341)) = box27686_16_gram613_run0 := by decide +kernel

private theorem box27686_16_gram613_run : box27686_16_gram612_left.bind (run row27686Orientation.signs 2 0xa471a341) = box27686_16_gram613_run0 :=
  box27686_16_gram613_run0_eq

private def box27686_16_gram613_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram613_run0 0 0 3 7 (51741067376034) false).map Grid.toRows)
private def box27686_16_gram613_left : Option (Grid 12) := box27686_16_gram613_leftRows.map Grid.ofRows
private theorem box27686_16_gram613_left_eq : splitChild? row27686Orientation.signs box27686_16_gram613_run0 0 0 3 7 (51741067376034) false = box27686_16_gram613_left := by decide +kernel

private def box27686_16_gram613_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram613_run0 0 0 3 7 (51741067376034) true).map Grid.toRows)
private def box27686_16_gram613_right : Option (Grid 12) := box27686_16_gram613_rightRows.map Grid.ofRows
private theorem box27686_16_gram613_right_eq : splitChild? row27686Orientation.signs box27686_16_gram613_run0 0 0 3 7 (51741067376034) true = box27686_16_gram613_right := by decide +kernel

private def box27686_16_gram614_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram613_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_16_gram614_run0 : Option (Grid 12) := box27686_16_gram614_run0Rows.map Grid.ofRows
private theorem box27686_16_gram614_run0_eq : (box27686_16_gram613_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_16_gram614_run0 := by decide +kernel

private theorem box27686_16_gram614_run : box27686_16_gram613_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_16_gram614_run0 :=
  box27686_16_gram614_run0_eq

def box27686_16_gram614 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_16_gram614_checked : box27686_16_gram614.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram613_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram614_run (by decide +kernel)

private def box27686_16_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram613_right.bind (run row27686Orientation.signs 9 0x8490984084a79083807387a187a3a3717031))).map Grid.toRows)
private def box27686_16_gram615_run0 : Option (Grid 12) := box27686_16_gram615_run0Rows.map Grid.ofRows
private theorem box27686_16_gram615_run0_eq : (box27686_16_gram613_right.bind (run row27686Orientation.signs 9 0x8490984084a79083807387a187a3a3717031)) = box27686_16_gram615_run0 := by decide +kernel

private theorem box27686_16_gram615_run : box27686_16_gram613_right.bind (run row27686Orientation.signs 9 0x8490984084a79083807387a187a3a3717031) = box27686_16_gram615_run0 :=
  box27686_16_gram615_run0_eq

def box27686_16_gram615 : Tree 12 := .close 9 0x8490984084a79083807387a187a3a3717031
private theorem box27686_16_gram615_checked : box27686_16_gram615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram613_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram615_run (by decide +kernel)

def box27686_16_gram613 : Tree 12 := .split 2 0xa471a341 3 7 (51741067376034) box27686_16_gram614 box27686_16_gram615
private theorem box27686_16_gram613_checked : box27686_16_gram613.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram612_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram613_run box27686_16_gram613_left_eq box27686_16_gram613_right_eq box27686_16_gram614_checked box27686_16_gram615_checked

private def box27686_16_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram612_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_16_gram616_run0 : Option (Grid 12) := box27686_16_gram616_run0Rows.map Grid.ofRows
private theorem box27686_16_gram616_run0_eq : (box27686_16_gram612_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_16_gram616_run0 := by decide +kernel

private theorem box27686_16_gram616_run : box27686_16_gram612_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_16_gram616_run0 :=
  box27686_16_gram616_run0_eq

private def box27686_16_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram616_run0 0 0 3 7 (51741067376034) false).map Grid.toRows)
private def box27686_16_gram616_left : Option (Grid 12) := box27686_16_gram616_leftRows.map Grid.ofRows
private theorem box27686_16_gram616_left_eq : splitChild? row27686Orientation.signs box27686_16_gram616_run0 0 0 3 7 (51741067376034) false = box27686_16_gram616_left := by decide +kernel

private def box27686_16_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram616_run0 0 0 3 7 (51741067376034) true).map Grid.toRows)
private def box27686_16_gram616_right : Option (Grid 12) := box27686_16_gram616_rightRows.map Grid.ofRows
private theorem box27686_16_gram616_right_eq : splitChild? row27686Orientation.signs box27686_16_gram616_run0 0 0 3 7 (51741067376034) true = box27686_16_gram616_right := by decide +kernel

private def box27686_16_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram616_left.bind (run row27686Orientation.signs 13 0x84a084909830a083a073807387a1a341403187a3a37143717031))).map Grid.toRows)
private def box27686_16_gram617_run0 : Option (Grid 12) := box27686_16_gram617_run0Rows.map Grid.ofRows
private theorem box27686_16_gram617_run0_eq : (box27686_16_gram616_left.bind (run row27686Orientation.signs 13 0x84a084909830a083a073807387a1a341403187a3a37143717031)) = box27686_16_gram617_run0 := by decide +kernel

private theorem box27686_16_gram617_run : box27686_16_gram616_left.bind (run row27686Orientation.signs 13 0x84a084909830a083a073807387a1a341403187a3a37143717031) = box27686_16_gram617_run0 :=
  box27686_16_gram617_run0_eq

def box27686_16_gram617 : Tree 12 := .close 13 0x84a084909830a083a073807387a1a341403187a3a37143717031
private theorem box27686_16_gram617_checked : box27686_16_gram617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram616_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram617_run (by decide +kernel)

private def box27686_16_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram616_right.bind (run row27686Orientation.signs 3 0x87a3a3717031))).map Grid.toRows)
private def box27686_16_gram618_run0 : Option (Grid 12) := box27686_16_gram618_run0Rows.map Grid.ofRows
private theorem box27686_16_gram618_run0_eq : (box27686_16_gram616_right.bind (run row27686Orientation.signs 3 0x87a3a3717031)) = box27686_16_gram618_run0 := by decide +kernel

private theorem box27686_16_gram618_run : box27686_16_gram616_right.bind (run row27686Orientation.signs 3 0x87a3a3717031) = box27686_16_gram618_run0 :=
  box27686_16_gram618_run0_eq

private def box27686_16_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram618_run0 0 0 1 10 (56861732013594) false).map Grid.toRows)
private def box27686_16_gram618_left : Option (Grid 12) := box27686_16_gram618_leftRows.map Grid.ofRows
private theorem box27686_16_gram618_left_eq : splitChild? row27686Orientation.signs box27686_16_gram618_run0 0 0 1 10 (56861732013594) false = box27686_16_gram618_left := by decide +kernel

private def box27686_16_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram618_run0 0 0 1 10 (56861732013594) true).map Grid.toRows)
private def box27686_16_gram618_right : Option (Grid 12) := box27686_16_gram618_rightRows.map Grid.ofRows
private theorem box27686_16_gram618_right_eq : splitChild? row27686Orientation.signs box27686_16_gram618_run0 0 0 1 10 (56861732013594) true = box27686_16_gram618_right := by decide +kernel

private def box27686_16_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram618_left.bind (run row27686Orientation.signs 6 0x8490984084a7807387a1a471))).map Grid.toRows)
private def box27686_16_gram619_run0 : Option (Grid 12) := box27686_16_gram619_run0Rows.map Grid.ofRows
private theorem box27686_16_gram619_run0_eq : (box27686_16_gram618_left.bind (run row27686Orientation.signs 6 0x8490984084a7807387a1a471)) = box27686_16_gram619_run0 := by decide +kernel

private theorem box27686_16_gram619_run : box27686_16_gram618_left.bind (run row27686Orientation.signs 6 0x8490984084a7807387a1a471) = box27686_16_gram619_run0 :=
  box27686_16_gram619_run0_eq

def box27686_16_gram619 : Tree 12 := .close 6 0x8490984084a7807387a1a471
private theorem box27686_16_gram619_checked : box27686_16_gram619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram618_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram619_run (by decide +kernel)

private def box27686_16_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram618_right.bind (run row27686Orientation.signs 5 0x874184909830807387a1))).map Grid.toRows)
private def box27686_16_gram620_run0 : Option (Grid 12) := box27686_16_gram620_run0Rows.map Grid.ofRows
private theorem box27686_16_gram620_run0_eq : (box27686_16_gram618_right.bind (run row27686Orientation.signs 5 0x874184909830807387a1)) = box27686_16_gram620_run0 := by decide +kernel

private theorem box27686_16_gram620_run : box27686_16_gram618_right.bind (run row27686Orientation.signs 5 0x874184909830807387a1) = box27686_16_gram620_run0 :=
  box27686_16_gram620_run0_eq

def box27686_16_gram620 : Tree 12 := .close 5 0x874184909830807387a1
private theorem box27686_16_gram620_checked : box27686_16_gram620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram618_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram620_run (by decide +kernel)

def box27686_16_gram618 : Tree 12 := .split 3 0x87a3a3717031 1 10 (56861732013594) box27686_16_gram619 box27686_16_gram620
private theorem box27686_16_gram618_checked : box27686_16_gram618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram616_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram618_run box27686_16_gram618_left_eq box27686_16_gram618_right_eq box27686_16_gram619_checked box27686_16_gram620_checked

def box27686_16_gram616 : Tree 12 := .split 3 0x435154a1a471 3 7 (51741067376034) box27686_16_gram617 box27686_16_gram618
private theorem box27686_16_gram616_checked : box27686_16_gram616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram612_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram616_run box27686_16_gram616_left_eq box27686_16_gram616_right_eq box27686_16_gram617_checked box27686_16_gram618_checked

def box27686_16_gram612 : Tree 12 := .split 3 0xa47184714371 1 10 (45318166141760) box27686_16_gram613 box27686_16_gram616
private theorem box27686_16_gram612_checked : box27686_16_gram612.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram611_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram612_run box27686_16_gram612_left_eq box27686_16_gram612_right_eq box27686_16_gram613_checked box27686_16_gram616_checked

private def box27686_16_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram611_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_16_gram621_run0 : Option (Grid 12) := box27686_16_gram621_run0Rows.map Grid.ofRows
private theorem box27686_16_gram621_run0_eq : (box27686_16_gram611_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_16_gram621_run0 := by decide +kernel

private theorem box27686_16_gram621_run : box27686_16_gram611_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_16_gram621_run0 :=
  box27686_16_gram621_run0_eq

private def box27686_16_gram621_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram621_run0 0 0 1 10 (45318166141760) false).map Grid.toRows)
private def box27686_16_gram621_left : Option (Grid 12) := box27686_16_gram621_leftRows.map Grid.ofRows
private theorem box27686_16_gram621_left_eq : splitChild? row27686Orientation.signs box27686_16_gram621_run0 0 0 1 10 (45318166141760) false = box27686_16_gram621_left := by decide +kernel

private def box27686_16_gram621_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram621_run0 0 0 1 10 (45318166141760) true).map Grid.toRows)
private def box27686_16_gram621_right : Option (Grid 12) := box27686_16_gram621_rightRows.map Grid.ofRows
private theorem box27686_16_gram621_right_eq : splitChild? row27686Orientation.signs box27686_16_gram621_run0 0 0 1 10 (45318166141760) true = box27686_16_gram621_right := by decide +kernel

private def box27686_16_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram621_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_16_gram622_run0 : Option (Grid 12) := box27686_16_gram622_run0Rows.map Grid.ofRows
private theorem box27686_16_gram622_run0_eq : (box27686_16_gram621_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_16_gram622_run0 := by decide +kernel

private theorem box27686_16_gram622_run : box27686_16_gram621_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_16_gram622_run0 :=
  box27686_16_gram622_run0_eq

def box27686_16_gram622 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_16_gram622_checked : box27686_16_gram622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram621_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram622_run (by decide +kernel)

private def box27686_16_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram621_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471))).map Grid.toRows)
private def box27686_16_gram623_run0 : Option (Grid 12) := box27686_16_gram623_run0Rows.map Grid.ofRows
private theorem box27686_16_gram623_run0_eq : (box27686_16_gram621_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471)) = box27686_16_gram623_run0 := by decide +kernel

private theorem box27686_16_gram623_run : box27686_16_gram621_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471) = box27686_16_gram623_run0 :=
  box27686_16_gram623_run0_eq

def box27686_16_gram623 : Tree 12 := .close 7 0x81748490984084a7807387a1a471
private theorem box27686_16_gram623_checked : box27686_16_gram623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram621_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram623_run (by decide +kernel)

def box27686_16_gram621 : Tree 12 := .split 2 0x84717031 1 10 (45318166141760) box27686_16_gram622 box27686_16_gram623
private theorem box27686_16_gram621_checked : box27686_16_gram621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram611_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram621_run box27686_16_gram621_left_eq box27686_16_gram621_right_eq box27686_16_gram622_checked box27686_16_gram623_checked

def box27686_16_gram611 : Tree 12 := .split 0 0x0 1 7 (-91492429629099) box27686_16_gram612 box27686_16_gram621
private theorem box27686_16_gram611_checked : box27686_16_gram611.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram599_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram611_run box27686_16_gram611_left_eq box27686_16_gram611_right_eq box27686_16_gram612_checked box27686_16_gram621_checked

def box27686_16_gram599 : Tree 12 := .split 0 0x0 3 7 (39803604224388) box27686_16_gram600 box27686_16_gram611
private theorem box27686_16_gram599_checked : box27686_16_gram599.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram598_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram599_run box27686_16_gram599_left_eq box27686_16_gram599_right_eq box27686_16_gram600_checked box27686_16_gram611_checked

private theorem box27686_16_gram624_run : box27686_16_gram598_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram598_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram598_right

private def box27686_16_gram624_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram598_right 0 0 3 7 (39803604224388) false).map Grid.toRows)
private def box27686_16_gram624_left : Option (Grid 12) := box27686_16_gram624_leftRows.map Grid.ofRows
private theorem box27686_16_gram624_left_eq : splitChild? row27686Orientation.signs box27686_16_gram598_right 0 0 3 7 (39803604224388) false = box27686_16_gram624_left := by decide +kernel

private def box27686_16_gram624_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram598_right 0 0 3 7 (39803604224388) true).map Grid.toRows)
private def box27686_16_gram624_right : Option (Grid 12) := box27686_16_gram624_rightRows.map Grid.ofRows
private theorem box27686_16_gram624_right_eq : splitChild? row27686Orientation.signs box27686_16_gram598_right 0 0 3 7 (39803604224388) true = box27686_16_gram624_right := by decide +kernel

private theorem box27686_16_gram625_run : box27686_16_gram624_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram624_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram624_left

private def box27686_16_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram624_left 0 0 1 10 (91492429629098) false).map Grid.toRows)
private def box27686_16_gram625_left : Option (Grid 12) := box27686_16_gram625_leftRows.map Grid.ofRows
private theorem box27686_16_gram625_left_eq : splitChild? row27686Orientation.signs box27686_16_gram624_left 0 0 1 10 (91492429629098) false = box27686_16_gram625_left := by decide +kernel

private def box27686_16_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram624_left 0 0 1 10 (91492429629098) true).map Grid.toRows)
private def box27686_16_gram625_right : Option (Grid 12) := box27686_16_gram625_rightRows.map Grid.ofRows
private theorem box27686_16_gram625_right_eq : splitChild? row27686Orientation.signs box27686_16_gram624_left 0 0 1 10 (91492429629098) true = box27686_16_gram625_right := by decide +kernel

private theorem box27686_16_gram626_run : box27686_16_gram625_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram625_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram625_left

private def box27686_16_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram625_left 0 0 1 7 (-91492429629099) false).map Grid.toRows)
private def box27686_16_gram626_left : Option (Grid 12) := box27686_16_gram626_leftRows.map Grid.ofRows
private theorem box27686_16_gram626_left_eq : splitChild? row27686Orientation.signs box27686_16_gram625_left 0 0 1 7 (-91492429629099) false = box27686_16_gram626_left := by decide +kernel

private def box27686_16_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram625_left 0 0 1 7 (-91492429629099) true).map Grid.toRows)
private def box27686_16_gram626_right : Option (Grid 12) := box27686_16_gram626_rightRows.map Grid.ofRows
private theorem box27686_16_gram626_right_eq : splitChild? row27686Orientation.signs box27686_16_gram625_left 0 0 1 7 (-91492429629099) true = box27686_16_gram626_right := by decide +kernel

private def box27686_16_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram626_left.bind (run row27686Orientation.signs 15 0x81748490984084a7807387a187a3a34184934371437575a154a1a4717031))).map Grid.toRows)
private def box27686_16_gram627_run0 : Option (Grid 12) := box27686_16_gram627_run0Rows.map Grid.ofRows
private theorem box27686_16_gram627_run0_eq : (box27686_16_gram626_left.bind (run row27686Orientation.signs 15 0x81748490984084a7807387a187a3a34184934371437575a154a1a4717031)) = box27686_16_gram627_run0 := by decide +kernel

private theorem box27686_16_gram627_run : box27686_16_gram626_left.bind (run row27686Orientation.signs 15 0x81748490984084a7807387a187a3a34184934371437575a154a1a4717031) = box27686_16_gram627_run0 :=
  box27686_16_gram627_run0_eq

def box27686_16_gram627 : Tree 12 := .close 15 0x81748490984084a7807387a187a3a34184934371437575a154a1a4717031
private theorem box27686_16_gram627_checked : box27686_16_gram627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram626_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram627_run (by decide +kernel)

private def box27686_16_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram626_right.bind (run row27686Orientation.signs 32 0x10a8a09881a7a0877194a084a9748174978370839873807387a1a0918091a981a481a081a9418741973190318490819091809810809491748493a9839783807387a184714031984084a784938173807387a14371437587a375a154a1a471a3717031))).map Grid.toRows)
private def box27686_16_gram628_run0 : Option (Grid 12) := box27686_16_gram628_run0Rows.map Grid.ofRows
private theorem box27686_16_gram628_run0_eq : (box27686_16_gram626_right.bind (run row27686Orientation.signs 32 0x10a8a09881a7a0877194a084a9748174978370839873807387a1a0918091a981a481a081a9418741973190318490819091809810809491748493a9839783807387a184714031984084a784938173807387a14371437587a375a154a1a471a3717031)) = box27686_16_gram628_run0 := by decide +kernel

private def box27686_16_gram628_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram628_run0.bind (run row27686Orientation.signs 17 0x10a8a09881a7a0877194a084a9748174978370839873807387a1a0918091a981a481))).map Grid.toRows)
private def box27686_16_gram628_run32 : Option (Grid 12) := box27686_16_gram628_run32Rows.map Grid.ofRows
private theorem box27686_16_gram628_run32_eq : (box27686_16_gram628_run0.bind (run row27686Orientation.signs 17 0x10a8a09881a7a0877194a084a9748174978370839873807387a1a0918091a981a481)) = box27686_16_gram628_run32 := by decide +kernel

private theorem box27686_16_gram628_run : box27686_16_gram626_right.bind (run row27686Orientation.signs 49 0x10a8a09881a7a0877194a084a9748174978370839873807387a1a0918091a981a481a081a9418741973190318490819091809810809491748493a9839783807387a184714031984084a784938173807387a14371437587a375a154a1a471a3717031) = box27686_16_gram628_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x10a8a09881a7a0877194a084a9748174978370839873807387a1a0918091a981a481a081a9418741973190318490819091809810809491748493a9839783807387a184714031984084a784938173807387a14371437587a375a154a1a471a3717031 box27686_16_gram628_run0_eq (box27686_16_gram628_run32_eq)

def box27686_16_gram628 : Tree 12 := .close 49 0x10a8a09881a7a0877194a084a9748174978370839873807387a1a0918091a981a481a081a9418741973190318490819091809810809491748493a9839783807387a184714031984084a784938173807387a14371437587a375a154a1a471a3717031
private theorem box27686_16_gram628_checked : box27686_16_gram628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram626_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram628_run (by decide +kernel)

def box27686_16_gram626 : Tree 12 := .split 0 0x0 1 7 (-91492429629099) box27686_16_gram627 box27686_16_gram628
private theorem box27686_16_gram626_checked : box27686_16_gram626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram625_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram626_run box27686_16_gram626_left_eq box27686_16_gram626_right_eq box27686_16_gram627_checked box27686_16_gram628_checked

private def box27686_16_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram625_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_16_gram629_run0 : Option (Grid 12) := box27686_16_gram629_run0Rows.map Grid.ofRows
private theorem box27686_16_gram629_run0_eq : (box27686_16_gram625_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_16_gram629_run0 := by decide +kernel

private theorem box27686_16_gram629_run : box27686_16_gram625_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_16_gram629_run0 :=
  box27686_16_gram629_run0_eq

private def box27686_16_gram629_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram629_run0 0 0 1 7 (-91492429629099) false).map Grid.toRows)
private def box27686_16_gram629_left : Option (Grid 12) := box27686_16_gram629_leftRows.map Grid.ofRows
private theorem box27686_16_gram629_left_eq : splitChild? row27686Orientation.signs box27686_16_gram629_run0 0 0 1 7 (-91492429629099) false = box27686_16_gram629_left := by decide +kernel

private def box27686_16_gram629_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram629_run0 0 0 1 7 (-91492429629099) true).map Grid.toRows)
private def box27686_16_gram629_right : Option (Grid 12) := box27686_16_gram629_rightRows.map Grid.ofRows
private theorem box27686_16_gram629_right_eq : splitChild? row27686Orientation.signs box27686_16_gram629_run0 0 0 1 7 (-91492429629099) true = box27686_16_gram629_right := by decide +kernel

private def box27686_16_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram629_left.bind (run row27686Orientation.signs 24 0x87a1874184908190981091749783809190319180981091749783984084a7807387a187a3a34140318493a47143717031))).map Grid.toRows)
private def box27686_16_gram630_run0 : Option (Grid 12) := box27686_16_gram630_run0Rows.map Grid.ofRows
private theorem box27686_16_gram630_run0_eq : (box27686_16_gram629_left.bind (run row27686Orientation.signs 24 0x87a1874184908190981091749783809190319180981091749783984084a7807387a187a3a34140318493a47143717031)) = box27686_16_gram630_run0 := by decide +kernel

private theorem box27686_16_gram630_run : box27686_16_gram629_left.bind (run row27686Orientation.signs 24 0x87a1874184908190981091749783809190319180981091749783984084a7807387a187a3a34140318493a47143717031) = box27686_16_gram630_run0 :=
  box27686_16_gram630_run0_eq

def box27686_16_gram630 : Tree 12 := .close 24 0x87a1874184908190981091749783809190319180981091749783984084a7807387a187a3a34140318493a47143717031
private theorem box27686_16_gram630_checked : box27686_16_gram630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram629_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram630_run (by decide +kernel)

private def box27686_16_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram629_right.bind (run row27686Orientation.signs 19 0x98408493984084939840849398308473807387a187a3a34140314371437575a1a471a3717031))).map Grid.toRows)
private def box27686_16_gram631_run0 : Option (Grid 12) := box27686_16_gram631_run0Rows.map Grid.ofRows
private theorem box27686_16_gram631_run0_eq : (box27686_16_gram629_right.bind (run row27686Orientation.signs 19 0x98408493984084939840849398308473807387a187a3a34140314371437575a1a471a3717031)) = box27686_16_gram631_run0 := by decide +kernel

private theorem box27686_16_gram631_run : box27686_16_gram629_right.bind (run row27686Orientation.signs 19 0x98408493984084939840849398308473807387a187a3a34140314371437575a1a471a3717031) = box27686_16_gram631_run0 :=
  box27686_16_gram631_run0_eq

private def box27686_16_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram631_run0 0 0 3 7 (27866141072741) false).map Grid.toRows)
private def box27686_16_gram631_left : Option (Grid 12) := box27686_16_gram631_leftRows.map Grid.ofRows
private theorem box27686_16_gram631_left_eq : splitChild? row27686Orientation.signs box27686_16_gram631_run0 0 0 3 7 (27866141072741) false = box27686_16_gram631_left := by decide +kernel

private def box27686_16_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram631_run0 0 0 3 7 (27866141072741) true).map Grid.toRows)
private def box27686_16_gram631_right : Option (Grid 12) := box27686_16_gram631_rightRows.map Grid.ofRows
private theorem box27686_16_gram631_right_eq : splitChild? row27686Orientation.signs box27686_16_gram631_run0 0 0 3 7 (27866141072741) true = box27686_16_gram631_right := by decide +kernel

private def box27686_16_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram631_left.bind (run row27686Orientation.signs 32 0x93a8a398987387a1a981a971a3719731819098107194917497839173807387a18091819397839873917387a197319031917497839173817387a1981091749783817387a198408473817343717031))).map Grid.toRows)
private def box27686_16_gram632_run0 : Option (Grid 12) := box27686_16_gram632_run0Rows.map Grid.ofRows
private theorem box27686_16_gram632_run0_eq : (box27686_16_gram631_left.bind (run row27686Orientation.signs 32 0x93a8a398987387a1a981a971a3719731819098107194917497839173807387a18091819397839873917387a197319031917497839173817387a1981091749783817387a198408473817343717031)) = box27686_16_gram632_run0 := by decide +kernel

private def box27686_16_gram632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram632_run0.bind (run row27686Orientation.signs 7 0x93a8a398987387a1a981a971a371))).map Grid.toRows)
private def box27686_16_gram632_run32 : Option (Grid 12) := box27686_16_gram632_run32Rows.map Grid.ofRows
private theorem box27686_16_gram632_run32_eq : (box27686_16_gram632_run0.bind (run row27686Orientation.signs 7 0x93a8a398987387a1a981a971a371)) = box27686_16_gram632_run32 := by decide +kernel

private theorem box27686_16_gram632_run : box27686_16_gram631_left.bind (run row27686Orientation.signs 39 0x93a8a398987387a1a981a971a3719731819098107194917497839173807387a18091819397839873917387a197319031917497839173817387a1981091749783817387a198408473817343717031) = box27686_16_gram632_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x93a8a398987387a1a981a971a3719731819098107194917497839173807387a18091819397839873917387a197319031917497839173817387a1981091749783817387a198408473817343717031 box27686_16_gram632_run0_eq (box27686_16_gram632_run32_eq)

def box27686_16_gram632 : Tree 12 := .close 39 0x93a8a398987387a1a981a971a3719731819098107194917497839173807387a18091819397839873917387a197319031917497839173817387a1981091749783817387a198408473817343717031
private theorem box27686_16_gram632_checked : box27686_16_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram631_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram632_run (by decide +kernel)

private def box27686_16_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram631_right.bind (run row27686Orientation.signs 29 0x71a881a787938193719397839873917387a197318190917497839873807387a18193987391739731981091749783984084938473807343717031))).map Grid.toRows)
private def box27686_16_gram633_run0 : Option (Grid 12) := box27686_16_gram633_run0Rows.map Grid.ofRows
private theorem box27686_16_gram633_run0_eq : (box27686_16_gram631_right.bind (run row27686Orientation.signs 29 0x71a881a787938193719397839873917387a197318190917497839873807387a18193987391739731981091749783984084938473807343717031)) = box27686_16_gram633_run0 := by decide +kernel

private theorem box27686_16_gram633_run : box27686_16_gram631_right.bind (run row27686Orientation.signs 29 0x71a881a787938193719397839873917387a197318190917497839873807387a18193987391739731981091749783984084938473807343717031) = box27686_16_gram633_run0 :=
  box27686_16_gram633_run0_eq

def box27686_16_gram633 : Tree 12 := .close 29 0x71a881a787938193719397839873917387a197318190917497839873807387a18193987391739731981091749783984084938473807343717031
private theorem box27686_16_gram633_checked : box27686_16_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram631_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram633_run (by decide +kernel)

def box27686_16_gram631 : Tree 12 := .split 19 0x98408493984084939840849398308473807387a187a3a34140314371437575a1a471a3717031 3 7 (27866141072741) box27686_16_gram632 box27686_16_gram633
private theorem box27686_16_gram631_checked : box27686_16_gram631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram629_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram631_run box27686_16_gram631_left_eq box27686_16_gram631_right_eq box27686_16_gram632_checked box27686_16_gram633_checked

def box27686_16_gram629 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-91492429629099) box27686_16_gram630 box27686_16_gram631
private theorem box27686_16_gram629_checked : box27686_16_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram625_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram629_run box27686_16_gram629_left_eq box27686_16_gram629_right_eq box27686_16_gram630_checked box27686_16_gram631_checked

def box27686_16_gram625 : Tree 12 := .split 0 0x0 1 10 (91492429629098) box27686_16_gram626 box27686_16_gram629
private theorem box27686_16_gram625_checked : box27686_16_gram625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram624_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram625_run box27686_16_gram625_left_eq box27686_16_gram625_right_eq box27686_16_gram626_checked box27686_16_gram629_checked

private theorem box27686_16_gram634_run : box27686_16_gram624_right.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram624_right :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram624_right

private def box27686_16_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram624_right 0 0 1 10 (91492429629098) false).map Grid.toRows)
private def box27686_16_gram634_left : Option (Grid 12) := box27686_16_gram634_leftRows.map Grid.ofRows
private theorem box27686_16_gram634_left_eq : splitChild? row27686Orientation.signs box27686_16_gram624_right 0 0 1 10 (91492429629098) false = box27686_16_gram634_left := by decide +kernel

private def box27686_16_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram624_right 0 0 1 10 (91492429629098) true).map Grid.toRows)
private def box27686_16_gram634_right : Option (Grid 12) := box27686_16_gram634_rightRows.map Grid.ofRows
private theorem box27686_16_gram634_right_eq : splitChild? row27686Orientation.signs box27686_16_gram624_right 0 0 1 10 (91492429629098) true = box27686_16_gram634_right := by decide +kernel

private theorem box27686_16_gram635_run : box27686_16_gram634_left.bind (run row27686Orientation.signs 0 0x0) = box27686_16_gram634_left :=
  run_from_zero row27686Orientation.signs 0 box27686_16_gram634_left

private def box27686_16_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram634_left 0 0 1 7 (-91492429629099) false).map Grid.toRows)
private def box27686_16_gram635_left : Option (Grid 12) := box27686_16_gram635_leftRows.map Grid.ofRows
private theorem box27686_16_gram635_left_eq : splitChild? row27686Orientation.signs box27686_16_gram634_left 0 0 1 7 (-91492429629099) false = box27686_16_gram635_left := by decide +kernel

private def box27686_16_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram634_left 0 0 1 7 (-91492429629099) true).map Grid.toRows)
private def box27686_16_gram635_right : Option (Grid 12) := box27686_16_gram635_rightRows.map Grid.ofRows
private theorem box27686_16_gram635_right_eq : splitChild? row27686Orientation.signs box27686_16_gram634_left 0 0 1 7 (-91492429629099) true = box27686_16_gram635_right := by decide +kernel

private def box27686_16_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram635_left.bind (run row27686Orientation.signs 14 0x87418490984084a78493807387a187a3a3414371435154a1a4717031))).map Grid.toRows)
private def box27686_16_gram636_run0 : Option (Grid 12) := box27686_16_gram636_run0Rows.map Grid.ofRows
private theorem box27686_16_gram636_run0_eq : (box27686_16_gram635_left.bind (run row27686Orientation.signs 14 0x87418490984084a78493807387a187a3a3414371435154a1a4717031)) = box27686_16_gram636_run0 := by decide +kernel

private theorem box27686_16_gram636_run : box27686_16_gram635_left.bind (run row27686Orientation.signs 14 0x87418490984084a78493807387a187a3a3414371435154a1a4717031) = box27686_16_gram636_run0 :=
  box27686_16_gram636_run0_eq

def box27686_16_gram636 : Tree 12 := .close 14 0x87418490984084a78493807387a187a3a3414371435154a1a4717031
private theorem box27686_16_gram636_checked : box27686_16_gram636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram635_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram636_run (by decide +kernel)

private def box27686_16_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram635_right.bind (run row27686Orientation.signs 18 0xa981a9719871a94197318190918091749783984084a7807387a187a3a4718471a3717031))).map Grid.toRows)
private def box27686_16_gram637_run0 : Option (Grid 12) := box27686_16_gram637_run0Rows.map Grid.ofRows
private theorem box27686_16_gram637_run0_eq : (box27686_16_gram635_right.bind (run row27686Orientation.signs 18 0xa981a9719871a94197318190918091749783984084a7807387a187a3a4718471a3717031)) = box27686_16_gram637_run0 := by decide +kernel

private theorem box27686_16_gram637_run : box27686_16_gram635_right.bind (run row27686Orientation.signs 18 0xa981a9719871a94197318190918091749783984084a7807387a187a3a4718471a3717031) = box27686_16_gram637_run0 :=
  box27686_16_gram637_run0_eq

def box27686_16_gram637 : Tree 12 := .close 18 0xa981a9719871a94197318190918091749783984084a7807387a187a3a4718471a3717031
private theorem box27686_16_gram637_checked : box27686_16_gram637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram635_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram637_run (by decide +kernel)

def box27686_16_gram635 : Tree 12 := .split 0 0x0 1 7 (-91492429629099) box27686_16_gram636 box27686_16_gram637
private theorem box27686_16_gram635_checked : box27686_16_gram635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram634_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram635_run box27686_16_gram635_left_eq box27686_16_gram635_right_eq box27686_16_gram636_checked box27686_16_gram637_checked

private def box27686_16_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram634_right.bind (run row27686Orientation.signs 2 0xa941a471))).map Grid.toRows)
private def box27686_16_gram638_run0 : Option (Grid 12) := box27686_16_gram638_run0Rows.map Grid.ofRows
private theorem box27686_16_gram638_run0_eq : (box27686_16_gram634_right.bind (run row27686Orientation.signs 2 0xa941a471)) = box27686_16_gram638_run0 := by decide +kernel

private theorem box27686_16_gram638_run : box27686_16_gram634_right.bind (run row27686Orientation.signs 2 0xa941a471) = box27686_16_gram638_run0 :=
  box27686_16_gram638_run0_eq

private def box27686_16_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram638_run0 0 0 1 7 (-91492429629099) false).map Grid.toRows)
private def box27686_16_gram638_left : Option (Grid 12) := box27686_16_gram638_leftRows.map Grid.ofRows
private theorem box27686_16_gram638_left_eq : splitChild? row27686Orientation.signs box27686_16_gram638_run0 0 0 1 7 (-91492429629099) false = box27686_16_gram638_left := by decide +kernel

private def box27686_16_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram638_run0 0 0 1 7 (-91492429629099) true).map Grid.toRows)
private def box27686_16_gram638_right : Option (Grid 12) := box27686_16_gram638_rightRows.map Grid.ofRows
private theorem box27686_16_gram638_right_eq : splitChild? row27686Orientation.signs box27686_16_gram638_run0 0 0 1 7 (-91492429629099) true = box27686_16_gram638_right := by decide +kernel

private def box27686_16_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram638_left.bind (run row27686Orientation.signs 19 0xa98398408493984084939830807384a787a3a341403143714351a051507375a154a1a4717031))).map Grid.toRows)
private def box27686_16_gram639_run0 : Option (Grid 12) := box27686_16_gram639_run0Rows.map Grid.ofRows
private theorem box27686_16_gram639_run0_eq : (box27686_16_gram638_left.bind (run row27686Orientation.signs 19 0xa98398408493984084939830807384a787a3a341403143714351a051507375a154a1a4717031)) = box27686_16_gram639_run0 := by decide +kernel

private theorem box27686_16_gram639_run : box27686_16_gram638_left.bind (run row27686Orientation.signs 19 0xa98398408493984084939830807384a787a3a341403143714351a051507375a154a1a4717031) = box27686_16_gram639_run0 :=
  box27686_16_gram639_run0_eq

private def box27686_16_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram639_run0 0 0 3 7 (51741067376034) false).map Grid.toRows)
private def box27686_16_gram639_left : Option (Grid 12) := box27686_16_gram639_leftRows.map Grid.ofRows
private theorem box27686_16_gram639_left_eq : splitChild? row27686Orientation.signs box27686_16_gram639_run0 0 0 3 7 (51741067376034) false = box27686_16_gram639_left := by decide +kernel

private def box27686_16_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram639_run0 0 0 3 7 (51741067376034) true).map Grid.toRows)
private def box27686_16_gram639_right : Option (Grid 12) := box27686_16_gram639_rightRows.map Grid.ofRows
private theorem box27686_16_gram639_right_eq : splitChild? row27686Orientation.signs box27686_16_gram639_run0 0 0 3 7 (51741067376034) true = box27686_16_gram639_right := by decide +kernel

private def box27686_16_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram639_left.bind (run row27686Orientation.signs 11 0xa094a983a073a341403198a0a940a073807343717031))).map Grid.toRows)
private def box27686_16_gram640_run0 : Option (Grid 12) := box27686_16_gram640_run0Rows.map Grid.ofRows
private theorem box27686_16_gram640_run0_eq : (box27686_16_gram639_left.bind (run row27686Orientation.signs 11 0xa094a983a073a341403198a0a940a073807343717031)) = box27686_16_gram640_run0 := by decide +kernel

private theorem box27686_16_gram640_run : box27686_16_gram639_left.bind (run row27686Orientation.signs 11 0xa094a983a073a341403198a0a940a073807343717031) = box27686_16_gram640_run0 :=
  box27686_16_gram640_run0_eq

def box27686_16_gram640 : Tree 12 := .close 11 0xa094a983a073a341403198a0a940a073807343717031
private theorem box27686_16_gram640_checked : box27686_16_gram640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram639_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram640_run (by decide +kernel)

private def box27686_16_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram639_right.bind (run row27686Orientation.signs 20 0x9174978387a1913090a4a08487a38493a983a341403198a084a0a490a9409173a073807343717031))).map Grid.toRows)
private def box27686_16_gram641_run0 : Option (Grid 12) := box27686_16_gram641_run0Rows.map Grid.ofRows
private theorem box27686_16_gram641_run0_eq : (box27686_16_gram639_right.bind (run row27686Orientation.signs 20 0x9174978387a1913090a4a08487a38493a983a341403198a084a0a490a9409173a073807343717031)) = box27686_16_gram641_run0 := by decide +kernel

private theorem box27686_16_gram641_run : box27686_16_gram639_right.bind (run row27686Orientation.signs 20 0x9174978387a1913090a4a08487a38493a983a341403198a084a0a490a9409173a073807343717031) = box27686_16_gram641_run0 :=
  box27686_16_gram641_run0_eq

def box27686_16_gram641 : Tree 12 := .close 20 0x9174978387a1913090a4a08487a38493a983a341403198a084a0a490a9409173a073807343717031
private theorem box27686_16_gram641_checked : box27686_16_gram641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram639_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram641_run (by decide +kernel)

def box27686_16_gram639 : Tree 12 := .split 19 0xa98398408493984084939830807384a787a3a341403143714351a051507375a154a1a4717031 3 7 (51741067376034) box27686_16_gram640 box27686_16_gram641
private theorem box27686_16_gram639_checked : box27686_16_gram639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram638_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram639_run box27686_16_gram639_left_eq box27686_16_gram639_right_eq box27686_16_gram640_checked box27686_16_gram641_checked

private def box27686_16_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram638_right.bind (run row27686Orientation.signs 6 0xa3414371435175a154a1a471))).map Grid.toRows)
private def box27686_16_gram642_run0 : Option (Grid 12) := box27686_16_gram642_run0Rows.map Grid.ofRows
private theorem box27686_16_gram642_run0_eq : (box27686_16_gram638_right.bind (run row27686Orientation.signs 6 0xa3414371435175a154a1a471)) = box27686_16_gram642_run0 := by decide +kernel

private theorem box27686_16_gram642_run : box27686_16_gram638_right.bind (run row27686Orientation.signs 6 0xa3414371435175a154a1a471) = box27686_16_gram642_run0 :=
  box27686_16_gram642_run0_eq

private def box27686_16_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram642_run0 0 0 3 7 (51741067376034) false).map Grid.toRows)
private def box27686_16_gram642_left : Option (Grid 12) := box27686_16_gram642_leftRows.map Grid.ofRows
private theorem box27686_16_gram642_left_eq : splitChild? row27686Orientation.signs box27686_16_gram642_run0 0 0 3 7 (51741067376034) false = box27686_16_gram642_left := by decide +kernel

private def box27686_16_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_16_gram642_run0 0 0 3 7 (51741067376034) true).map Grid.toRows)
private def box27686_16_gram642_right : Option (Grid 12) := box27686_16_gram642_rightRows.map Grid.ofRows
private theorem box27686_16_gram642_right_eq : splitChild? row27686Orientation.signs box27686_16_gram642_run0 0 0 3 7 (51741067376034) true = box27686_16_gram642_right := by decide +kernel

private def box27686_16_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram642_left.bind (run row27686Orientation.signs 31 0xa981a971973181907194917497839173807387a181939783917398109174978398a0a9409830a983a073807387a1a051a341403187a35073a37143717031))).map Grid.toRows)
private def box27686_16_gram643_run0 : Option (Grid 12) := box27686_16_gram643_run0Rows.map Grid.ofRows
private theorem box27686_16_gram643_run0_eq : (box27686_16_gram642_left.bind (run row27686Orientation.signs 31 0xa981a971973181907194917497839173807387a181939783917398109174978398a0a9409830a983a073807387a1a051a341403187a35073a37143717031)) = box27686_16_gram643_run0 := by decide +kernel

private theorem box27686_16_gram643_run : box27686_16_gram642_left.bind (run row27686Orientation.signs 31 0xa981a971973181907194917497839173807387a181939783917398109174978398a0a9409830a983a073807387a1a051a341403187a35073a37143717031) = box27686_16_gram643_run0 :=
  box27686_16_gram643_run0_eq

def box27686_16_gram643 : Tree 12 := .close 31 0xa981a971973181907194917497839173807387a181939783917398109174978398a0a9409830a983a073807387a1a051a341403187a35073a37143717031
private theorem box27686_16_gram643_checked : box27686_16_gram643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram642_left = true :=
  Tree.checkToFrom_close_eq box27686_16_gram643_run (by decide +kernel)

private def box27686_16_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_16_gram642_right.bind (run row27686Orientation.signs 29 0x71a8879381939873917387a19731819091749783874198a084a08490a94098408473807387a1a051403187a38493a983a0735073a37143717031))).map Grid.toRows)
private def box27686_16_gram644_run0 : Option (Grid 12) := box27686_16_gram644_run0Rows.map Grid.ofRows
private theorem box27686_16_gram644_run0_eq : (box27686_16_gram642_right.bind (run row27686Orientation.signs 29 0x71a8879381939873917387a19731819091749783874198a084a08490a94098408473807387a1a051403187a38493a983a0735073a37143717031)) = box27686_16_gram644_run0 := by decide +kernel

private theorem box27686_16_gram644_run : box27686_16_gram642_right.bind (run row27686Orientation.signs 29 0x71a8879381939873917387a19731819091749783874198a084a08490a94098408473807387a1a051403187a38493a983a0735073a37143717031) = box27686_16_gram644_run0 :=
  box27686_16_gram644_run0_eq

def box27686_16_gram644 : Tree 12 := .close 29 0x71a8879381939873917387a19731819091749783874198a084a08490a94098408473807387a1a051403187a38493a983a0735073a37143717031
private theorem box27686_16_gram644_checked : box27686_16_gram644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram642_right = true :=
  Tree.checkToFrom_close_eq box27686_16_gram644_run (by decide +kernel)

def box27686_16_gram642 : Tree 12 := .split 6 0xa3414371435175a154a1a471 3 7 (51741067376034) box27686_16_gram643 box27686_16_gram644
private theorem box27686_16_gram642_checked : box27686_16_gram642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram638_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram642_run box27686_16_gram642_left_eq box27686_16_gram642_right_eq box27686_16_gram643_checked box27686_16_gram644_checked

def box27686_16_gram638 : Tree 12 := .split 2 0xa941a471 1 7 (-91492429629099) box27686_16_gram639 box27686_16_gram642
private theorem box27686_16_gram638_checked : box27686_16_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram634_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram638_run box27686_16_gram638_left_eq box27686_16_gram638_right_eq box27686_16_gram639_checked box27686_16_gram642_checked

def box27686_16_gram634 : Tree 12 := .split 0 0x0 1 10 (91492429629098) box27686_16_gram635 box27686_16_gram638
private theorem box27686_16_gram634_checked : box27686_16_gram634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram624_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram634_run box27686_16_gram634_left_eq box27686_16_gram634_right_eq box27686_16_gram635_checked box27686_16_gram638_checked

def box27686_16_gram624 : Tree 12 := .split 0 0x0 3 7 (39803604224388) box27686_16_gram625 box27686_16_gram634
private theorem box27686_16_gram624_checked : box27686_16_gram624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram598_right = true :=
  Tree.checkToFrom_split_eq box27686_16_gram624_run box27686_16_gram624_left_eq box27686_16_gram624_right_eq box27686_16_gram625_checked box27686_16_gram634_checked

def box27686_16_gram598 : Tree 12 := .split 0 0x0 1 10 (68405297885429) box27686_16_gram599 box27686_16_gram624
theorem box27686_16_gram598_checked : box27686_16_gram598.checkToFrom row27686Orientation.signs (fun _ => false) box27686_16_gram597_left = true :=
  Tree.checkToFrom_split_eq box27686_16_gram598_run box27686_16_gram598_left_eq box27686_16_gram598_right_eq box27686_16_gram599_checked box27686_16_gram624_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
