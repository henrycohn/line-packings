module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_18_gram638_run : box27686_18_gram637_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram637_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram637_left

private def box27686_18_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram637_left 0 0 1 10 (69312436210029) false).map Grid.toRows)
private def box27686_18_gram638_left : Option (Grid 12) := box27686_18_gram638_leftRows.map Grid.ofRows
private theorem box27686_18_gram638_left_eq : splitChild? row27686Orientation.signs box27686_18_gram637_left 0 0 1 10 (69312436210029) false = box27686_18_gram638_left := by decide +kernel

private def box27686_18_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram637_left 0 0 1 10 (69312436210029) true).map Grid.toRows)
private def box27686_18_gram638_right : Option (Grid 12) := box27686_18_gram638_rightRows.map Grid.ofRows
private theorem box27686_18_gram638_right_eq : splitChild? row27686Orientation.signs box27686_18_gram637_left 0 0 1 10 (69312436210029) true = box27686_18_gram638_right := by decide +kernel

private theorem box27686_18_gram639_run : box27686_18_gram638_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram638_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram638_left

private def box27686_18_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram638_left 0 0 3 7 (40573503311110) false).map Grid.toRows)
private def box27686_18_gram639_left : Option (Grid 12) := box27686_18_gram639_leftRows.map Grid.ofRows
private theorem box27686_18_gram639_left_eq : splitChild? row27686Orientation.signs box27686_18_gram638_left 0 0 3 7 (40573503311110) false = box27686_18_gram639_left := by decide +kernel

private def box27686_18_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram638_left 0 0 3 7 (40573503311110) true).map Grid.toRows)
private def box27686_18_gram639_right : Option (Grid 12) := box27686_18_gram639_rightRows.map Grid.ofRows
private theorem box27686_18_gram639_right_eq : splitChild? row27686Orientation.signs box27686_18_gram638_left 0 0 3 7 (40573503311110) true = box27686_18_gram639_right := by decide +kernel

private theorem box27686_18_gram640_run : box27686_18_gram639_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram639_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram639_left

private def box27686_18_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram639_left 0 0 1 7 (-92309950884087) false).map Grid.toRows)
private def box27686_18_gram640_left : Option (Grid 12) := box27686_18_gram640_leftRows.map Grid.ofRows
private theorem box27686_18_gram640_left_eq : splitChild? row27686Orientation.signs box27686_18_gram639_left 0 0 1 7 (-92309950884087) false = box27686_18_gram640_left := by decide +kernel

private def box27686_18_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram639_left 0 0 1 7 (-92309950884087) true).map Grid.toRows)
private def box27686_18_gram640_right : Option (Grid 12) := box27686_18_gram640_rightRows.map Grid.ofRows
private theorem box27686_18_gram640_right_eq : splitChild? row27686Orientation.signs box27686_18_gram639_left 0 0 1 7 (-92309950884087) true = box27686_18_gram640_right := by decide +kernel

private def box27686_18_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram640_left.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
private def box27686_18_gram641_run0 : Option (Grid 12) := box27686_18_gram641_run0Rows.map Grid.ofRows
private theorem box27686_18_gram641_run0_eq : (box27686_18_gram640_left.bind (run row27686Orientation.signs 1 0x8471)) = box27686_18_gram641_run0 := by decide +kernel

private theorem box27686_18_gram641_run : box27686_18_gram640_left.bind (run row27686Orientation.signs 1 0x8471) = box27686_18_gram641_run0 :=
  box27686_18_gram641_run0_eq

private def box27686_18_gram641_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram641_run0 0 0 1 10 (46314921535971) false).map Grid.toRows)
private def box27686_18_gram641_left : Option (Grid 12) := box27686_18_gram641_leftRows.map Grid.ofRows
private theorem box27686_18_gram641_left_eq : splitChild? row27686Orientation.signs box27686_18_gram641_run0 0 0 1 10 (46314921535971) false = box27686_18_gram641_left := by decide +kernel

private def box27686_18_gram641_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram641_run0 0 0 1 10 (46314921535971) true).map Grid.toRows)
private def box27686_18_gram641_right : Option (Grid 12) := box27686_18_gram641_rightRows.map Grid.ofRows
private theorem box27686_18_gram641_right_eq : splitChild? row27686Orientation.signs box27686_18_gram641_run0 0 0 1 10 (46314921535971) true = box27686_18_gram641_right := by decide +kernel

private def box27686_18_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram641_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_18_gram642_run0 : Option (Grid 12) := box27686_18_gram642_run0Rows.map Grid.ofRows
private theorem box27686_18_gram642_run0_eq : (box27686_18_gram641_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_18_gram642_run0 := by decide +kernel

private theorem box27686_18_gram642_run : box27686_18_gram641_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_18_gram642_run0 :=
  box27686_18_gram642_run0_eq

private def box27686_18_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram642_run0 0 0 3 7 (28664644672305) false).map Grid.toRows)
private def box27686_18_gram642_left : Option (Grid 12) := box27686_18_gram642_leftRows.map Grid.ofRows
private theorem box27686_18_gram642_left_eq : splitChild? row27686Orientation.signs box27686_18_gram642_run0 0 0 3 7 (28664644672305) false = box27686_18_gram642_left := by decide +kernel

private def box27686_18_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram642_run0 0 0 3 7 (28664644672305) true).map Grid.toRows)
private def box27686_18_gram642_right : Option (Grid 12) := box27686_18_gram642_rightRows.map Grid.ofRows
private theorem box27686_18_gram642_right_eq : splitChild? row27686Orientation.signs box27686_18_gram642_run0 0 0 3 7 (28664644672305) true = box27686_18_gram642_right := by decide +kernel

private def box27686_18_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram642_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_18_gram643_run0 : Option (Grid 12) := box27686_18_gram643_run0Rows.map Grid.ofRows
private theorem box27686_18_gram643_run0_eq : (box27686_18_gram642_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031)) = box27686_18_gram643_run0 := by decide +kernel

private theorem box27686_18_gram643_run : box27686_18_gram642_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031) = box27686_18_gram643_run0 :=
  box27686_18_gram643_run0_eq

def box27686_18_gram643 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a3717031
private theorem box27686_18_gram643_checked : box27686_18_gram643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram642_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram643_run (by decide +kernel)

private def box27686_18_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram642_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_18_gram644_run0 : Option (Grid 12) := box27686_18_gram644_run0Rows.map Grid.ofRows
private theorem box27686_18_gram644_run0_eq : (box27686_18_gram642_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_18_gram644_run0 := by decide +kernel

private theorem box27686_18_gram644_run : box27686_18_gram642_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_18_gram644_run0 :=
  box27686_18_gram644_run0_eq

def box27686_18_gram644 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_18_gram644_checked : box27686_18_gram644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram642_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram644_run (by decide +kernel)

def box27686_18_gram642 : Tree 12 := .split 1 0xa471 3 7 (28664644672305) box27686_18_gram643 box27686_18_gram644
private theorem box27686_18_gram642_checked : box27686_18_gram642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram641_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram642_run box27686_18_gram642_left_eq box27686_18_gram642_right_eq box27686_18_gram643_checked box27686_18_gram644_checked

private def box27686_18_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram641_right.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_18_gram645_run0 : Option (Grid 12) := box27686_18_gram645_run0Rows.map Grid.ofRows
private theorem box27686_18_gram645_run0_eq : (box27686_18_gram641_right.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_18_gram645_run0 := by decide +kernel

private theorem box27686_18_gram645_run : box27686_18_gram641_right.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_18_gram645_run0 :=
  box27686_18_gram645_run0_eq

private def box27686_18_gram645_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram645_run0 0 0 3 7 (28664644672305) false).map Grid.toRows)
private def box27686_18_gram645_left : Option (Grid 12) := box27686_18_gram645_leftRows.map Grid.ofRows
private theorem box27686_18_gram645_left_eq : splitChild? row27686Orientation.signs box27686_18_gram645_run0 0 0 3 7 (28664644672305) false = box27686_18_gram645_left := by decide +kernel

private def box27686_18_gram645_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram645_run0 0 0 3 7 (28664644672305) true).map Grid.toRows)
private def box27686_18_gram645_right : Option (Grid 12) := box27686_18_gram645_rightRows.map Grid.ofRows
private theorem box27686_18_gram645_right_eq : splitChild? row27686Orientation.signs box27686_18_gram645_run0 0 0 3 7 (28664644672305) true = box27686_18_gram645_right := by decide +kernel

private def box27686_18_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram645_left.bind (run row27686Orientation.signs 12 0x87418490984084a78493807387a14371437587a3a3717031))).map Grid.toRows)
private def box27686_18_gram646_run0 : Option (Grid 12) := box27686_18_gram646_run0Rows.map Grid.ofRows
private theorem box27686_18_gram646_run0_eq : (box27686_18_gram645_left.bind (run row27686Orientation.signs 12 0x87418490984084a78493807387a14371437587a3a3717031)) = box27686_18_gram646_run0 := by decide +kernel

private theorem box27686_18_gram646_run : box27686_18_gram645_left.bind (run row27686Orientation.signs 12 0x87418490984084a78493807387a14371437587a3a3717031) = box27686_18_gram646_run0 :=
  box27686_18_gram646_run0_eq

def box27686_18_gram646 : Tree 12 := .close 12 0x87418490984084a78493807387a14371437587a3a3717031
private theorem box27686_18_gram646_checked : box27686_18_gram646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram645_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram646_run (by decide +kernel)

private def box27686_18_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram645_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_18_gram647_run0 : Option (Grid 12) := box27686_18_gram647_run0Rows.map Grid.ofRows
private theorem box27686_18_gram647_run0_eq : (box27686_18_gram645_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_18_gram647_run0 := by decide +kernel

private theorem box27686_18_gram647_run : box27686_18_gram645_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_18_gram647_run0 :=
  box27686_18_gram647_run0_eq

def box27686_18_gram647 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_18_gram647_checked : box27686_18_gram647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram645_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram647_run (by decide +kernel)

def box27686_18_gram645 : Tree 12 := .split 3 0x75a154a1a471 3 7 (28664644672305) box27686_18_gram646 box27686_18_gram647
private theorem box27686_18_gram645_checked : box27686_18_gram645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram641_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram645_run box27686_18_gram645_left_eq box27686_18_gram645_right_eq box27686_18_gram646_checked box27686_18_gram647_checked

def box27686_18_gram641 : Tree 12 := .split 1 0x8471 1 10 (46314921535971) box27686_18_gram642 box27686_18_gram645
private theorem box27686_18_gram641_checked : box27686_18_gram641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram640_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram641_run box27686_18_gram641_left_eq box27686_18_gram641_right_eq box27686_18_gram642_checked box27686_18_gram645_checked

private def box27686_18_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram640_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_18_gram648_run0 : Option (Grid 12) := box27686_18_gram648_run0Rows.map Grid.ofRows
private theorem box27686_18_gram648_run0_eq : (box27686_18_gram640_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_18_gram648_run0 := by decide +kernel

private theorem box27686_18_gram648_run : box27686_18_gram640_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_18_gram648_run0 :=
  box27686_18_gram648_run0_eq

private def box27686_18_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram648_run0 0 0 1 10 (46314921535971) false).map Grid.toRows)
private def box27686_18_gram648_left : Option (Grid 12) := box27686_18_gram648_leftRows.map Grid.ofRows
private theorem box27686_18_gram648_left_eq : splitChild? row27686Orientation.signs box27686_18_gram648_run0 0 0 1 10 (46314921535971) false = box27686_18_gram648_left := by decide +kernel

private def box27686_18_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram648_run0 0 0 1 10 (46314921535971) true).map Grid.toRows)
private def box27686_18_gram648_right : Option (Grid 12) := box27686_18_gram648_rightRows.map Grid.ofRows
private theorem box27686_18_gram648_right_eq : splitChild? row27686Orientation.signs box27686_18_gram648_run0 0 0 1 10 (46314921535971) true = box27686_18_gram648_right := by decide +kernel

private def box27686_18_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram648_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471))).map Grid.toRows)
private def box27686_18_gram649_run0 : Option (Grid 12) := box27686_18_gram649_run0Rows.map Grid.ofRows
private theorem box27686_18_gram649_run0_eq : (box27686_18_gram648_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471)) = box27686_18_gram649_run0 := by decide +kernel

private theorem box27686_18_gram649_run : box27686_18_gram648_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471) = box27686_18_gram649_run0 :=
  box27686_18_gram649_run0_eq

def box27686_18_gram649 : Tree 12 := .close 7 0x81748490984084a7807387a1a471
private theorem box27686_18_gram649_checked : box27686_18_gram649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram648_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram649_run (by decide +kernel)

private def box27686_18_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram648_right.bind (run row27686Orientation.signs 8 0x981091749783984084a7807387a1a471))).map Grid.toRows)
private def box27686_18_gram650_run0 : Option (Grid 12) := box27686_18_gram650_run0Rows.map Grid.ofRows
private theorem box27686_18_gram650_run0_eq : (box27686_18_gram648_right.bind (run row27686Orientation.signs 8 0x981091749783984084a7807387a1a471)) = box27686_18_gram650_run0 := by decide +kernel

private theorem box27686_18_gram650_run : box27686_18_gram648_right.bind (run row27686Orientation.signs 8 0x981091749783984084a7807387a1a471) = box27686_18_gram650_run0 :=
  box27686_18_gram650_run0_eq

def box27686_18_gram650 : Tree 12 := .close 8 0x981091749783984084a7807387a1a471
private theorem box27686_18_gram650_checked : box27686_18_gram650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram648_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram650_run (by decide +kernel)

def box27686_18_gram648 : Tree 12 := .split 2 0x84717031 1 10 (46314921535971) box27686_18_gram649 box27686_18_gram650
private theorem box27686_18_gram648_checked : box27686_18_gram648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram640_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram648_run box27686_18_gram648_left_eq box27686_18_gram648_right_eq box27686_18_gram649_checked box27686_18_gram650_checked

def box27686_18_gram640 : Tree 12 := .split 0 0x0 1 7 (-92309950884087) box27686_18_gram641 box27686_18_gram648
private theorem box27686_18_gram640_checked : box27686_18_gram640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram639_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram640_run box27686_18_gram640_left_eq box27686_18_gram640_right_eq box27686_18_gram641_checked box27686_18_gram648_checked

private theorem box27686_18_gram651_run : box27686_18_gram639_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram639_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram639_right

private def box27686_18_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram639_right 0 0 1 7 (-92309950884087) false).map Grid.toRows)
private def box27686_18_gram651_left : Option (Grid 12) := box27686_18_gram651_leftRows.map Grid.ofRows
private theorem box27686_18_gram651_left_eq : splitChild? row27686Orientation.signs box27686_18_gram639_right 0 0 1 7 (-92309950884087) false = box27686_18_gram651_left := by decide +kernel

private def box27686_18_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram639_right 0 0 1 7 (-92309950884087) true).map Grid.toRows)
private def box27686_18_gram651_right : Option (Grid 12) := box27686_18_gram651_rightRows.map Grid.ofRows
private theorem box27686_18_gram651_right_eq : splitChild? row27686Orientation.signs box27686_18_gram639_right 0 0 1 7 (-92309950884087) true = box27686_18_gram651_right := by decide +kernel

private def box27686_18_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram651_left.bind (run row27686Orientation.signs 3 0xa47184714371))).map Grid.toRows)
private def box27686_18_gram652_run0 : Option (Grid 12) := box27686_18_gram652_run0Rows.map Grid.ofRows
private theorem box27686_18_gram652_run0_eq : (box27686_18_gram651_left.bind (run row27686Orientation.signs 3 0xa47184714371)) = box27686_18_gram652_run0 := by decide +kernel

private theorem box27686_18_gram652_run : box27686_18_gram651_left.bind (run row27686Orientation.signs 3 0xa47184714371) = box27686_18_gram652_run0 :=
  box27686_18_gram652_run0_eq

private def box27686_18_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram652_run0 0 0 1 10 (46314921535971) false).map Grid.toRows)
private def box27686_18_gram652_left : Option (Grid 12) := box27686_18_gram652_leftRows.map Grid.ofRows
private theorem box27686_18_gram652_left_eq : splitChild? row27686Orientation.signs box27686_18_gram652_run0 0 0 1 10 (46314921535971) false = box27686_18_gram652_left := by decide +kernel

private def box27686_18_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram652_run0 0 0 1 10 (46314921535971) true).map Grid.toRows)
private def box27686_18_gram652_right : Option (Grid 12) := box27686_18_gram652_rightRows.map Grid.ofRows
private theorem box27686_18_gram652_right_eq : splitChild? row27686Orientation.signs box27686_18_gram652_run0 0 0 1 10 (46314921535971) true = box27686_18_gram652_right := by decide +kernel

private def box27686_18_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram652_left.bind (run row27686Orientation.signs 1 0xa341))).map Grid.toRows)
private def box27686_18_gram653_run0 : Option (Grid 12) := box27686_18_gram653_run0Rows.map Grid.ofRows
private theorem box27686_18_gram653_run0_eq : (box27686_18_gram652_left.bind (run row27686Orientation.signs 1 0xa341)) = box27686_18_gram653_run0 := by decide +kernel

private theorem box27686_18_gram653_run : box27686_18_gram652_left.bind (run row27686Orientation.signs 1 0xa341) = box27686_18_gram653_run0 :=
  box27686_18_gram653_run0_eq

private def box27686_18_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram653_run0 0 0 3 7 (52482361949914) false).map Grid.toRows)
private def box27686_18_gram653_left : Option (Grid 12) := box27686_18_gram653_leftRows.map Grid.ofRows
private theorem box27686_18_gram653_left_eq : splitChild? row27686Orientation.signs box27686_18_gram653_run0 0 0 3 7 (52482361949914) false = box27686_18_gram653_left := by decide +kernel

private def box27686_18_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram653_run0 0 0 3 7 (52482361949914) true).map Grid.toRows)
private def box27686_18_gram653_right : Option (Grid 12) := box27686_18_gram653_rightRows.map Grid.ofRows
private theorem box27686_18_gram653_right_eq : splitChild? row27686Orientation.signs box27686_18_gram653_run0 0 0 3 7 (52482361949914) true = box27686_18_gram653_right := by decide +kernel

private def box27686_18_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram653_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_18_gram654_run0 : Option (Grid 12) := box27686_18_gram654_run0Rows.map Grid.ofRows
private theorem box27686_18_gram654_run0_eq : (box27686_18_gram653_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_18_gram654_run0 := by decide +kernel

private theorem box27686_18_gram654_run : box27686_18_gram653_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_18_gram654_run0 :=
  box27686_18_gram654_run0_eq

def box27686_18_gram654 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_18_gram654_checked : box27686_18_gram654.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram653_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram654_run (by decide +kernel)

private theorem box27686_18_gram655_run : box27686_18_gram653_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram653_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram653_right

private def box27686_18_gram655_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram653_right 0 0 1 7 (-103808708221116) false).map Grid.toRows)
private def box27686_18_gram655_left : Option (Grid 12) := box27686_18_gram655_leftRows.map Grid.ofRows
private theorem box27686_18_gram655_left_eq : splitChild? row27686Orientation.signs box27686_18_gram653_right 0 0 1 7 (-103808708221116) false = box27686_18_gram655_left := by decide +kernel

private def box27686_18_gram655_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram653_right 0 0 1 7 (-103808708221116) true).map Grid.toRows)
private def box27686_18_gram655_right : Option (Grid 12) := box27686_18_gram655_rightRows.map Grid.ofRows
private theorem box27686_18_gram655_right_eq : splitChild? row27686Orientation.signs box27686_18_gram653_right 0 0 1 7 (-103808708221116) true = box27686_18_gram655_right := by decide +kernel

private def box27686_18_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram655_left.bind (run row27686Orientation.signs 17 0x987387a19841974184a0984084a787a38493a0839173a0738073a471a37143717031))).map Grid.toRows)
private def box27686_18_gram656_run0 : Option (Grid 12) := box27686_18_gram656_run0Rows.map Grid.ofRows
private theorem box27686_18_gram656_run0_eq : (box27686_18_gram655_left.bind (run row27686Orientation.signs 17 0x987387a19841974184a0984084a787a38493a0839173a0738073a471a37143717031)) = box27686_18_gram656_run0 := by decide +kernel

private theorem box27686_18_gram656_run : box27686_18_gram655_left.bind (run row27686Orientation.signs 17 0x987387a19841974184a0984084a787a38493a0839173a0738073a471a37143717031) = box27686_18_gram656_run0 :=
  box27686_18_gram656_run0_eq

def box27686_18_gram656 : Tree 12 := .close 17 0x987387a19841974184a0984084a787a38493a0839173a0738073a471a37143717031
private theorem box27686_18_gram656_checked : box27686_18_gram656.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram655_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram656_run (by decide +kernel)

private def box27686_18_gram657_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram655_right.bind (run row27686Orientation.signs 7 0x8490984084a7807387a1a4717031))).map Grid.toRows)
private def box27686_18_gram657_run0 : Option (Grid 12) := box27686_18_gram657_run0Rows.map Grid.ofRows
private theorem box27686_18_gram657_run0_eq : (box27686_18_gram655_right.bind (run row27686Orientation.signs 7 0x8490984084a7807387a1a4717031)) = box27686_18_gram657_run0 := by decide +kernel

private theorem box27686_18_gram657_run : box27686_18_gram655_right.bind (run row27686Orientation.signs 7 0x8490984084a7807387a1a4717031) = box27686_18_gram657_run0 :=
  box27686_18_gram657_run0_eq

def box27686_18_gram657 : Tree 12 := .close 7 0x8490984084a7807387a1a4717031
private theorem box27686_18_gram657_checked : box27686_18_gram657.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram655_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram657_run (by decide +kernel)

def box27686_18_gram655 : Tree 12 := .split 0 0x0 1 7 (-103808708221116) box27686_18_gram656 box27686_18_gram657
private theorem box27686_18_gram655_checked : box27686_18_gram655.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram653_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram655_run box27686_18_gram655_left_eq box27686_18_gram655_right_eq box27686_18_gram656_checked box27686_18_gram657_checked

def box27686_18_gram653 : Tree 12 := .split 1 0xa341 3 7 (52482361949914) box27686_18_gram654 box27686_18_gram655
private theorem box27686_18_gram653_checked : box27686_18_gram653.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram652_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram653_run box27686_18_gram653_left_eq box27686_18_gram653_right_eq box27686_18_gram654_checked box27686_18_gram655_checked

private def box27686_18_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram652_right.bind (run row27686Orientation.signs 1 0xa341))).map Grid.toRows)
private def box27686_18_gram658_run0 : Option (Grid 12) := box27686_18_gram658_run0Rows.map Grid.ofRows
private theorem box27686_18_gram658_run0_eq : (box27686_18_gram652_right.bind (run row27686Orientation.signs 1 0xa341)) = box27686_18_gram658_run0 := by decide +kernel

private theorem box27686_18_gram658_run : box27686_18_gram652_right.bind (run row27686Orientation.signs 1 0xa341) = box27686_18_gram658_run0 :=
  box27686_18_gram658_run0_eq

private def box27686_18_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram658_run0 0 0 3 7 (52482361949914) false).map Grid.toRows)
private def box27686_18_gram658_left : Option (Grid 12) := box27686_18_gram658_leftRows.map Grid.ofRows
private theorem box27686_18_gram658_left_eq : splitChild? row27686Orientation.signs box27686_18_gram658_run0 0 0 3 7 (52482361949914) false = box27686_18_gram658_left := by decide +kernel

private def box27686_18_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram658_run0 0 0 3 7 (52482361949914) true).map Grid.toRows)
private def box27686_18_gram658_right : Option (Grid 12) := box27686_18_gram658_rightRows.map Grid.ofRows
private theorem box27686_18_gram658_right_eq : splitChild? row27686Orientation.signs box27686_18_gram658_run0 0 0 3 7 (52482361949914) true = box27686_18_gram658_right := by decide +kernel

private def box27686_18_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram658_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_18_gram659_run0 : Option (Grid 12) := box27686_18_gram659_run0Rows.map Grid.ofRows
private theorem box27686_18_gram659_run0_eq : (box27686_18_gram658_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_18_gram659_run0 := by decide +kernel

private theorem box27686_18_gram659_run : box27686_18_gram658_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_18_gram659_run0 :=
  box27686_18_gram659_run0_eq

def box27686_18_gram659 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_18_gram659_checked : box27686_18_gram659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram658_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram659_run (by decide +kernel)

private theorem box27686_18_gram660_run : box27686_18_gram658_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram658_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram658_right

private def box27686_18_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram658_right 0 0 1 10 (57813678873000) false).map Grid.toRows)
private def box27686_18_gram660_left : Option (Grid 12) := box27686_18_gram660_leftRows.map Grid.ofRows
private theorem box27686_18_gram660_left_eq : splitChild? row27686Orientation.signs box27686_18_gram658_right 0 0 1 10 (57813678873000) false = box27686_18_gram660_left := by decide +kernel

private def box27686_18_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram658_right 0 0 1 10 (57813678873000) true).map Grid.toRows)
private def box27686_18_gram660_right : Option (Grid 12) := box27686_18_gram660_rightRows.map Grid.ofRows
private theorem box27686_18_gram660_right_eq : splitChild? row27686Orientation.signs box27686_18_gram658_right 0 0 1 10 (57813678873000) true = box27686_18_gram660_right := by decide +kernel

private def box27686_18_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram660_left.bind (run row27686Orientation.signs 14 0x87418490984084a784938173807387a14371435187a354a1a471a371))).map Grid.toRows)
private def box27686_18_gram661_run0 : Option (Grid 12) := box27686_18_gram661_run0Rows.map Grid.ofRows
private theorem box27686_18_gram661_run0_eq : (box27686_18_gram660_left.bind (run row27686Orientation.signs 14 0x87418490984084a784938173807387a14371435187a354a1a471a371)) = box27686_18_gram661_run0 := by decide +kernel

private theorem box27686_18_gram661_run : box27686_18_gram660_left.bind (run row27686Orientation.signs 14 0x87418490984084a784938173807387a14371435187a354a1a471a371) = box27686_18_gram661_run0 :=
  box27686_18_gram661_run0_eq

def box27686_18_gram661 : Tree 12 := .close 14 0x87418490984084a784938173807387a14371435187a354a1a471a371
private theorem box27686_18_gram661_checked : box27686_18_gram661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram660_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram661_run (by decide +kernel)

private def box27686_18_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram660_right.bind (run row27686Orientation.signs 15 0x87418490984084a784938173807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_18_gram662_run0 : Option (Grid 12) := box27686_18_gram662_run0Rows.map Grid.ofRows
private theorem box27686_18_gram662_run0_eq : (box27686_18_gram660_right.bind (run row27686Orientation.signs 15 0x87418490984084a784938173807387a14371437587a375a154a1a471a371)) = box27686_18_gram662_run0 := by decide +kernel

private theorem box27686_18_gram662_run : box27686_18_gram660_right.bind (run row27686Orientation.signs 15 0x87418490984084a784938173807387a14371437587a375a154a1a471a371) = box27686_18_gram662_run0 :=
  box27686_18_gram662_run0_eq

def box27686_18_gram662 : Tree 12 := .close 15 0x87418490984084a784938173807387a14371437587a375a154a1a471a371
private theorem box27686_18_gram662_checked : box27686_18_gram662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram660_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram662_run (by decide +kernel)

def box27686_18_gram660 : Tree 12 := .split 0 0x0 1 10 (57813678873000) box27686_18_gram661 box27686_18_gram662
private theorem box27686_18_gram660_checked : box27686_18_gram660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram658_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram660_run box27686_18_gram660_left_eq box27686_18_gram660_right_eq box27686_18_gram661_checked box27686_18_gram662_checked

def box27686_18_gram658 : Tree 12 := .split 1 0xa341 3 7 (52482361949914) box27686_18_gram659 box27686_18_gram660
private theorem box27686_18_gram658_checked : box27686_18_gram658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram652_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram658_run box27686_18_gram658_left_eq box27686_18_gram658_right_eq box27686_18_gram659_checked box27686_18_gram660_checked

def box27686_18_gram652 : Tree 12 := .split 3 0xa47184714371 1 10 (46314921535971) box27686_18_gram653 box27686_18_gram658
private theorem box27686_18_gram652_checked : box27686_18_gram652.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram651_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram652_run box27686_18_gram652_left_eq box27686_18_gram652_right_eq box27686_18_gram653_checked box27686_18_gram658_checked

private def box27686_18_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram651_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_18_gram663_run0 : Option (Grid 12) := box27686_18_gram663_run0Rows.map Grid.ofRows
private theorem box27686_18_gram663_run0_eq : (box27686_18_gram651_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_18_gram663_run0 := by decide +kernel

private theorem box27686_18_gram663_run : box27686_18_gram651_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_18_gram663_run0 :=
  box27686_18_gram663_run0_eq

private def box27686_18_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram663_run0 0 0 1 10 (46314921535971) false).map Grid.toRows)
private def box27686_18_gram663_left : Option (Grid 12) := box27686_18_gram663_leftRows.map Grid.ofRows
private theorem box27686_18_gram663_left_eq : splitChild? row27686Orientation.signs box27686_18_gram663_run0 0 0 1 10 (46314921535971) false = box27686_18_gram663_left := by decide +kernel

private def box27686_18_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram663_run0 0 0 1 10 (46314921535971) true).map Grid.toRows)
private def box27686_18_gram663_right : Option (Grid 12) := box27686_18_gram663_rightRows.map Grid.ofRows
private theorem box27686_18_gram663_right_eq : splitChild? row27686Orientation.signs box27686_18_gram663_run0 0 0 1 10 (46314921535971) true = box27686_18_gram663_right := by decide +kernel

private def box27686_18_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram663_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_18_gram664_run0 : Option (Grid 12) := box27686_18_gram664_run0Rows.map Grid.ofRows
private theorem box27686_18_gram664_run0_eq : (box27686_18_gram663_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_18_gram664_run0 := by decide +kernel

private theorem box27686_18_gram664_run : box27686_18_gram663_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_18_gram664_run0 :=
  box27686_18_gram664_run0_eq

def box27686_18_gram664 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_18_gram664_checked : box27686_18_gram664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram663_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram664_run (by decide +kernel)

private def box27686_18_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram663_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471))).map Grid.toRows)
private def box27686_18_gram665_run0 : Option (Grid 12) := box27686_18_gram665_run0Rows.map Grid.ofRows
private theorem box27686_18_gram665_run0_eq : (box27686_18_gram663_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471)) = box27686_18_gram665_run0 := by decide +kernel

private theorem box27686_18_gram665_run : box27686_18_gram663_right.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471) = box27686_18_gram665_run0 :=
  box27686_18_gram665_run0_eq

def box27686_18_gram665 : Tree 12 := .close 7 0x81748490984084a7807387a1a471
private theorem box27686_18_gram665_checked : box27686_18_gram665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram663_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram665_run (by decide +kernel)

def box27686_18_gram663 : Tree 12 := .split 2 0x84717031 1 10 (46314921535971) box27686_18_gram664 box27686_18_gram665
private theorem box27686_18_gram663_checked : box27686_18_gram663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram651_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram663_run box27686_18_gram663_left_eq box27686_18_gram663_right_eq box27686_18_gram664_checked box27686_18_gram665_checked

def box27686_18_gram651 : Tree 12 := .split 0 0x0 1 7 (-92309950884087) box27686_18_gram652 box27686_18_gram663
private theorem box27686_18_gram651_checked : box27686_18_gram651.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram639_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram651_run box27686_18_gram651_left_eq box27686_18_gram651_right_eq box27686_18_gram652_checked box27686_18_gram663_checked

def box27686_18_gram639 : Tree 12 := .split 0 0x0 3 7 (40573503311110) box27686_18_gram640 box27686_18_gram651
private theorem box27686_18_gram639_checked : box27686_18_gram639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram638_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram639_run box27686_18_gram639_left_eq box27686_18_gram639_right_eq box27686_18_gram640_checked box27686_18_gram651_checked

private theorem box27686_18_gram666_run : box27686_18_gram638_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram638_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram638_right

private def box27686_18_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram638_right 0 0 3 7 (40573503311110) false).map Grid.toRows)
private def box27686_18_gram666_left : Option (Grid 12) := box27686_18_gram666_leftRows.map Grid.ofRows
private theorem box27686_18_gram666_left_eq : splitChild? row27686Orientation.signs box27686_18_gram638_right 0 0 3 7 (40573503311110) false = box27686_18_gram666_left := by decide +kernel

private def box27686_18_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram638_right 0 0 3 7 (40573503311110) true).map Grid.toRows)
private def box27686_18_gram666_right : Option (Grid 12) := box27686_18_gram666_rightRows.map Grid.ofRows
private theorem box27686_18_gram666_right_eq : splitChild? row27686Orientation.signs box27686_18_gram638_right 0 0 3 7 (40573503311110) true = box27686_18_gram666_right := by decide +kernel

private theorem box27686_18_gram667_run : box27686_18_gram666_left.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram666_left :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram666_left

private def box27686_18_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram666_left 0 0 1 7 (-92309950884087) false).map Grid.toRows)
private def box27686_18_gram667_left : Option (Grid 12) := box27686_18_gram667_leftRows.map Grid.ofRows
private theorem box27686_18_gram667_left_eq : splitChild? row27686Orientation.signs box27686_18_gram666_left 0 0 1 7 (-92309950884087) false = box27686_18_gram667_left := by decide +kernel

private def box27686_18_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram666_left 0 0 1 7 (-92309950884087) true).map Grid.toRows)
private def box27686_18_gram667_right : Option (Grid 12) := box27686_18_gram667_rightRows.map Grid.ofRows
private theorem box27686_18_gram667_right_eq : splitChild? row27686Orientation.signs box27686_18_gram666_left 0 0 1 7 (-92309950884087) true = box27686_18_gram667_right := by decide +kernel

private def box27686_18_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram667_left.bind (run row27686Orientation.signs 3 0xa941a4717031))).map Grid.toRows)
private def box27686_18_gram668_run0 : Option (Grid 12) := box27686_18_gram668_run0Rows.map Grid.ofRows
private theorem box27686_18_gram668_run0_eq : (box27686_18_gram667_left.bind (run row27686Orientation.signs 3 0xa941a4717031)) = box27686_18_gram668_run0 := by decide +kernel

private theorem box27686_18_gram668_run : box27686_18_gram667_left.bind (run row27686Orientation.signs 3 0xa941a4717031) = box27686_18_gram668_run0 :=
  box27686_18_gram668_run0_eq

private def box27686_18_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram668_run0 0 0 1 10 (92309950884086) false).map Grid.toRows)
private def box27686_18_gram668_left : Option (Grid 12) := box27686_18_gram668_leftRows.map Grid.ofRows
private theorem box27686_18_gram668_left_eq : splitChild? row27686Orientation.signs box27686_18_gram668_run0 0 0 1 10 (92309950884086) false = box27686_18_gram668_left := by decide +kernel

private def box27686_18_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram668_run0 0 0 1 10 (92309950884086) true).map Grid.toRows)
private def box27686_18_gram668_right : Option (Grid 12) := box27686_18_gram668_rightRows.map Grid.ofRows
private theorem box27686_18_gram668_right_eq : splitChild? row27686Orientation.signs box27686_18_gram668_run0 0 0 1 10 (92309950884086) true = box27686_18_gram668_right := by decide +kernel

private def box27686_18_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram668_left.bind (run row27686Orientation.signs 15 0x81748490984084a7807387a187a3a341403184934371437575a154a1a471))).map Grid.toRows)
private def box27686_18_gram669_run0 : Option (Grid 12) := box27686_18_gram669_run0Rows.map Grid.ofRows
private theorem box27686_18_gram669_run0_eq : (box27686_18_gram668_left.bind (run row27686Orientation.signs 15 0x81748490984084a7807387a187a3a341403184934371437575a154a1a471)) = box27686_18_gram669_run0 := by decide +kernel

private theorem box27686_18_gram669_run : box27686_18_gram668_left.bind (run row27686Orientation.signs 15 0x81748490984084a7807387a187a3a341403184934371437575a154a1a471) = box27686_18_gram669_run0 :=
  box27686_18_gram669_run0_eq

def box27686_18_gram669 : Tree 12 := .close 15 0x81748490984084a7807387a187a3a341403184934371437575a154a1a471
private theorem box27686_18_gram669_checked : box27686_18_gram669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram668_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram669_run (by decide +kernel)

private def box27686_18_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram668_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471))).map Grid.toRows)
private def box27686_18_gram670_run0 : Option (Grid 12) := box27686_18_gram670_run0Rows.map Grid.ofRows
private theorem box27686_18_gram670_run0_eq : (box27686_18_gram668_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471)) = box27686_18_gram670_run0 := by decide +kernel

private theorem box27686_18_gram670_run : box27686_18_gram668_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471) = box27686_18_gram670_run0 :=
  box27686_18_gram670_run0_eq

private def box27686_18_gram670_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram670_run0 0 0 3 7 (28664644672305) false).map Grid.toRows)
private def box27686_18_gram670_left : Option (Grid 12) := box27686_18_gram670_leftRows.map Grid.ofRows
private theorem box27686_18_gram670_left_eq : splitChild? row27686Orientation.signs box27686_18_gram670_run0 0 0 3 7 (28664644672305) false = box27686_18_gram670_left := by decide +kernel

private def box27686_18_gram670_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram670_run0 0 0 3 7 (28664644672305) true).map Grid.toRows)
private def box27686_18_gram670_right : Option (Grid 12) := box27686_18_gram670_rightRows.map Grid.ofRows
private theorem box27686_18_gram670_right_eq : splitChild? row27686Orientation.signs box27686_18_gram670_run0 0 0 3 7 (28664644672305) true = box27686_18_gram670_right := by decide +kernel

private def box27686_18_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram670_left.bind (run row27686Orientation.signs 22 0xa981a9719731819098109174978398a09180a9409810807387a1a051403187a3a983a0735073914343717031))).map Grid.toRows)
private def box27686_18_gram671_run0 : Option (Grid 12) := box27686_18_gram671_run0Rows.map Grid.ofRows
private theorem box27686_18_gram671_run0_eq : (box27686_18_gram670_left.bind (run row27686Orientation.signs 22 0xa981a9719731819098109174978398a09180a9409810807387a1a051403187a3a983a0735073914343717031)) = box27686_18_gram671_run0 := by decide +kernel

private theorem box27686_18_gram671_run : box27686_18_gram670_left.bind (run row27686Orientation.signs 22 0xa981a9719731819098109174978398a09180a9409810807387a1a051403187a3a983a0735073914343717031) = box27686_18_gram671_run0 :=
  box27686_18_gram671_run0_eq

def box27686_18_gram671 : Tree 12 := .close 22 0xa981a9719731819098109174978398a09180a9409810807387a1a051403187a3a983a0735073914343717031
private theorem box27686_18_gram671_checked : box27686_18_gram671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram670_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram671_run (by decide +kernel)

private def box27686_18_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram670_right.bind (run row27686Orientation.signs 19 0x71a88174874184a08490987097408430a073807387a19741a341403187a38493917343717031))).map Grid.toRows)
private def box27686_18_gram672_run0 : Option (Grid 12) := box27686_18_gram672_run0Rows.map Grid.ofRows
private theorem box27686_18_gram672_run0_eq : (box27686_18_gram670_right.bind (run row27686Orientation.signs 19 0x71a88174874184a08490987097408430a073807387a19741a341403187a38493917343717031)) = box27686_18_gram672_run0 := by decide +kernel

private theorem box27686_18_gram672_run : box27686_18_gram670_right.bind (run row27686Orientation.signs 19 0x71a88174874184a08490987097408430a073807387a19741a341403187a38493917343717031) = box27686_18_gram672_run0 :=
  box27686_18_gram672_run0_eq

def box27686_18_gram672 : Tree 12 := .close 19 0x71a88174874184a08490987097408430a073807387a19741a341403187a38493917343717031
private theorem box27686_18_gram672_checked : box27686_18_gram672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram670_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram672_run (by decide +kernel)

def box27686_18_gram670 : Tree 12 := .split 6 0xa3414371437575a154a1a471 3 7 (28664644672305) box27686_18_gram671 box27686_18_gram672
private theorem box27686_18_gram670_checked : box27686_18_gram670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram668_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram670_run box27686_18_gram670_left_eq box27686_18_gram670_right_eq box27686_18_gram671_checked box27686_18_gram672_checked

def box27686_18_gram668 : Tree 12 := .split 3 0xa941a4717031 1 10 (92309950884086) box27686_18_gram669 box27686_18_gram670
private theorem box27686_18_gram668_checked : box27686_18_gram668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram667_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram668_run box27686_18_gram668_left_eq box27686_18_gram668_right_eq box27686_18_gram669_checked box27686_18_gram670_checked

private def box27686_18_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram667_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_18_gram673_run0 : Option (Grid 12) := box27686_18_gram673_run0Rows.map Grid.ofRows
private theorem box27686_18_gram673_run0_eq : (box27686_18_gram667_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_18_gram673_run0 := by decide +kernel

private theorem box27686_18_gram673_run : box27686_18_gram667_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_18_gram673_run0 :=
  box27686_18_gram673_run0_eq

private def box27686_18_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram673_run0 0 0 1 10 (92309950884086) false).map Grid.toRows)
private def box27686_18_gram673_left : Option (Grid 12) := box27686_18_gram673_leftRows.map Grid.ofRows
private theorem box27686_18_gram673_left_eq : splitChild? row27686Orientation.signs box27686_18_gram673_run0 0 0 1 10 (92309950884086) false = box27686_18_gram673_left := by decide +kernel

private def box27686_18_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram673_run0 0 0 1 10 (92309950884086) true).map Grid.toRows)
private def box27686_18_gram673_right : Option (Grid 12) := box27686_18_gram673_rightRows.map Grid.ofRows
private theorem box27686_18_gram673_right_eq : splitChild? row27686Orientation.signs box27686_18_gram673_run0 0 0 1 10 (92309950884086) true = box27686_18_gram673_right := by decide +kernel

private def box27686_18_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram673_left.bind (run row27686Orientation.signs 28 0x7193978387a18190981091749783807387a1809190319180981091749783984084a784938173807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_18_gram674_run0 : Option (Grid 12) := box27686_18_gram674_run0Rows.map Grid.ofRows
private theorem box27686_18_gram674_run0_eq : (box27686_18_gram673_left.bind (run row27686Orientation.signs 28 0x7193978387a18190981091749783807387a1809190319180981091749783984084a784938173807387a14371437587a375a154a1a471a371)) = box27686_18_gram674_run0 := by decide +kernel

private theorem box27686_18_gram674_run : box27686_18_gram673_left.bind (run row27686Orientation.signs 28 0x7193978387a18190981091749783807387a1809190319180981091749783984084a784938173807387a14371437587a375a154a1a471a371) = box27686_18_gram674_run0 :=
  box27686_18_gram674_run0_eq

def box27686_18_gram674 : Tree 12 := .close 28 0x7193978387a18190981091749783807387a1809190319180981091749783984084a784938173807387a14371437587a375a154a1a471a371
private theorem box27686_18_gram674_checked : box27686_18_gram674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram673_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram674_run (by decide +kernel)

private def box27686_18_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram673_right.bind (run row27686Orientation.signs 17 0x984084939840849398308473807387a187a3a34140314371437575a154a1a471a371))).map Grid.toRows)
private def box27686_18_gram675_run0 : Option (Grid 12) := box27686_18_gram675_run0Rows.map Grid.ofRows
private theorem box27686_18_gram675_run0_eq : (box27686_18_gram673_right.bind (run row27686Orientation.signs 17 0x984084939840849398308473807387a187a3a34140314371437575a154a1a471a371)) = box27686_18_gram675_run0 := by decide +kernel

private theorem box27686_18_gram675_run : box27686_18_gram673_right.bind (run row27686Orientation.signs 17 0x984084939840849398308473807387a187a3a34140314371437575a154a1a471a371) = box27686_18_gram675_run0 :=
  box27686_18_gram675_run0_eq

private def box27686_18_gram675_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram675_run0 0 0 3 7 (28664644672305) false).map Grid.toRows)
private def box27686_18_gram675_left : Option (Grid 12) := box27686_18_gram675_leftRows.map Grid.ofRows
private theorem box27686_18_gram675_left_eq : splitChild? row27686Orientation.signs box27686_18_gram675_run0 0 0 3 7 (28664644672305) false = box27686_18_gram675_left := by decide +kernel

private def box27686_18_gram675_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram675_run0 0 0 3 7 (28664644672305) true).map Grid.toRows)
private def box27686_18_gram675_right : Option (Grid 12) := box27686_18_gram675_rightRows.map Grid.ofRows
private theorem box27686_18_gram675_right_eq : splitChild? row27686Orientation.signs box27686_18_gram675_run0 0 0 3 7 (28664644672305) true = box27686_18_gram675_right := by decide +kernel

private def box27686_18_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram675_left.bind (run row27686Orientation.signs 32 0x87a187919731819098107194917497839173807387a19031703171949174819397839873917387a197319174819397839873917387a197319174819397839873917387a18091973191749783817387a18741817387a18471874184939873817387a19731981091749783817387a19810917497838173807387a19840849384738173807343717031))).map Grid.toRows)
private def box27686_18_gram676_run0 : Option (Grid 12) := box27686_18_gram676_run0Rows.map Grid.ofRows
private theorem box27686_18_gram676_run0_eq : (box27686_18_gram675_left.bind (run row27686Orientation.signs 32 0x87a187919731819098107194917497839173807387a19031703171949174819397839873917387a197319174819397839873917387a197319174819397839873917387a18091973191749783817387a18741817387a18471874184939873817387a19731981091749783817387a19810917497838173807387a19840849384738173807343717031)) = box27686_18_gram676_run0 := by decide +kernel

private def box27686_18_gram676_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram676_run0.bind (run row27686Orientation.signs 32 0x87a187919731819098107194917497839173807387a19031703171949174819397839873917387a197319174819397839873917387a197319174819397839873917387a180919731))).map Grid.toRows)
private def box27686_18_gram676_run32 : Option (Grid 12) := box27686_18_gram676_run32Rows.map Grid.ofRows
private theorem box27686_18_gram676_run32_eq : (box27686_18_gram676_run0.bind (run row27686Orientation.signs 32 0x87a187919731819098107194917497839173807387a19031703171949174819397839873917387a197319174819397839873917387a197319174819397839873917387a180919731)) = box27686_18_gram676_run32 := by decide +kernel

private def box27686_18_gram676_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram676_run32.bind (run row27686Orientation.signs 4 0x87a1879197318190))).map Grid.toRows)
private def box27686_18_gram676_run64 : Option (Grid 12) := box27686_18_gram676_run64Rows.map Grid.ofRows
private theorem box27686_18_gram676_run64_eq : (box27686_18_gram676_run32.bind (run row27686Orientation.signs 4 0x87a1879197318190)) = box27686_18_gram676_run64 := by decide +kernel

private theorem box27686_18_gram676_run : box27686_18_gram675_left.bind (run row27686Orientation.signs 68 0x87a187919731819098107194917497839173807387a19031703171949174819397839873917387a197319174819397839873917387a197319174819397839873917387a18091973191749783817387a18741817387a18471874184939873817387a19731981091749783817387a19810917497838173807387a19840849384738173807343717031) = box27686_18_gram676_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x87a187919731819098107194917497839173807387a19031703171949174819397839873917387a197319174819397839873917387a197319174819397839873917387a18091973191749783817387a18741817387a18471874184939873817387a19731981091749783817387a19810917497838173807387a19840849384738173807343717031 box27686_18_gram676_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x87a187919731819098107194917497839173807387a19031703171949174819397839873917387a197319174819397839873917387a197319174819397839873917387a180919731 box27686_18_gram676_run32_eq (box27686_18_gram676_run64_eq))

def box27686_18_gram676 : Tree 12 := .close 68 0x87a187919731819098107194917497839173807387a19031703171949174819397839873917387a197319174819397839873917387a197319174819397839873917387a18091973191749783817387a18741817387a18471874184939873817387a19731981091749783817387a19810917497838173807387a19840849384738173807343717031
private theorem box27686_18_gram676_checked : box27686_18_gram676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram675_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram676_run (by decide +kernel)

private def box27686_18_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram675_right.bind (run row27686Orientation.signs 30 0x7193978387a171949174819397839873917387a19731917481939783987387a181939873917397319810917497839810917497839840849384738073))).map Grid.toRows)
private def box27686_18_gram677_run0 : Option (Grid 12) := box27686_18_gram677_run0Rows.map Grid.ofRows
private theorem box27686_18_gram677_run0_eq : (box27686_18_gram675_right.bind (run row27686Orientation.signs 30 0x7193978387a171949174819397839873917387a19731917481939783987387a181939873917397319810917497839810917497839840849384738073)) = box27686_18_gram677_run0 := by decide +kernel

private theorem box27686_18_gram677_run : box27686_18_gram675_right.bind (run row27686Orientation.signs 30 0x7193978387a171949174819397839873917387a19731917481939783987387a181939873917397319810917497839810917497839840849384738073) = box27686_18_gram677_run0 :=
  box27686_18_gram677_run0_eq

def box27686_18_gram677 : Tree 12 := .close 30 0x7193978387a171949174819397839873917387a19731917481939783987387a181939873917397319810917497839810917497839840849384738073
private theorem box27686_18_gram677_checked : box27686_18_gram677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram675_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram677_run (by decide +kernel)

def box27686_18_gram675 : Tree 12 := .split 17 0x984084939840849398308473807387a187a3a34140314371437575a154a1a471a371 3 7 (28664644672305) box27686_18_gram676 box27686_18_gram677
private theorem box27686_18_gram675_checked : box27686_18_gram675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram673_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram675_run box27686_18_gram675_left_eq box27686_18_gram675_right_eq box27686_18_gram676_checked box27686_18_gram677_checked

def box27686_18_gram673 : Tree 12 := .split 1 0x7031 1 10 (92309950884086) box27686_18_gram674 box27686_18_gram675
private theorem box27686_18_gram673_checked : box27686_18_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram667_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram673_run box27686_18_gram673_left_eq box27686_18_gram673_right_eq box27686_18_gram674_checked box27686_18_gram675_checked

def box27686_18_gram667 : Tree 12 := .split 0 0x0 1 7 (-92309950884087) box27686_18_gram668 box27686_18_gram673
private theorem box27686_18_gram667_checked : box27686_18_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram666_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram667_run box27686_18_gram667_left_eq box27686_18_gram667_right_eq box27686_18_gram668_checked box27686_18_gram673_checked

private theorem box27686_18_gram678_run : box27686_18_gram666_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram666_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram666_right

private def box27686_18_gram678_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram666_right 0 0 1 7 (-92309950884087) false).map Grid.toRows)
private def box27686_18_gram678_left : Option (Grid 12) := box27686_18_gram678_leftRows.map Grid.ofRows
private theorem box27686_18_gram678_left_eq : splitChild? row27686Orientation.signs box27686_18_gram666_right 0 0 1 7 (-92309950884087) false = box27686_18_gram678_left := by decide +kernel

private def box27686_18_gram678_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram666_right 0 0 1 7 (-92309950884087) true).map Grid.toRows)
private def box27686_18_gram678_right : Option (Grid 12) := box27686_18_gram678_rightRows.map Grid.ofRows
private theorem box27686_18_gram678_right_eq : splitChild? row27686Orientation.signs box27686_18_gram666_right 0 0 1 7 (-92309950884087) true = box27686_18_gram678_right := by decide +kernel

private def box27686_18_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram678_left.bind (run row27686Orientation.signs 3 0x974191737031))).map Grid.toRows)
private def box27686_18_gram679_run0 : Option (Grid 12) := box27686_18_gram679_run0Rows.map Grid.ofRows
private theorem box27686_18_gram679_run0_eq : (box27686_18_gram678_left.bind (run row27686Orientation.signs 3 0x974191737031)) = box27686_18_gram679_run0 := by decide +kernel

private theorem box27686_18_gram679_run : box27686_18_gram678_left.bind (run row27686Orientation.signs 3 0x974191737031) = box27686_18_gram679_run0 :=
  box27686_18_gram679_run0_eq

private def box27686_18_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram679_run0 0 0 1 10 (92309950884086) false).map Grid.toRows)
private def box27686_18_gram679_left : Option (Grid 12) := box27686_18_gram679_leftRows.map Grid.ofRows
private theorem box27686_18_gram679_left_eq : splitChild? row27686Orientation.signs box27686_18_gram679_run0 0 0 1 10 (92309950884086) false = box27686_18_gram679_left := by decide +kernel

private def box27686_18_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram679_run0 0 0 1 10 (92309950884086) true).map Grid.toRows)
private def box27686_18_gram679_right : Option (Grid 12) := box27686_18_gram679_rightRows.map Grid.ofRows
private theorem box27686_18_gram679_right_eq : splitChild? row27686Orientation.signs box27686_18_gram679_run0 0 0 1 10 (92309950884086) true = box27686_18_gram679_right := by decide +kernel

private def box27686_18_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram679_left.bind (run row27686Orientation.signs 14 0x87418490983084a7807387a187a3a341403184934371435154a1a471))).map Grid.toRows)
private def box27686_18_gram680_run0 : Option (Grid 12) := box27686_18_gram680_run0Rows.map Grid.ofRows
private theorem box27686_18_gram680_run0_eq : (box27686_18_gram679_left.bind (run row27686Orientation.signs 14 0x87418490983084a7807387a187a3a341403184934371435154a1a471)) = box27686_18_gram680_run0 := by decide +kernel

private theorem box27686_18_gram680_run : box27686_18_gram679_left.bind (run row27686Orientation.signs 14 0x87418490983084a7807387a187a3a341403184934371435154a1a471) = box27686_18_gram680_run0 :=
  box27686_18_gram680_run0_eq

def box27686_18_gram680 : Tree 12 := .close 14 0x87418490983084a7807387a187a3a341403184934371435154a1a471
private theorem box27686_18_gram680_checked : box27686_18_gram680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram679_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram680_run (by decide +kernel)

private def box27686_18_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram679_right.bind (run row27686Orientation.signs 10 0x87a3a34143714351a051507375a154a1a471a941))).map Grid.toRows)
private def box27686_18_gram681_run0 : Option (Grid 12) := box27686_18_gram681_run0Rows.map Grid.ofRows
private theorem box27686_18_gram681_run0_eq : (box27686_18_gram679_right.bind (run row27686Orientation.signs 10 0x87a3a34143714351a051507375a154a1a471a941)) = box27686_18_gram681_run0 := by decide +kernel

private theorem box27686_18_gram681_run : box27686_18_gram679_right.bind (run row27686Orientation.signs 10 0x87a3a34143714351a051507375a154a1a471a941) = box27686_18_gram681_run0 :=
  box27686_18_gram681_run0_eq

private def box27686_18_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram681_run0 0 0 3 7 (52482361949914) false).map Grid.toRows)
private def box27686_18_gram681_left : Option (Grid 12) := box27686_18_gram681_leftRows.map Grid.ofRows
private theorem box27686_18_gram681_left_eq : splitChild? row27686Orientation.signs box27686_18_gram681_run0 0 0 3 7 (52482361949914) false = box27686_18_gram681_left := by decide +kernel

private def box27686_18_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram681_run0 0 0 3 7 (52482361949914) true).map Grid.toRows)
private def box27686_18_gram681_right : Option (Grid 12) := box27686_18_gram681_rightRows.map Grid.ofRows
private theorem box27686_18_gram681_right_eq : splitChild? row27686Orientation.signs box27686_18_gram681_run0 0 0 3 7 (52482361949914) true = box27686_18_gram681_right := by decide +kernel

private def box27686_18_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram681_left.bind (run row27686Orientation.signs 21 0x80a4a09490748493a9839783807387a198a09870a940974087a3a983a0738073a341403187a343717031))).map Grid.toRows)
private def box27686_18_gram682_run0 : Option (Grid 12) := box27686_18_gram682_run0Rows.map Grid.ofRows
private theorem box27686_18_gram682_run0_eq : (box27686_18_gram681_left.bind (run row27686Orientation.signs 21 0x80a4a09490748493a9839783807387a198a09870a940974087a3a983a0738073a341403187a343717031)) = box27686_18_gram682_run0 := by decide +kernel

private theorem box27686_18_gram682_run : box27686_18_gram681_left.bind (run row27686Orientation.signs 21 0x80a4a09490748493a9839783807387a198a09870a940974087a3a983a0738073a341403187a343717031) = box27686_18_gram682_run0 :=
  box27686_18_gram682_run0_eq

def box27686_18_gram682 : Tree 12 := .close 21 0x80a4a09490748493a9839783807387a198a09870a940974087a3a983a0738073a341403187a343717031
private theorem box27686_18_gram682_checked : box27686_18_gram682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram681_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram682_run (by decide +kernel)

private def box27686_18_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram681_right.bind (run row27686Orientation.signs 17 0x31949174978387a187a3a341a490a98398a0a940a98340319830a073807343717031))).map Grid.toRows)
private def box27686_18_gram683_run0 : Option (Grid 12) := box27686_18_gram683_run0Rows.map Grid.ofRows
private theorem box27686_18_gram683_run0_eq : (box27686_18_gram681_right.bind (run row27686Orientation.signs 17 0x31949174978387a187a3a341a490a98398a0a940a98340319830a073807343717031)) = box27686_18_gram683_run0 := by decide +kernel

private theorem box27686_18_gram683_run : box27686_18_gram681_right.bind (run row27686Orientation.signs 17 0x31949174978387a187a3a341a490a98398a0a940a98340319830a073807343717031) = box27686_18_gram683_run0 :=
  box27686_18_gram683_run0_eq

def box27686_18_gram683 : Tree 12 := .close 17 0x31949174978387a187a3a341a490a98398a0a940a98340319830a073807343717031
private theorem box27686_18_gram683_checked : box27686_18_gram683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram681_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram683_run (by decide +kernel)

def box27686_18_gram681 : Tree 12 := .split 10 0x87a3a34143714351a051507375a154a1a471a941 3 7 (52482361949914) box27686_18_gram682 box27686_18_gram683
private theorem box27686_18_gram681_checked : box27686_18_gram681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram679_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram681_run box27686_18_gram681_left_eq box27686_18_gram681_right_eq box27686_18_gram682_checked box27686_18_gram683_checked

def box27686_18_gram679 : Tree 12 := .split 3 0x974191737031 1 10 (92309950884086) box27686_18_gram680 box27686_18_gram681
private theorem box27686_18_gram679_checked : box27686_18_gram679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram678_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram679_run box27686_18_gram679_left_eq box27686_18_gram679_right_eq box27686_18_gram680_checked box27686_18_gram681_checked

private theorem box27686_18_gram684_run : box27686_18_gram678_right.bind (run row27686Orientation.signs 0 0x0) = box27686_18_gram678_right :=
  run_from_zero row27686Orientation.signs 0 box27686_18_gram678_right

private def box27686_18_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram678_right 0 0 1 10 (92309950884086) false).map Grid.toRows)
private def box27686_18_gram684_left : Option (Grid 12) := box27686_18_gram684_leftRows.map Grid.ofRows
private theorem box27686_18_gram684_left_eq : splitChild? row27686Orientation.signs box27686_18_gram678_right 0 0 1 10 (92309950884086) false = box27686_18_gram684_left := by decide +kernel

private def box27686_18_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram678_right 0 0 1 10 (92309950884086) true).map Grid.toRows)
private def box27686_18_gram684_right : Option (Grid 12) := box27686_18_gram684_rightRows.map Grid.ofRows
private theorem box27686_18_gram684_right_eq : splitChild? row27686Orientation.signs box27686_18_gram678_right 0 0 1 10 (92309950884086) true = box27686_18_gram684_right := by decide +kernel

private def box27686_18_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram684_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_18_gram685_run0 : Option (Grid 12) := box27686_18_gram685_run0Rows.map Grid.ofRows
private theorem box27686_18_gram685_run0_eq : (box27686_18_gram684_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_18_gram685_run0 := by decide +kernel

private theorem box27686_18_gram685_run : box27686_18_gram684_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_18_gram685_run0 :=
  box27686_18_gram685_run0_eq

private def box27686_18_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram685_run0 0 0 3 7 (52482361949914) false).map Grid.toRows)
private def box27686_18_gram685_left : Option (Grid 12) := box27686_18_gram685_leftRows.map Grid.ofRows
private theorem box27686_18_gram685_left_eq : splitChild? row27686Orientation.signs box27686_18_gram685_run0 0 0 3 7 (52482361949914) false = box27686_18_gram685_left := by decide +kernel

private def box27686_18_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram685_run0 0 0 3 7 (52482361949914) true).map Grid.toRows)
private def box27686_18_gram685_right : Option (Grid 12) := box27686_18_gram685_rightRows.map Grid.ofRows
private theorem box27686_18_gram685_right_eq : splitChild? row27686Orientation.signs box27686_18_gram685_run0 0 0 3 7 (52482361949914) true = box27686_18_gram685_right := by decide +kernel

private def box27686_18_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram685_left.bind (run row27686Orientation.signs 14 0xa184817484718490984084a7807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_18_gram686_run0 : Option (Grid 12) := box27686_18_gram686_run0Rows.map Grid.ofRows
private theorem box27686_18_gram686_run0_eq : (box27686_18_gram685_left.bind (run row27686Orientation.signs 14 0xa184817484718490984084a7807387a1403187a38493a37143717031)) = box27686_18_gram686_run0 := by decide +kernel

private theorem box27686_18_gram686_run : box27686_18_gram685_left.bind (run row27686Orientation.signs 14 0xa184817484718490984084a7807387a1403187a38493a37143717031) = box27686_18_gram686_run0 :=
  box27686_18_gram686_run0_eq

def box27686_18_gram686 : Tree 12 := .close 14 0xa184817484718490984084a7807387a1403187a38493a37143717031
private theorem box27686_18_gram686_checked : box27686_18_gram686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram685_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram686_run (by decide +kernel)

private def box27686_18_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram685_right.bind (run row27686Orientation.signs 12 0x8174849098408473807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_18_gram687_run0 : Option (Grid 12) := box27686_18_gram687_run0Rows.map Grid.ofRows
private theorem box27686_18_gram687_run0_eq : (box27686_18_gram685_right.bind (run row27686Orientation.signs 12 0x8174849098408473807387a1403187a38493a37143717031)) = box27686_18_gram687_run0 := by decide +kernel

private theorem box27686_18_gram687_run : box27686_18_gram685_right.bind (run row27686Orientation.signs 12 0x8174849098408473807387a1403187a38493a37143717031) = box27686_18_gram687_run0 :=
  box27686_18_gram687_run0_eq

def box27686_18_gram687 : Tree 12 := .close 12 0x8174849098408473807387a1403187a38493a37143717031
private theorem box27686_18_gram687_checked : box27686_18_gram687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram685_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram687_run (by decide +kernel)

def box27686_18_gram685 : Tree 12 := .split 3 0x435154a1a471 3 7 (52482361949914) box27686_18_gram686 box27686_18_gram687
private theorem box27686_18_gram685_checked : box27686_18_gram685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram684_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram685_run box27686_18_gram685_left_eq box27686_18_gram685_right_eq box27686_18_gram686_checked box27686_18_gram687_checked

private def box27686_18_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram684_right.bind (run row27686Orientation.signs 6 0xa34150414371435154a1a471))).map Grid.toRows)
private def box27686_18_gram688_run0 : Option (Grid 12) := box27686_18_gram688_run0Rows.map Grid.ofRows
private theorem box27686_18_gram688_run0_eq : (box27686_18_gram684_right.bind (run row27686Orientation.signs 6 0xa34150414371435154a1a471)) = box27686_18_gram688_run0 := by decide +kernel

private theorem box27686_18_gram688_run : box27686_18_gram684_right.bind (run row27686Orientation.signs 6 0xa34150414371435154a1a471) = box27686_18_gram688_run0 :=
  box27686_18_gram688_run0_eq

private def box27686_18_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram688_run0 0 0 3 7 (52482361949914) false).map Grid.toRows)
private def box27686_18_gram688_left : Option (Grid 12) := box27686_18_gram688_leftRows.map Grid.ofRows
private theorem box27686_18_gram688_left_eq : splitChild? row27686Orientation.signs box27686_18_gram688_run0 0 0 3 7 (52482361949914) false = box27686_18_gram688_left := by decide +kernel

private def box27686_18_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram688_run0 0 0 3 7 (52482361949914) true).map Grid.toRows)
private def box27686_18_gram688_right : Option (Grid 12) := box27686_18_gram688_rightRows.map Grid.ofRows
private theorem box27686_18_gram688_right_eq : splitChild? row27686Orientation.signs box27686_18_gram688_run0 0 0 3 7 (52482361949914) true = box27686_18_gram688_right := by decide +kernel

private def box27686_18_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram688_left.bind (run row27686Orientation.signs 24 0x981091749783807387a181939873917397319174978398109174978398408473807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_18_gram689_run0 : Option (Grid 12) := box27686_18_gram689_run0Rows.map Grid.ofRows
private theorem box27686_18_gram689_run0_eq : (box27686_18_gram688_left.bind (run row27686Orientation.signs 24 0x981091749783807387a181939873917397319174978398109174978398408473807387a1403187a38493a37143717031)) = box27686_18_gram689_run0 := by decide +kernel

private theorem box27686_18_gram689_run : box27686_18_gram688_left.bind (run row27686Orientation.signs 24 0x981091749783807387a181939873917397319174978398109174978398408473807387a1403187a38493a37143717031) = box27686_18_gram689_run0 :=
  box27686_18_gram689_run0_eq

def box27686_18_gram689 : Tree 12 := .close 24 0x981091749783807387a181939873917397319174978398109174978398408473807387a1403187a38493a37143717031
private theorem box27686_18_gram689_checked : box27686_18_gram689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram688_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram689_run (by decide +kernel)

private def box27686_18_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram688_right.bind (run row27686Orientation.signs 27 0x91749783917387a18741849081939783917387419840917484939783847184a098308430807387a1a051403187a3a073a37143717031))).map Grid.toRows)
private def box27686_18_gram690_run0 : Option (Grid 12) := box27686_18_gram690_run0Rows.map Grid.ofRows
private theorem box27686_18_gram690_run0_eq : (box27686_18_gram688_right.bind (run row27686Orientation.signs 27 0x91749783917387a18741849081939783917387419840917484939783847184a098308430807387a1a051403187a3a073a37143717031)) = box27686_18_gram690_run0 := by decide +kernel

private theorem box27686_18_gram690_run : box27686_18_gram688_right.bind (run row27686Orientation.signs 27 0x91749783917387a18741849081939783917387419840917484939783847184a098308430807387a1a051403187a3a073a37143717031) = box27686_18_gram690_run0 :=
  box27686_18_gram690_run0_eq

def box27686_18_gram690 : Tree 12 := .close 27 0x91749783917387a18741849081939783917387419840917484939783847184a098308430807387a1a051403187a3a073a37143717031
private theorem box27686_18_gram690_checked : box27686_18_gram690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram688_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram690_run (by decide +kernel)

def box27686_18_gram688 : Tree 12 := .split 6 0xa34150414371435154a1a471 3 7 (52482361949914) box27686_18_gram689 box27686_18_gram690
private theorem box27686_18_gram688_checked : box27686_18_gram688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram684_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram688_run box27686_18_gram688_left_eq box27686_18_gram688_right_eq box27686_18_gram689_checked box27686_18_gram690_checked

def box27686_18_gram684 : Tree 12 := .split 0 0x0 1 10 (92309950884086) box27686_18_gram685 box27686_18_gram688
private theorem box27686_18_gram684_checked : box27686_18_gram684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram678_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram684_run box27686_18_gram684_left_eq box27686_18_gram684_right_eq box27686_18_gram685_checked box27686_18_gram688_checked

def box27686_18_gram678 : Tree 12 := .split 0 0x0 1 7 (-92309950884087) box27686_18_gram679 box27686_18_gram684
private theorem box27686_18_gram678_checked : box27686_18_gram678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram666_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram678_run box27686_18_gram678_left_eq box27686_18_gram678_right_eq box27686_18_gram679_checked box27686_18_gram684_checked

def box27686_18_gram666 : Tree 12 := .split 0 0x0 3 7 (40573503311110) box27686_18_gram667 box27686_18_gram678
private theorem box27686_18_gram666_checked : box27686_18_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram638_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram666_run box27686_18_gram666_left_eq box27686_18_gram666_right_eq box27686_18_gram667_checked box27686_18_gram678_checked

def box27686_18_gram638 : Tree 12 := .split 0 0x0 1 10 (69312436210029) box27686_18_gram639 box27686_18_gram666
theorem box27686_18_gram638_checked : box27686_18_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram637_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram638_run box27686_18_gram638_left_eq box27686_18_gram638_right_eq box27686_18_gram639_checked box27686_18_gram666_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
