module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_21_gram716_run : box27686_21_gram715_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram715_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram715_left

private def box27686_21_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram715_left 0 0 1 10 (70675871172963) false).map Grid.toRows)
private def box27686_21_gram716_left : Option (Grid 12) := box27686_21_gram716_leftRows.map Grid.ofRows
private theorem box27686_21_gram716_left_eq : splitChild? row27686Orientation.signs box27686_21_gram715_left 0 0 1 10 (70675871172963) false = box27686_21_gram716_left := by decide +kernel

private def box27686_21_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram715_left 0 0 1 10 (70675871172963) true).map Grid.toRows)
private def box27686_21_gram716_right : Option (Grid 12) := box27686_21_gram716_rightRows.map Grid.ofRows
private theorem box27686_21_gram716_right_eq : splitChild? row27686Orientation.signs box27686_21_gram715_left 0 0 1 10 (70675871172963) true = box27686_21_gram716_right := by decide +kernel

private theorem box27686_21_gram717_run : box27686_21_gram716_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram716_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram716_left

private def box27686_21_gram717_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram716_left 0 0 3 7 (41735373854520) false).map Grid.toRows)
private def box27686_21_gram717_left : Option (Grid 12) := box27686_21_gram717_leftRows.map Grid.ofRows
private theorem box27686_21_gram717_left_eq : splitChild? row27686Orientation.signs box27686_21_gram716_left 0 0 3 7 (41735373854520) false = box27686_21_gram717_left := by decide +kernel

private def box27686_21_gram717_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram716_left 0 0 3 7 (41735373854520) true).map Grid.toRows)
private def box27686_21_gram717_right : Option (Grid 12) := box27686_21_gram717_rightRows.map Grid.ofRows
private theorem box27686_21_gram717_right_eq : splitChild? row27686Orientation.signs box27686_21_gram716_left 0 0 3 7 (41735373854520) true = box27686_21_gram717_right := by decide +kernel

private theorem box27686_21_gram718_run : box27686_21_gram717_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram717_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram717_left

private def box27686_21_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram717_left 0 0 1 7 (-93538505663266) false).map Grid.toRows)
private def box27686_21_gram718_left : Option (Grid 12) := box27686_21_gram718_leftRows.map Grid.ofRows
private theorem box27686_21_gram718_left_eq : splitChild? row27686Orientation.signs box27686_21_gram717_left 0 0 1 7 (-93538505663266) false = box27686_21_gram718_left := by decide +kernel

private def box27686_21_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram717_left 0 0 1 7 (-93538505663266) true).map Grid.toRows)
private def box27686_21_gram718_right : Option (Grid 12) := box27686_21_gram718_rightRows.map Grid.ofRows
private theorem box27686_21_gram718_right_eq : splitChild? row27686Orientation.signs box27686_21_gram717_left 0 0 1 7 (-93538505663266) true = box27686_21_gram718_right := by decide +kernel

private def box27686_21_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram718_left.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
private def box27686_21_gram719_run0 : Option (Grid 12) := box27686_21_gram719_run0Rows.map Grid.ofRows
private theorem box27686_21_gram719_run0_eq : (box27686_21_gram718_left.bind (run row27686Orientation.signs 1 0x8471)) = box27686_21_gram719_run0 := by decide +kernel

private theorem box27686_21_gram719_run : box27686_21_gram718_left.bind (run row27686Orientation.signs 1 0x8471) = box27686_21_gram719_run0 :=
  box27686_21_gram719_run0_eq

private def box27686_21_gram719_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram719_run0 0 0 1 10 (47813236682661) false).map Grid.toRows)
private def box27686_21_gram719_left : Option (Grid 12) := box27686_21_gram719_leftRows.map Grid.ofRows
private theorem box27686_21_gram719_left_eq : splitChild? row27686Orientation.signs box27686_21_gram719_run0 0 0 1 10 (47813236682661) false = box27686_21_gram719_left := by decide +kernel

private def box27686_21_gram719_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram719_run0 0 0 1 10 (47813236682661) true).map Grid.toRows)
private def box27686_21_gram719_right : Option (Grid 12) := box27686_21_gram719_rightRows.map Grid.ofRows
private theorem box27686_21_gram719_right_eq : splitChild? row27686Orientation.signs box27686_21_gram719_run0 0 0 1 10 (47813236682661) true = box27686_21_gram719_right := by decide +kernel

private def box27686_21_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram719_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_21_gram720_run0 : Option (Grid 12) := box27686_21_gram720_run0Rows.map Grid.ofRows
private theorem box27686_21_gram720_run0_eq : (box27686_21_gram719_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_21_gram720_run0 := by decide +kernel

private theorem box27686_21_gram720_run : box27686_21_gram719_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_21_gram720_run0 :=
  box27686_21_gram720_run0_eq

private def box27686_21_gram720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram720_run0 0 0 3 7 (29869923550216) false).map Grid.toRows)
private def box27686_21_gram720_left : Option (Grid 12) := box27686_21_gram720_leftRows.map Grid.ofRows
private theorem box27686_21_gram720_left_eq : splitChild? row27686Orientation.signs box27686_21_gram720_run0 0 0 3 7 (29869923550216) false = box27686_21_gram720_left := by decide +kernel

private def box27686_21_gram720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram720_run0 0 0 3 7 (29869923550216) true).map Grid.toRows)
private def box27686_21_gram720_right : Option (Grid 12) := box27686_21_gram720_rightRows.map Grid.ofRows
private theorem box27686_21_gram720_right_eq : splitChild? row27686Orientation.signs box27686_21_gram720_run0 0 0 3 7 (29869923550216) true = box27686_21_gram720_right := by decide +kernel

private def box27686_21_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram720_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_21_gram721_run0 : Option (Grid 12) := box27686_21_gram721_run0Rows.map Grid.ofRows
private theorem box27686_21_gram721_run0_eq : (box27686_21_gram720_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031)) = box27686_21_gram721_run0 := by decide +kernel

private theorem box27686_21_gram721_run : box27686_21_gram720_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031) = box27686_21_gram721_run0 :=
  box27686_21_gram721_run0_eq

def box27686_21_gram721 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a3717031
private theorem box27686_21_gram721_checked : box27686_21_gram721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram720_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram721_run (by decide +kernel)

private def box27686_21_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram720_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_21_gram722_run0 : Option (Grid 12) := box27686_21_gram722_run0Rows.map Grid.ofRows
private theorem box27686_21_gram722_run0_eq : (box27686_21_gram720_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_21_gram722_run0 := by decide +kernel

private theorem box27686_21_gram722_run : box27686_21_gram720_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_21_gram722_run0 :=
  box27686_21_gram722_run0_eq

def box27686_21_gram722 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_21_gram722_checked : box27686_21_gram722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram720_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram722_run (by decide +kernel)

def box27686_21_gram720 : Tree 12 := .split 1 0xa471 3 7 (29869923550216) box27686_21_gram721 box27686_21_gram722
private theorem box27686_21_gram720_checked : box27686_21_gram720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram719_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram720_run box27686_21_gram720_left_eq box27686_21_gram720_right_eq box27686_21_gram721_checked box27686_21_gram722_checked

private def box27686_21_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram719_right.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_21_gram723_run0 : Option (Grid 12) := box27686_21_gram723_run0Rows.map Grid.ofRows
private theorem box27686_21_gram723_run0_eq : (box27686_21_gram719_right.bind (run row27686Orientation.signs 1 0xa471)) = box27686_21_gram723_run0 := by decide +kernel

private theorem box27686_21_gram723_run : box27686_21_gram719_right.bind (run row27686Orientation.signs 1 0xa471) = box27686_21_gram723_run0 :=
  box27686_21_gram723_run0_eq

private def box27686_21_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram723_run0 0 0 3 7 (29869923550216) false).map Grid.toRows)
private def box27686_21_gram723_left : Option (Grid 12) := box27686_21_gram723_leftRows.map Grid.ofRows
private theorem box27686_21_gram723_left_eq : splitChild? row27686Orientation.signs box27686_21_gram723_run0 0 0 3 7 (29869923550216) false = box27686_21_gram723_left := by decide +kernel

private def box27686_21_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram723_run0 0 0 3 7 (29869923550216) true).map Grid.toRows)
private def box27686_21_gram723_right : Option (Grid 12) := box27686_21_gram723_rightRows.map Grid.ofRows
private theorem box27686_21_gram723_right_eq : splitChild? row27686Orientation.signs box27686_21_gram723_run0 0 0 3 7 (29869923550216) true = box27686_21_gram723_right := by decide +kernel

private def box27686_21_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram723_left.bind (run row27686Orientation.signs 11 0x917497839840983084a7807387a187a39173a3717031))).map Grid.toRows)
private def box27686_21_gram724_run0 : Option (Grid 12) := box27686_21_gram724_run0Rows.map Grid.ofRows
private theorem box27686_21_gram724_run0_eq : (box27686_21_gram723_left.bind (run row27686Orientation.signs 11 0x917497839840983084a7807387a187a39173a3717031)) = box27686_21_gram724_run0 := by decide +kernel

private theorem box27686_21_gram724_run : box27686_21_gram723_left.bind (run row27686Orientation.signs 11 0x917497839840983084a7807387a187a39173a3717031) = box27686_21_gram724_run0 :=
  box27686_21_gram724_run0_eq

def box27686_21_gram724 : Tree 12 := .close 11 0x917497839840983084a7807387a187a39173a3717031
private theorem box27686_21_gram724_checked : box27686_21_gram724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram723_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram724_run (by decide +kernel)

private def box27686_21_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram723_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_21_gram725_run0 : Option (Grid 12) := box27686_21_gram725_run0Rows.map Grid.ofRows
private theorem box27686_21_gram725_run0_eq : (box27686_21_gram723_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_21_gram725_run0 := by decide +kernel

private theorem box27686_21_gram725_run : box27686_21_gram723_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_21_gram725_run0 :=
  box27686_21_gram725_run0_eq

def box27686_21_gram725 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_21_gram725_checked : box27686_21_gram725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram723_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram725_run (by decide +kernel)

def box27686_21_gram723 : Tree 12 := .split 1 0xa471 3 7 (29869923550216) box27686_21_gram724 box27686_21_gram725
private theorem box27686_21_gram723_checked : box27686_21_gram723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram719_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram723_run box27686_21_gram723_left_eq box27686_21_gram723_right_eq box27686_21_gram724_checked box27686_21_gram725_checked

def box27686_21_gram719 : Tree 12 := .split 1 0x8471 1 10 (47813236682661) box27686_21_gram720 box27686_21_gram723
private theorem box27686_21_gram719_checked : box27686_21_gram719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram718_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram719_run box27686_21_gram719_left_eq box27686_21_gram719_right_eq box27686_21_gram720_checked box27686_21_gram723_checked

private def box27686_21_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram718_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_21_gram726_run0 : Option (Grid 12) := box27686_21_gram726_run0Rows.map Grid.ofRows
private theorem box27686_21_gram726_run0_eq : (box27686_21_gram718_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_21_gram726_run0 := by decide +kernel

private theorem box27686_21_gram726_run : box27686_21_gram718_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_21_gram726_run0 :=
  box27686_21_gram726_run0_eq

private def box27686_21_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram726_run0 0 0 1 10 (47813236682661) false).map Grid.toRows)
private def box27686_21_gram726_left : Option (Grid 12) := box27686_21_gram726_leftRows.map Grid.ofRows
private theorem box27686_21_gram726_left_eq : splitChild? row27686Orientation.signs box27686_21_gram726_run0 0 0 1 10 (47813236682661) false = box27686_21_gram726_left := by decide +kernel

private def box27686_21_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram726_run0 0 0 1 10 (47813236682661) true).map Grid.toRows)
private def box27686_21_gram726_right : Option (Grid 12) := box27686_21_gram726_rightRows.map Grid.ofRows
private theorem box27686_21_gram726_right_eq : splitChild? row27686Orientation.signs box27686_21_gram726_run0 0 0 1 10 (47813236682661) true = box27686_21_gram726_right := by decide +kernel

private def box27686_21_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram726_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471))).map Grid.toRows)
private def box27686_21_gram727_run0 : Option (Grid 12) := box27686_21_gram727_run0Rows.map Grid.ofRows
private theorem box27686_21_gram727_run0_eq : (box27686_21_gram726_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471)) = box27686_21_gram727_run0 := by decide +kernel

private theorem box27686_21_gram727_run : box27686_21_gram726_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471) = box27686_21_gram727_run0 :=
  box27686_21_gram727_run0_eq

def box27686_21_gram727 : Tree 12 := .close 7 0x81748490984084a7807387a1a471
private theorem box27686_21_gram727_checked : box27686_21_gram727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram726_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram727_run (by decide +kernel)

private def box27686_21_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram726_right.bind (run row27686Orientation.signs 13 0x981091749783807387a1984084a78173807387a187a3a471a371))).map Grid.toRows)
private def box27686_21_gram728_run0 : Option (Grid 12) := box27686_21_gram728_run0Rows.map Grid.ofRows
private theorem box27686_21_gram728_run0_eq : (box27686_21_gram726_right.bind (run row27686Orientation.signs 13 0x981091749783807387a1984084a78173807387a187a3a471a371)) = box27686_21_gram728_run0 := by decide +kernel

private theorem box27686_21_gram728_run : box27686_21_gram726_right.bind (run row27686Orientation.signs 13 0x981091749783807387a1984084a78173807387a187a3a471a371) = box27686_21_gram728_run0 :=
  box27686_21_gram728_run0_eq

def box27686_21_gram728 : Tree 12 := .close 13 0x981091749783807387a1984084a78173807387a187a3a471a371
private theorem box27686_21_gram728_checked : box27686_21_gram728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram726_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram728_run (by decide +kernel)

def box27686_21_gram726 : Tree 12 := .split 2 0x84717031 1 10 (47813236682661) box27686_21_gram727 box27686_21_gram728
private theorem box27686_21_gram726_checked : box27686_21_gram726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram718_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram726_run box27686_21_gram726_left_eq box27686_21_gram726_right_eq box27686_21_gram727_checked box27686_21_gram728_checked

def box27686_21_gram718 : Tree 12 := .split 0 0x0 1 7 (-93538505663266) box27686_21_gram719 box27686_21_gram726
private theorem box27686_21_gram718_checked : box27686_21_gram718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram717_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram718_run box27686_21_gram718_left_eq box27686_21_gram718_right_eq box27686_21_gram719_checked box27686_21_gram726_checked

private theorem box27686_21_gram729_run : box27686_21_gram717_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram717_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram717_right

private def box27686_21_gram729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram717_right 0 0 1 7 (-93538505663266) false).map Grid.toRows)
private def box27686_21_gram729_left : Option (Grid 12) := box27686_21_gram729_leftRows.map Grid.ofRows
private theorem box27686_21_gram729_left_eq : splitChild? row27686Orientation.signs box27686_21_gram717_right 0 0 1 7 (-93538505663266) false = box27686_21_gram729_left := by decide +kernel

private def box27686_21_gram729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram717_right 0 0 1 7 (-93538505663266) true).map Grid.toRows)
private def box27686_21_gram729_right : Option (Grid 12) := box27686_21_gram729_rightRows.map Grid.ofRows
private theorem box27686_21_gram729_right_eq : splitChild? row27686Orientation.signs box27686_21_gram717_right 0 0 1 7 (-93538505663266) true = box27686_21_gram729_right := by decide +kernel

private def box27686_21_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram729_left.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
private def box27686_21_gram730_run0 : Option (Grid 12) := box27686_21_gram730_run0Rows.map Grid.ofRows
private theorem box27686_21_gram730_run0_eq : (box27686_21_gram729_left.bind (run row27686Orientation.signs 1 0x4371)) = box27686_21_gram730_run0 := by decide +kernel

private theorem box27686_21_gram730_run : box27686_21_gram729_left.bind (run row27686Orientation.signs 1 0x4371) = box27686_21_gram730_run0 :=
  box27686_21_gram730_run0_eq

private def box27686_21_gram730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram730_run0 0 0 1 10 (47813236682661) false).map Grid.toRows)
private def box27686_21_gram730_left : Option (Grid 12) := box27686_21_gram730_leftRows.map Grid.ofRows
private theorem box27686_21_gram730_left_eq : splitChild? row27686Orientation.signs box27686_21_gram730_run0 0 0 1 10 (47813236682661) false = box27686_21_gram730_left := by decide +kernel

private def box27686_21_gram730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram730_run0 0 0 1 10 (47813236682661) true).map Grid.toRows)
private def box27686_21_gram730_right : Option (Grid 12) := box27686_21_gram730_rightRows.map Grid.ofRows
private theorem box27686_21_gram730_right_eq : splitChild? row27686Orientation.signs box27686_21_gram730_run0 0 0 1 10 (47813236682661) true = box27686_21_gram730_right := by decide +kernel

private def box27686_21_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram730_left.bind (run row27686Orientation.signs 2 0xa341a471))).map Grid.toRows)
private def box27686_21_gram731_run0 : Option (Grid 12) := box27686_21_gram731_run0Rows.map Grid.ofRows
private theorem box27686_21_gram731_run0_eq : (box27686_21_gram730_left.bind (run row27686Orientation.signs 2 0xa341a471)) = box27686_21_gram731_run0 := by decide +kernel

private theorem box27686_21_gram731_run : box27686_21_gram730_left.bind (run row27686Orientation.signs 2 0xa341a471) = box27686_21_gram731_run0 :=
  box27686_21_gram731_run0_eq

private def box27686_21_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram731_run0 0 0 3 7 (53600824158824) false).map Grid.toRows)
private def box27686_21_gram731_left : Option (Grid 12) := box27686_21_gram731_leftRows.map Grid.ofRows
private theorem box27686_21_gram731_left_eq : splitChild? row27686Orientation.signs box27686_21_gram731_run0 0 0 3 7 (53600824158824) false = box27686_21_gram731_left := by decide +kernel

private def box27686_21_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram731_run0 0 0 3 7 (53600824158824) true).map Grid.toRows)
private def box27686_21_gram731_right : Option (Grid 12) := box27686_21_gram731_rightRows.map Grid.ofRows
private theorem box27686_21_gram731_right_eq : splitChild? row27686Orientation.signs box27686_21_gram731_run0 0 0 3 7 (53600824158824) true = box27686_21_gram731_right := by decide +kernel

private theorem box27686_21_gram732_run : box27686_21_gram731_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram731_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram731_left

private def box27686_21_gram732_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram731_left 0 0 1 7 (-104969822908417) false).map Grid.toRows)
private def box27686_21_gram732_left : Option (Grid 12) := box27686_21_gram732_leftRows.map Grid.ofRows
private theorem box27686_21_gram732_left_eq : splitChild? row27686Orientation.signs box27686_21_gram731_left 0 0 1 7 (-104969822908417) false = box27686_21_gram732_left := by decide +kernel

private def box27686_21_gram732_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram731_left 0 0 1 7 (-104969822908417) true).map Grid.toRows)
private def box27686_21_gram732_right : Option (Grid 12) := box27686_21_gram732_rightRows.map Grid.ofRows
private theorem box27686_21_gram732_right_eq : splitChild? row27686Orientation.signs box27686_21_gram731_left 0 0 1 7 (-104969822908417) true = box27686_21_gram732_right := by decide +kernel

private def box27686_21_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram732_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371))).map Grid.toRows)
private def box27686_21_gram733_run0 : Option (Grid 12) := box27686_21_gram733_run0Rows.map Grid.ofRows
private theorem box27686_21_gram733_run0_eq : (box27686_21_gram732_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371)) = box27686_21_gram733_run0 := by decide +kernel

private theorem box27686_21_gram733_run : box27686_21_gram732_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371) = box27686_21_gram733_run0 :=
  box27686_21_gram733_run0_eq

def box27686_21_gram733 : Tree 12 := .close 9 0x987387a19871974187a391739143a3714371
private theorem box27686_21_gram733_checked : box27686_21_gram733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram732_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram733_run (by decide +kernel)

private def box27686_21_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram732_right.bind (run row27686Orientation.signs 10 0x849384a198718471974184a787a39143a3714371))).map Grid.toRows)
private def box27686_21_gram734_run0 : Option (Grid 12) := box27686_21_gram734_run0Rows.map Grid.ofRows
private theorem box27686_21_gram734_run0_eq : (box27686_21_gram732_right.bind (run row27686Orientation.signs 10 0x849384a198718471974184a787a39143a3714371)) = box27686_21_gram734_run0 := by decide +kernel

private theorem box27686_21_gram734_run : box27686_21_gram732_right.bind (run row27686Orientation.signs 10 0x849384a198718471974184a787a39143a3714371) = box27686_21_gram734_run0 :=
  box27686_21_gram734_run0_eq

def box27686_21_gram734 : Tree 12 := .close 10 0x849384a198718471974184a787a39143a3714371
private theorem box27686_21_gram734_checked : box27686_21_gram734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram732_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram734_run (by decide +kernel)

def box27686_21_gram732 : Tree 12 := .split 0 0x0 1 7 (-104969822908417) box27686_21_gram733 box27686_21_gram734
private theorem box27686_21_gram732_checked : box27686_21_gram732.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram731_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram732_run box27686_21_gram732_left_eq box27686_21_gram732_right_eq box27686_21_gram733_checked box27686_21_gram734_checked

private def box27686_21_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram731_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_21_gram735_run0 : Option (Grid 12) := box27686_21_gram735_run0Rows.map Grid.ofRows
private theorem box27686_21_gram735_run0_eq : (box27686_21_gram731_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_21_gram735_run0 := by decide +kernel

private theorem box27686_21_gram735_run : box27686_21_gram731_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_21_gram735_run0 :=
  box27686_21_gram735_run0_eq

private def box27686_21_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram735_run0 0 0 1 7 (-104969822908417) false).map Grid.toRows)
private def box27686_21_gram735_left : Option (Grid 12) := box27686_21_gram735_leftRows.map Grid.ofRows
private theorem box27686_21_gram735_left_eq : splitChild? row27686Orientation.signs box27686_21_gram735_run0 0 0 1 7 (-104969822908417) false = box27686_21_gram735_left := by decide +kernel

private def box27686_21_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram735_run0 0 0 1 7 (-104969822908417) true).map Grid.toRows)
private def box27686_21_gram735_right : Option (Grid 12) := box27686_21_gram735_rightRows.map Grid.ofRows
private theorem box27686_21_gram735_right_eq : splitChild? row27686Orientation.signs box27686_21_gram735_run0 0 0 1 7 (-104969822908417) true = box27686_21_gram735_right := by decide +kernel

private def box27686_21_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram735_left.bind (run row27686Orientation.signs 17 0x987387a19841974184a0984084a787a38493a083a07380739143a471a37143717031))).map Grid.toRows)
private def box27686_21_gram736_run0 : Option (Grid 12) := box27686_21_gram736_run0Rows.map Grid.ofRows
private theorem box27686_21_gram736_run0_eq : (box27686_21_gram735_left.bind (run row27686Orientation.signs 17 0x987387a19841974184a0984084a787a38493a083a07380739143a471a37143717031)) = box27686_21_gram736_run0 := by decide +kernel

private theorem box27686_21_gram736_run : box27686_21_gram735_left.bind (run row27686Orientation.signs 17 0x987387a19841974184a0984084a787a38493a083a07380739143a471a37143717031) = box27686_21_gram736_run0 :=
  box27686_21_gram736_run0_eq

def box27686_21_gram736 : Tree 12 := .close 17 0x987387a19841974184a0984084a787a38493a083a07380739143a471a37143717031
private theorem box27686_21_gram736_checked : box27686_21_gram736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram735_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram736_run (by decide +kernel)

private def box27686_21_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram735_right.bind (run row27686Orientation.signs 10 0x91839873817387a19871974187a39143a3714371))).map Grid.toRows)
private def box27686_21_gram737_run0 : Option (Grid 12) := box27686_21_gram737_run0Rows.map Grid.ofRows
private theorem box27686_21_gram737_run0_eq : (box27686_21_gram735_right.bind (run row27686Orientation.signs 10 0x91839873817387a19871974187a39143a3714371)) = box27686_21_gram737_run0 := by decide +kernel

private theorem box27686_21_gram737_run : box27686_21_gram735_right.bind (run row27686Orientation.signs 10 0x91839873817387a19871974187a39143a3714371) = box27686_21_gram737_run0 :=
  box27686_21_gram737_run0_eq

def box27686_21_gram737 : Tree 12 := .close 10 0x91839873817387a19871974187a39143a3714371
private theorem box27686_21_gram737_checked : box27686_21_gram737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram735_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram737_run (by decide +kernel)

def box27686_21_gram735 : Tree 12 := .split 1 0x9173 1 7 (-104969822908417) box27686_21_gram736 box27686_21_gram737
private theorem box27686_21_gram735_checked : box27686_21_gram735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram731_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram735_run box27686_21_gram735_left_eq box27686_21_gram735_right_eq box27686_21_gram736_checked box27686_21_gram737_checked

def box27686_21_gram731 : Tree 12 := .split 2 0xa341a471 3 7 (53600824158824) box27686_21_gram732 box27686_21_gram735
private theorem box27686_21_gram731_checked : box27686_21_gram731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram730_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram731_run box27686_21_gram731_left_eq box27686_21_gram731_right_eq box27686_21_gram732_checked box27686_21_gram735_checked

private def box27686_21_gram738_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram730_right.bind (run row27686Orientation.signs 3 0xa3418493a471))).map Grid.toRows)
private def box27686_21_gram738_run0 : Option (Grid 12) := box27686_21_gram738_run0Rows.map Grid.ofRows
private theorem box27686_21_gram738_run0_eq : (box27686_21_gram730_right.bind (run row27686Orientation.signs 3 0xa3418493a471)) = box27686_21_gram738_run0 := by decide +kernel

private theorem box27686_21_gram738_run : box27686_21_gram730_right.bind (run row27686Orientation.signs 3 0xa3418493a471) = box27686_21_gram738_run0 :=
  box27686_21_gram738_run0_eq

private def box27686_21_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram738_run0 0 0 3 7 (53600824158824) false).map Grid.toRows)
private def box27686_21_gram738_left : Option (Grid 12) := box27686_21_gram738_leftRows.map Grid.ofRows
private theorem box27686_21_gram738_left_eq : splitChild? row27686Orientation.signs box27686_21_gram738_run0 0 0 3 7 (53600824158824) false = box27686_21_gram738_left := by decide +kernel

private def box27686_21_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram738_run0 0 0 3 7 (53600824158824) true).map Grid.toRows)
private def box27686_21_gram738_right : Option (Grid 12) := box27686_21_gram738_rightRows.map Grid.ofRows
private theorem box27686_21_gram738_right_eq : splitChild? row27686Orientation.signs box27686_21_gram738_run0 0 0 3 7 (53600824158824) true = box27686_21_gram738_right := by decide +kernel

private def box27686_21_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram738_left.bind (run row27686Orientation.signs 9 0x87418490983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_21_gram739_run0 : Option (Grid 12) := box27686_21_gram739_run0Rows.map Grid.ofRows
private theorem box27686_21_gram739_run0_eq : (box27686_21_gram738_left.bind (run row27686Orientation.signs 9 0x87418490983084a7807387a187a3a3717031)) = box27686_21_gram739_run0 := by decide +kernel

private theorem box27686_21_gram739_run : box27686_21_gram738_left.bind (run row27686Orientation.signs 9 0x87418490983084a7807387a187a3a3717031) = box27686_21_gram739_run0 :=
  box27686_21_gram739_run0_eq

def box27686_21_gram739 : Tree 12 := .close 9 0x87418490983084a7807387a187a3a3717031
private theorem box27686_21_gram739_checked : box27686_21_gram739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram738_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram739_run (by decide +kernel)

private def box27686_21_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram738_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_21_gram740_run0 : Option (Grid 12) := box27686_21_gram740_run0Rows.map Grid.ofRows
private theorem box27686_21_gram740_run0_eq : (box27686_21_gram738_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_21_gram740_run0 := by decide +kernel

private theorem box27686_21_gram740_run : box27686_21_gram738_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_21_gram740_run0 :=
  box27686_21_gram740_run0_eq

private def box27686_21_gram740_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram740_run0 0 0 1 10 (59244553927812) false).map Grid.toRows)
private def box27686_21_gram740_left : Option (Grid 12) := box27686_21_gram740_leftRows.map Grid.ofRows
private theorem box27686_21_gram740_left_eq : splitChild? row27686Orientation.signs box27686_21_gram740_run0 0 0 1 10 (59244553927812) false = box27686_21_gram740_left := by decide +kernel

private def box27686_21_gram740_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram740_run0 0 0 1 10 (59244553927812) true).map Grid.toRows)
private def box27686_21_gram740_right : Option (Grid 12) := box27686_21_gram740_rightRows.map Grid.ofRows
private theorem box27686_21_gram740_right_eq : splitChild? row27686Orientation.signs box27686_21_gram740_run0 0 0 1 10 (59244553927812) true = box27686_21_gram740_right := by decide +kernel

private def box27686_21_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram740_left.bind (run row27686Orientation.signs 7 0x874184909830807387a187a3a371))).map Grid.toRows)
private def box27686_21_gram741_run0 : Option (Grid 12) := box27686_21_gram741_run0Rows.map Grid.ofRows
private theorem box27686_21_gram741_run0_eq : (box27686_21_gram740_left.bind (run row27686Orientation.signs 7 0x874184909830807387a187a3a371)) = box27686_21_gram741_run0 := by decide +kernel

private theorem box27686_21_gram741_run : box27686_21_gram740_left.bind (run row27686Orientation.signs 7 0x874184909830807387a187a3a371) = box27686_21_gram741_run0 :=
  box27686_21_gram741_run0_eq

def box27686_21_gram741 : Tree 12 := .close 7 0x874184909830807387a187a3a371
private theorem box27686_21_gram741_checked : box27686_21_gram741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram740_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram741_run (by decide +kernel)

private def box27686_21_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram740_right.bind (run row27686Orientation.signs 8 0x87418490983084a7807387a187a3a371))).map Grid.toRows)
private def box27686_21_gram742_run0 : Option (Grid 12) := box27686_21_gram742_run0Rows.map Grid.ofRows
private theorem box27686_21_gram742_run0_eq : (box27686_21_gram740_right.bind (run row27686Orientation.signs 8 0x87418490983084a7807387a187a3a371)) = box27686_21_gram742_run0 := by decide +kernel

private theorem box27686_21_gram742_run : box27686_21_gram740_right.bind (run row27686Orientation.signs 8 0x87418490983084a7807387a187a3a371) = box27686_21_gram742_run0 :=
  box27686_21_gram742_run0_eq

def box27686_21_gram742 : Tree 12 := .close 8 0x87418490983084a7807387a187a3a371
private theorem box27686_21_gram742_checked : box27686_21_gram742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram740_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram742_run (by decide +kernel)

def box27686_21_gram740 : Tree 12 := .split 1 0x7031 1 10 (59244553927812) box27686_21_gram741 box27686_21_gram742
private theorem box27686_21_gram740_checked : box27686_21_gram740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram738_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram740_run box27686_21_gram740_left_eq box27686_21_gram740_right_eq box27686_21_gram741_checked box27686_21_gram742_checked

def box27686_21_gram738 : Tree 12 := .split 3 0xa3418493a471 3 7 (53600824158824) box27686_21_gram739 box27686_21_gram740
private theorem box27686_21_gram738_checked : box27686_21_gram738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram730_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram738_run box27686_21_gram738_left_eq box27686_21_gram738_right_eq box27686_21_gram739_checked box27686_21_gram740_checked

def box27686_21_gram730 : Tree 12 := .split 1 0x4371 1 10 (47813236682661) box27686_21_gram731 box27686_21_gram738
private theorem box27686_21_gram730_checked : box27686_21_gram730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram729_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram730_run box27686_21_gram730_left_eq box27686_21_gram730_right_eq box27686_21_gram731_checked box27686_21_gram738_checked

private def box27686_21_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram729_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_21_gram743_run0 : Option (Grid 12) := box27686_21_gram743_run0Rows.map Grid.ofRows
private theorem box27686_21_gram743_run0_eq : (box27686_21_gram729_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_21_gram743_run0 := by decide +kernel

private theorem box27686_21_gram743_run : box27686_21_gram729_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_21_gram743_run0 :=
  box27686_21_gram743_run0_eq

private def box27686_21_gram743_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram743_run0 0 0 1 10 (47813236682661) false).map Grid.toRows)
private def box27686_21_gram743_left : Option (Grid 12) := box27686_21_gram743_leftRows.map Grid.ofRows
private theorem box27686_21_gram743_left_eq : splitChild? row27686Orientation.signs box27686_21_gram743_run0 0 0 1 10 (47813236682661) false = box27686_21_gram743_left := by decide +kernel

private def box27686_21_gram743_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram743_run0 0 0 1 10 (47813236682661) true).map Grid.toRows)
private def box27686_21_gram743_right : Option (Grid 12) := box27686_21_gram743_rightRows.map Grid.ofRows
private theorem box27686_21_gram743_right_eq : splitChild? row27686Orientation.signs box27686_21_gram743_run0 0 0 1 10 (47813236682661) true = box27686_21_gram743_right := by decide +kernel

private def box27686_21_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram743_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471))).map Grid.toRows)
private def box27686_21_gram744_run0 : Option (Grid 12) := box27686_21_gram744_run0Rows.map Grid.ofRows
private theorem box27686_21_gram744_run0_eq : (box27686_21_gram743_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471)) = box27686_21_gram744_run0 := by decide +kernel

private theorem box27686_21_gram744_run : box27686_21_gram743_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471) = box27686_21_gram744_run0 :=
  box27686_21_gram744_run0_eq

def box27686_21_gram744 : Tree 12 := .close 7 0x81748490984084a7807387a1a471
private theorem box27686_21_gram744_checked : box27686_21_gram744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram743_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram744_run (by decide +kernel)

private def box27686_21_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram743_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a187a3a471a371))).map Grid.toRows)
private def box27686_21_gram745_run0 : Option (Grid 12) := box27686_21_gram745_run0Rows.map Grid.ofRows
private theorem box27686_21_gram745_run0_eq : (box27686_21_gram743_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a187a3a471a371)) = box27686_21_gram745_run0 := by decide +kernel

private theorem box27686_21_gram745_run : box27686_21_gram743_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a187a3a471a371) = box27686_21_gram745_run0 :=
  box27686_21_gram745_run0_eq

def box27686_21_gram745 : Tree 12 := .close 9 0x81748490984084a7807387a187a3a471a371
private theorem box27686_21_gram745_checked : box27686_21_gram745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram743_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram745_run (by decide +kernel)

def box27686_21_gram743 : Tree 12 := .split 2 0x84717031 1 10 (47813236682661) box27686_21_gram744 box27686_21_gram745
private theorem box27686_21_gram743_checked : box27686_21_gram743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram729_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram743_run box27686_21_gram743_left_eq box27686_21_gram743_right_eq box27686_21_gram744_checked box27686_21_gram745_checked

def box27686_21_gram729 : Tree 12 := .split 0 0x0 1 7 (-93538505663266) box27686_21_gram730 box27686_21_gram743
private theorem box27686_21_gram729_checked : box27686_21_gram729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram717_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram729_run box27686_21_gram729_left_eq box27686_21_gram729_right_eq box27686_21_gram730_checked box27686_21_gram743_checked

def box27686_21_gram717 : Tree 12 := .split 0 0x0 3 7 (41735373854520) box27686_21_gram718 box27686_21_gram729
private theorem box27686_21_gram717_checked : box27686_21_gram717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram716_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram717_run box27686_21_gram717_left_eq box27686_21_gram717_right_eq box27686_21_gram718_checked box27686_21_gram729_checked

private theorem box27686_21_gram746_run : box27686_21_gram716_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram716_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram716_right

private def box27686_21_gram746_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram716_right 0 0 3 7 (41735373854520) false).map Grid.toRows)
private def box27686_21_gram746_left : Option (Grid 12) := box27686_21_gram746_leftRows.map Grid.ofRows
private theorem box27686_21_gram746_left_eq : splitChild? row27686Orientation.signs box27686_21_gram716_right 0 0 3 7 (41735373854520) false = box27686_21_gram746_left := by decide +kernel

private def box27686_21_gram746_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram716_right 0 0 3 7 (41735373854520) true).map Grid.toRows)
private def box27686_21_gram746_right : Option (Grid 12) := box27686_21_gram746_rightRows.map Grid.ofRows
private theorem box27686_21_gram746_right_eq : splitChild? row27686Orientation.signs box27686_21_gram716_right 0 0 3 7 (41735373854520) true = box27686_21_gram746_right := by decide +kernel

private theorem box27686_21_gram747_run : box27686_21_gram746_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram746_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram746_left

private def box27686_21_gram747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram746_left 0 0 1 10 (93538505663265) false).map Grid.toRows)
private def box27686_21_gram747_left : Option (Grid 12) := box27686_21_gram747_leftRows.map Grid.ofRows
private theorem box27686_21_gram747_left_eq : splitChild? row27686Orientation.signs box27686_21_gram746_left 0 0 1 10 (93538505663265) false = box27686_21_gram747_left := by decide +kernel

private def box27686_21_gram747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram746_left 0 0 1 10 (93538505663265) true).map Grid.toRows)
private def box27686_21_gram747_right : Option (Grid 12) := box27686_21_gram747_rightRows.map Grid.ofRows
private theorem box27686_21_gram747_right_eq : splitChild? row27686Orientation.signs box27686_21_gram746_left 0 0 1 10 (93538505663265) true = box27686_21_gram747_right := by decide +kernel

private theorem box27686_21_gram748_run : box27686_21_gram747_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram747_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram747_left

private def box27686_21_gram748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram747_left 0 0 1 7 (-93538505663266) false).map Grid.toRows)
private def box27686_21_gram748_left : Option (Grid 12) := box27686_21_gram748_leftRows.map Grid.ofRows
private theorem box27686_21_gram748_left_eq : splitChild? row27686Orientation.signs box27686_21_gram747_left 0 0 1 7 (-93538505663266) false = box27686_21_gram748_left := by decide +kernel

private def box27686_21_gram748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram747_left 0 0 1 7 (-93538505663266) true).map Grid.toRows)
private def box27686_21_gram748_right : Option (Grid 12) := box27686_21_gram748_rightRows.map Grid.ofRows
private theorem box27686_21_gram748_right_eq : splitChild? row27686Orientation.signs box27686_21_gram747_left 0 0 1 7 (-93538505663266) true = box27686_21_gram748_right := by decide +kernel

private def box27686_21_gram749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram748_left.bind (run row27686Orientation.signs 15 0x81748490984084a7807387a187a3a341403184934371435154a1a4717031))).map Grid.toRows)
private def box27686_21_gram749_run0 : Option (Grid 12) := box27686_21_gram749_run0Rows.map Grid.ofRows
private theorem box27686_21_gram749_run0_eq : (box27686_21_gram748_left.bind (run row27686Orientation.signs 15 0x81748490984084a7807387a187a3a341403184934371435154a1a4717031)) = box27686_21_gram749_run0 := by decide +kernel

private theorem box27686_21_gram749_run : box27686_21_gram748_left.bind (run row27686Orientation.signs 15 0x81748490984084a7807387a187a3a341403184934371435154a1a4717031) = box27686_21_gram749_run0 :=
  box27686_21_gram749_run0_eq

def box27686_21_gram749 : Tree 12 := .close 15 0x81748490984084a7807387a187a3a341403184934371435154a1a4717031
private theorem box27686_21_gram749_checked : box27686_21_gram749.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram748_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram749_run (by decide +kernel)

private def box27686_21_gram750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram748_right.bind (run row27686Orientation.signs 32 0xa871874184908190981071949174978390839173807387a18091819091809810917497839840807387a18471403184a7817387a14371437587a375a154a1a471a3717031))).map Grid.toRows)
private def box27686_21_gram750_run0 : Option (Grid 12) := box27686_21_gram750_run0Rows.map Grid.ofRows
private theorem box27686_21_gram750_run0_eq : (box27686_21_gram748_right.bind (run row27686Orientation.signs 32 0xa871874184908190981071949174978390839173807387a18091819091809810917497839840807387a18471403184a7817387a14371437587a375a154a1a471a3717031)) = box27686_21_gram750_run0 := by decide +kernel

private def box27686_21_gram750_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram750_run0.bind (run row27686Orientation.signs 2 0xa8718741))).map Grid.toRows)
private def box27686_21_gram750_run32 : Option (Grid 12) := box27686_21_gram750_run32Rows.map Grid.ofRows
private theorem box27686_21_gram750_run32_eq : (box27686_21_gram750_run0.bind (run row27686Orientation.signs 2 0xa8718741)) = box27686_21_gram750_run32 := by decide +kernel

private theorem box27686_21_gram750_run : box27686_21_gram748_right.bind (run row27686Orientation.signs 34 0xa871874184908190981071949174978390839173807387a18091819091809810917497839840807387a18471403184a7817387a14371437587a375a154a1a471a3717031) = box27686_21_gram750_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa871874184908190981071949174978390839173807387a18091819091809810917497839840807387a18471403184a7817387a14371437587a375a154a1a471a3717031 box27686_21_gram750_run0_eq (box27686_21_gram750_run32_eq)

def box27686_21_gram750 : Tree 12 := .close 34 0xa871874184908190981071949174978390839173807387a18091819091809810917497839840807387a18471403184a7817387a14371437587a375a154a1a471a3717031
private theorem box27686_21_gram750_checked : box27686_21_gram750.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram748_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram750_run (by decide +kernel)

def box27686_21_gram748 : Tree 12 := .split 0 0x0 1 7 (-93538505663266) box27686_21_gram749 box27686_21_gram750
private theorem box27686_21_gram748_checked : box27686_21_gram748.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram747_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram748_run box27686_21_gram748_left_eq box27686_21_gram748_right_eq box27686_21_gram749_checked box27686_21_gram750_checked

private theorem box27686_21_gram751_run : box27686_21_gram747_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram747_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram747_right

private def box27686_21_gram751_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram747_right 0 0 1 7 (-93538505663266) false).map Grid.toRows)
private def box27686_21_gram751_left : Option (Grid 12) := box27686_21_gram751_leftRows.map Grid.ofRows
private theorem box27686_21_gram751_left_eq : splitChild? row27686Orientation.signs box27686_21_gram747_right 0 0 1 7 (-93538505663266) false = box27686_21_gram751_left := by decide +kernel

private def box27686_21_gram751_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram747_right 0 0 1 7 (-93538505663266) true).map Grid.toRows)
private def box27686_21_gram751_right : Option (Grid 12) := box27686_21_gram751_rightRows.map Grid.ofRows
private theorem box27686_21_gram751_right_eq : splitChild? row27686Orientation.signs box27686_21_gram747_right 0 0 1 7 (-93538505663266) true = box27686_21_gram751_right := by decide +kernel

private def box27686_21_gram752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram751_left.bind (run row27686Orientation.signs 9 0x87a3a3415041403143714351a94154a1a471))).map Grid.toRows)
private def box27686_21_gram752_run0 : Option (Grid 12) := box27686_21_gram752_run0Rows.map Grid.ofRows
private theorem box27686_21_gram752_run0_eq : (box27686_21_gram751_left.bind (run row27686Orientation.signs 9 0x87a3a3415041403143714351a94154a1a471)) = box27686_21_gram752_run0 := by decide +kernel

private theorem box27686_21_gram752_run : box27686_21_gram751_left.bind (run row27686Orientation.signs 9 0x87a3a3415041403143714351a94154a1a471) = box27686_21_gram752_run0 :=
  box27686_21_gram752_run0_eq

private def box27686_21_gram752_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram752_run0 0 0 3 7 (29869923550216) false).map Grid.toRows)
private def box27686_21_gram752_left : Option (Grid 12) := box27686_21_gram752_leftRows.map Grid.ofRows
private theorem box27686_21_gram752_left_eq : splitChild? row27686Orientation.signs box27686_21_gram752_run0 0 0 3 7 (29869923550216) false = box27686_21_gram752_left := by decide +kernel

private def box27686_21_gram752_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram752_run0 0 0 3 7 (29869923550216) true).map Grid.toRows)
private def box27686_21_gram752_right : Option (Grid 12) := box27686_21_gram752_rightRows.map Grid.ofRows
private theorem box27686_21_gram752_right_eq : splitChild? row27686Orientation.signs box27686_21_gram752_run0 0 0 3 7 (29869923550216) true = box27686_21_gram752_right := by decide +kernel

private def box27686_21_gram753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram752_left.bind (run row27686Orientation.signs 18 0x978387a1973181909810917497839840847184a0807387a1a05184a787a38493a0737031))).map Grid.toRows)
private def box27686_21_gram753_run0 : Option (Grid 12) := box27686_21_gram753_run0Rows.map Grid.ofRows
private theorem box27686_21_gram753_run0_eq : (box27686_21_gram752_left.bind (run row27686Orientation.signs 18 0x978387a1973181909810917497839840847184a0807387a1a05184a787a38493a0737031)) = box27686_21_gram753_run0 := by decide +kernel

private theorem box27686_21_gram753_run : box27686_21_gram752_left.bind (run row27686Orientation.signs 18 0x978387a1973181909810917497839840847184a0807387a1a05184a787a38493a0737031) = box27686_21_gram753_run0 :=
  box27686_21_gram753_run0_eq

def box27686_21_gram753 : Tree 12 := .close 18 0x978387a1973181909810917497839840847184a0807387a1a05184a787a38493a0737031
private theorem box27686_21_gram753_checked : box27686_21_gram753.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram752_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram753_run (by decide +kernel)

private def box27686_21_gram754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram752_right.bind (run row27686Orientation.signs 28 0xa981a971973181909174978398739173807387a198a09870a940974087a3a983a0738073a051a34197314031983087a38073914343717031))).map Grid.toRows)
private def box27686_21_gram754_run0 : Option (Grid 12) := box27686_21_gram754_run0Rows.map Grid.ofRows
private theorem box27686_21_gram754_run0_eq : (box27686_21_gram752_right.bind (run row27686Orientation.signs 28 0xa981a971973181909174978398739173807387a198a09870a940974087a3a983a0738073a051a34197314031983087a38073914343717031)) = box27686_21_gram754_run0 := by decide +kernel

private theorem box27686_21_gram754_run : box27686_21_gram752_right.bind (run row27686Orientation.signs 28 0xa981a971973181909174978398739173807387a198a09870a940974087a3a983a0738073a051a34197314031983087a38073914343717031) = box27686_21_gram754_run0 :=
  box27686_21_gram754_run0_eq

def box27686_21_gram754 : Tree 12 := .close 28 0xa981a971973181909174978398739173807387a198a09870a940974087a3a983a0738073a051a34197314031983087a38073914343717031
private theorem box27686_21_gram754_checked : box27686_21_gram754.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram752_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram754_run (by decide +kernel)

def box27686_21_gram752 : Tree 12 := .split 9 0x87a3a3415041403143714351a94154a1a471 3 7 (29869923550216) box27686_21_gram753 box27686_21_gram754
private theorem box27686_21_gram752_checked : box27686_21_gram752.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram751_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram752_run box27686_21_gram752_left_eq box27686_21_gram752_right_eq box27686_21_gram753_checked box27686_21_gram754_checked

private def box27686_21_gram755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram751_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471))).map Grid.toRows)
private def box27686_21_gram755_run0 : Option (Grid 12) := box27686_21_gram755_run0Rows.map Grid.ofRows
private theorem box27686_21_gram755_run0_eq : (box27686_21_gram751_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471)) = box27686_21_gram755_run0 := by decide +kernel

private theorem box27686_21_gram755_run : box27686_21_gram751_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471) = box27686_21_gram755_run0 :=
  box27686_21_gram755_run0_eq

private def box27686_21_gram755_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram755_run0 0 0 3 7 (29869923550216) false).map Grid.toRows)
private def box27686_21_gram755_left : Option (Grid 12) := box27686_21_gram755_leftRows.map Grid.ofRows
private theorem box27686_21_gram755_left_eq : splitChild? row27686Orientation.signs box27686_21_gram755_run0 0 0 3 7 (29869923550216) false = box27686_21_gram755_left := by decide +kernel

private def box27686_21_gram755_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram755_run0 0 0 3 7 (29869923550216) true).map Grid.toRows)
private def box27686_21_gram755_right : Option (Grid 12) := box27686_21_gram755_rightRows.map Grid.ofRows
private theorem box27686_21_gram755_right_eq : splitChild? row27686Orientation.signs box27686_21_gram755_run0 0 0 3 7 (29869923550216) true = box27686_21_gram755_right := by decide +kernel

private def box27686_21_gram756_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram755_left.bind (run row27686Orientation.signs 15 0x984084939840849398108473807387a1a341403187a39143a37143717031))).map Grid.toRows)
private def box27686_21_gram756_run0 : Option (Grid 12) := box27686_21_gram756_run0Rows.map Grid.ofRows
private theorem box27686_21_gram756_run0_eq : (box27686_21_gram755_left.bind (run row27686Orientation.signs 15 0x984084939840849398108473807387a1a341403187a39143a37143717031)) = box27686_21_gram756_run0 := by decide +kernel

private theorem box27686_21_gram756_run : box27686_21_gram755_left.bind (run row27686Orientation.signs 15 0x984084939840849398108473807387a1a341403187a39143a37143717031) = box27686_21_gram756_run0 :=
  box27686_21_gram756_run0_eq

private def box27686_21_gram756_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram756_run0 0 0 1 7 (-82107188418115) false).map Grid.toRows)
private def box27686_21_gram756_left : Option (Grid 12) := box27686_21_gram756_leftRows.map Grid.ofRows
private theorem box27686_21_gram756_left_eq : splitChild? row27686Orientation.signs box27686_21_gram756_run0 0 0 1 7 (-82107188418115) false = box27686_21_gram756_left := by decide +kernel

private def box27686_21_gram756_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram756_run0 0 0 1 7 (-82107188418115) true).map Grid.toRows)
private def box27686_21_gram756_right : Option (Grid 12) := box27686_21_gram756_rightRows.map Grid.ofRows
private theorem box27686_21_gram756_right_eq : splitChild? row27686Orientation.signs box27686_21_gram756_run0 0 0 1 7 (-82107188418115) true = box27686_21_gram756_right := by decide +kernel

private def box27686_21_gram757_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram756_left.bind (run row27686Orientation.signs 24 0xa084a07380738091a34184a0a490a9409140a09491748493a98397834031981087a3a07380739143a471a37143717031))).map Grid.toRows)
private def box27686_21_gram757_run0 : Option (Grid 12) := box27686_21_gram757_run0Rows.map Grid.ofRows
private theorem box27686_21_gram757_run0_eq : (box27686_21_gram756_left.bind (run row27686Orientation.signs 24 0xa084a07380738091a34184a0a490a9409140a09491748493a98397834031981087a3a07380739143a471a37143717031)) = box27686_21_gram757_run0 := by decide +kernel

private theorem box27686_21_gram757_run : box27686_21_gram756_left.bind (run row27686Orientation.signs 24 0xa084a07380738091a34184a0a490a9409140a09491748493a98397834031981087a3a07380739143a471a37143717031) = box27686_21_gram757_run0 :=
  box27686_21_gram757_run0_eq

def box27686_21_gram757 : Tree 12 := .close 24 0xa084a07380738091a34184a0a490a9409140a09491748493a98397834031981087a3a07380739143a471a37143717031
private theorem box27686_21_gram757_checked : box27686_21_gram757.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram756_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram757_run (by decide +kernel)

private def box27686_21_gram758_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram756_right.bind (run row27686Orientation.signs 32 0x93a8a387a974a9839783987387a1a48187419731a38791749783817387a184718741817387a187418493817384718741981087a3849384738173914387a1a471a3714371))).map Grid.toRows)
private def box27686_21_gram758_run0 : Option (Grid 12) := box27686_21_gram758_run0Rows.map Grid.ofRows
private theorem box27686_21_gram758_run0_eq : (box27686_21_gram756_right.bind (run row27686Orientation.signs 32 0x93a8a387a974a9839783987387a1a48187419731a38791749783817387a184718741817387a187418493817384718741981087a3849384738173914387a1a471a3714371)) = box27686_21_gram758_run0 := by decide +kernel

private def box27686_21_gram758_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram758_run0.bind (run row27686Orientation.signs 2 0x93a8a387))).map Grid.toRows)
private def box27686_21_gram758_run32 : Option (Grid 12) := box27686_21_gram758_run32Rows.map Grid.ofRows
private theorem box27686_21_gram758_run32_eq : (box27686_21_gram758_run0.bind (run row27686Orientation.signs 2 0x93a8a387)) = box27686_21_gram758_run32 := by decide +kernel

private theorem box27686_21_gram758_run : box27686_21_gram756_right.bind (run row27686Orientation.signs 34 0x93a8a387a974a9839783987387a1a48187419731a38791749783817387a184718741817387a187418493817384718741981087a3849384738173914387a1a471a3714371) = box27686_21_gram758_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x93a8a387a974a9839783987387a1a48187419731a38791749783817387a184718741817387a187418493817384718741981087a3849384738173914387a1a471a3714371 box27686_21_gram758_run0_eq (box27686_21_gram758_run32_eq)

def box27686_21_gram758 : Tree 12 := .close 34 0x93a8a387a974a9839783987387a1a48187419731a38791749783817387a184718741817387a187418493817384718741981087a3849384738173914387a1a471a3714371
private theorem box27686_21_gram758_checked : box27686_21_gram758.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram756_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram758_run (by decide +kernel)

def box27686_21_gram756 : Tree 12 := .split 15 0x984084939840849398108473807387a1a341403187a39143a37143717031 1 7 (-82107188418115) box27686_21_gram757 box27686_21_gram758
private theorem box27686_21_gram756_checked : box27686_21_gram756.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram755_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram756_run box27686_21_gram756_left_eq box27686_21_gram756_right_eq box27686_21_gram757_checked box27686_21_gram758_checked

private def box27686_21_gram759_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram755_right.bind (run row27686Orientation.signs 21 0x9810917497839810917497839810917497839840849398408473807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_21_gram759_run0 : Option (Grid 12) := box27686_21_gram759_run0Rows.map Grid.ofRows
private theorem box27686_21_gram759_run0_eq : (box27686_21_gram755_right.bind (run row27686Orientation.signs 21 0x9810917497839810917497839810917497839840849398408473807387a1403187a38493a37143717031)) = box27686_21_gram759_run0 := by decide +kernel

private theorem box27686_21_gram759_run : box27686_21_gram755_right.bind (run row27686Orientation.signs 21 0x9810917497839810917497839810917497839840849398408473807387a1403187a38493a37143717031) = box27686_21_gram759_run0 :=
  box27686_21_gram759_run0_eq

private def box27686_21_gram759_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram759_run0 0 0 1 7 (-82107188418115) false).map Grid.toRows)
private def box27686_21_gram759_left : Option (Grid 12) := box27686_21_gram759_leftRows.map Grid.ofRows
private theorem box27686_21_gram759_left_eq : splitChild? row27686Orientation.signs box27686_21_gram759_run0 0 0 1 7 (-82107188418115) false = box27686_21_gram759_left := by decide +kernel

private def box27686_21_gram759_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram759_run0 0 0 1 7 (-82107188418115) true).map Grid.toRows)
private def box27686_21_gram759_right : Option (Grid 12) := box27686_21_gram759_rightRows.map Grid.ofRows
private theorem box27686_21_gram759_right_eq : splitChild? row27686Orientation.signs box27686_21_gram759_run0 0 0 1 7 (-82107188418115) true = box27686_21_gram759_right := by decide +kernel

private def box27686_21_gram760_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram759_left.bind (run row27686Orientation.signs 17 0xa084a083a07380738091847187414031917484939783917387a1a471a37143717031))).map Grid.toRows)
private def box27686_21_gram760_run0 : Option (Grid 12) := box27686_21_gram760_run0Rows.map Grid.ofRows
private theorem box27686_21_gram760_run0_eq : (box27686_21_gram759_left.bind (run row27686Orientation.signs 17 0xa084a083a07380738091847187414031917484939783917387a1a471a37143717031)) = box27686_21_gram760_run0 := by decide +kernel

private theorem box27686_21_gram760_run : box27686_21_gram759_left.bind (run row27686Orientation.signs 17 0xa084a083a07380738091847187414031917484939783917387a1a471a37143717031) = box27686_21_gram760_run0 :=
  box27686_21_gram760_run0_eq

def box27686_21_gram760 : Tree 12 := .close 17 0xa084a083a07380738091847187414031917484939783917387a1a471a37143717031
private theorem box27686_21_gram760_checked : box27686_21_gram760.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram759_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram760_run (by decide +kernel)

private def box27686_21_gram761_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram759_right.bind (run row27686Orientation.signs 29 0x87a1874184908190981091749783807387a180919031914091749783817387a18741817384718741403184a087a38493a0738073a37143717031))).map Grid.toRows)
private def box27686_21_gram761_run0 : Option (Grid 12) := box27686_21_gram761_run0Rows.map Grid.ofRows
private theorem box27686_21_gram761_run0_eq : (box27686_21_gram759_right.bind (run row27686Orientation.signs 29 0x87a1874184908190981091749783807387a180919031914091749783817387a18741817384718741403184a087a38493a0738073a37143717031)) = box27686_21_gram761_run0 := by decide +kernel

private theorem box27686_21_gram761_run : box27686_21_gram759_right.bind (run row27686Orientation.signs 29 0x87a1874184908190981091749783807387a180919031914091749783817387a18741817384718741403184a087a38493a0738073a37143717031) = box27686_21_gram761_run0 :=
  box27686_21_gram761_run0_eq

def box27686_21_gram761 : Tree 12 := .close 29 0x87a1874184908190981091749783807387a180919031914091749783817387a18741817384718741403184a087a38493a0738073a37143717031
private theorem box27686_21_gram761_checked : box27686_21_gram761.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram759_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram761_run (by decide +kernel)

def box27686_21_gram759 : Tree 12 := .split 21 0x9810917497839810917497839810917497839840849398408473807387a1403187a38493a37143717031 1 7 (-82107188418115) box27686_21_gram760 box27686_21_gram761
private theorem box27686_21_gram759_checked : box27686_21_gram759.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram755_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram759_run box27686_21_gram759_left_eq box27686_21_gram759_right_eq box27686_21_gram760_checked box27686_21_gram761_checked

def box27686_21_gram755 : Tree 12 := .split 6 0xa3414371437575a154a1a471 3 7 (29869923550216) box27686_21_gram756 box27686_21_gram759
private theorem box27686_21_gram755_checked : box27686_21_gram755.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram751_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram755_run box27686_21_gram755_left_eq box27686_21_gram755_right_eq box27686_21_gram756_checked box27686_21_gram759_checked

def box27686_21_gram751 : Tree 12 := .split 0 0x0 1 7 (-93538505663266) box27686_21_gram752 box27686_21_gram755
private theorem box27686_21_gram751_checked : box27686_21_gram751.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram747_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram751_run box27686_21_gram751_left_eq box27686_21_gram751_right_eq box27686_21_gram752_checked box27686_21_gram755_checked

def box27686_21_gram747 : Tree 12 := .split 0 0x0 1 10 (93538505663265) box27686_21_gram748 box27686_21_gram751
private theorem box27686_21_gram747_checked : box27686_21_gram747.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram746_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram747_run box27686_21_gram747_left_eq box27686_21_gram747_right_eq box27686_21_gram748_checked box27686_21_gram751_checked

private theorem box27686_21_gram762_run : box27686_21_gram746_right.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram746_right :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram746_right

private def box27686_21_gram762_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram746_right 0 0 1 10 (93538505663265) false).map Grid.toRows)
private def box27686_21_gram762_left : Option (Grid 12) := box27686_21_gram762_leftRows.map Grid.ofRows
private theorem box27686_21_gram762_left_eq : splitChild? row27686Orientation.signs box27686_21_gram746_right 0 0 1 10 (93538505663265) false = box27686_21_gram762_left := by decide +kernel

private def box27686_21_gram762_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram746_right 0 0 1 10 (93538505663265) true).map Grid.toRows)
private def box27686_21_gram762_right : Option (Grid 12) := box27686_21_gram762_rightRows.map Grid.ofRows
private theorem box27686_21_gram762_right_eq : splitChild? row27686Orientation.signs box27686_21_gram746_right 0 0 1 10 (93538505663265) true = box27686_21_gram762_right := by decide +kernel

private theorem box27686_21_gram763_run : box27686_21_gram762_left.bind (run row27686Orientation.signs 0 0x0) = box27686_21_gram762_left :=
  run_from_zero row27686Orientation.signs 0 box27686_21_gram762_left

private def box27686_21_gram763_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram762_left 0 0 1 7 (-93538505663266) false).map Grid.toRows)
private def box27686_21_gram763_left : Option (Grid 12) := box27686_21_gram763_leftRows.map Grid.ofRows
private theorem box27686_21_gram763_left_eq : splitChild? row27686Orientation.signs box27686_21_gram762_left 0 0 1 7 (-93538505663266) false = box27686_21_gram763_left := by decide +kernel

private def box27686_21_gram763_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram762_left 0 0 1 7 (-93538505663266) true).map Grid.toRows)
private def box27686_21_gram763_right : Option (Grid 12) := box27686_21_gram763_rightRows.map Grid.ofRows
private theorem box27686_21_gram763_right_eq : splitChild? row27686Orientation.signs box27686_21_gram762_left 0 0 1 7 (-93538505663266) true = box27686_21_gram763_right := by decide +kernel

private def box27686_21_gram764_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram763_left.bind (run row27686Orientation.signs 14 0x81748490983084a7807387a187a3a34184934371435154a1a4717031))).map Grid.toRows)
private def box27686_21_gram764_run0 : Option (Grid 12) := box27686_21_gram764_run0Rows.map Grid.ofRows
private theorem box27686_21_gram764_run0_eq : (box27686_21_gram763_left.bind (run row27686Orientation.signs 14 0x81748490983084a7807387a187a3a34184934371435154a1a4717031)) = box27686_21_gram764_run0 := by decide +kernel

private theorem box27686_21_gram764_run : box27686_21_gram763_left.bind (run row27686Orientation.signs 14 0x81748490983084a7807387a187a3a34184934371435154a1a4717031) = box27686_21_gram764_run0 :=
  box27686_21_gram764_run0_eq

def box27686_21_gram764 : Tree 12 := .close 14 0x81748490983084a7807387a187a3a34184934371435154a1a4717031
private theorem box27686_21_gram764_checked : box27686_21_gram764.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram763_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram764_run (by decide +kernel)

private def box27686_21_gram765_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram763_right.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_21_gram765_run0 : Option (Grid 12) := box27686_21_gram765_run0Rows.map Grid.ofRows
private theorem box27686_21_gram765_run0_eq : (box27686_21_gram763_right.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_21_gram765_run0 := by decide +kernel

private theorem box27686_21_gram765_run : box27686_21_gram763_right.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_21_gram765_run0 :=
  box27686_21_gram765_run0_eq

private def box27686_21_gram765_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram765_run0 0 0 3 7 (53600824158824) false).map Grid.toRows)
private def box27686_21_gram765_left : Option (Grid 12) := box27686_21_gram765_leftRows.map Grid.ofRows
private theorem box27686_21_gram765_left_eq : splitChild? row27686Orientation.signs box27686_21_gram765_run0 0 0 3 7 (53600824158824) false = box27686_21_gram765_left := by decide +kernel

private def box27686_21_gram765_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram765_run0 0 0 3 7 (53600824158824) true).map Grid.toRows)
private def box27686_21_gram765_right : Option (Grid 12) := box27686_21_gram765_rightRows.map Grid.ofRows
private theorem box27686_21_gram765_right_eq : splitChild? row27686Orientation.signs box27686_21_gram765_run0 0 0 3 7 (53600824158824) true = box27686_21_gram765_right := by decide +kernel

private def box27686_21_gram766_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram765_left.bind (run row27686Orientation.signs 15 0xa1848174a48184718490984084a7807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_21_gram766_run0 : Option (Grid 12) := box27686_21_gram766_run0Rows.map Grid.ofRows
private theorem box27686_21_gram766_run0_eq : (box27686_21_gram765_left.bind (run row27686Orientation.signs 15 0xa1848174a48184718490984084a7807387a1403187a38493a37143717031)) = box27686_21_gram766_run0 := by decide +kernel

private theorem box27686_21_gram766_run : box27686_21_gram765_left.bind (run row27686Orientation.signs 15 0xa1848174a48184718490984084a7807387a1403187a38493a37143717031) = box27686_21_gram766_run0 :=
  box27686_21_gram766_run0_eq

def box27686_21_gram766 : Tree 12 := .close 15 0xa1848174a48184718490984084a7807387a1403187a38493a37143717031
private theorem box27686_21_gram766_checked : box27686_21_gram766.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram765_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram766_run (by decide +kernel)

private def box27686_21_gram767_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram765_right.bind (run row27686Orientation.signs 16 0xa1848174a481847184a084909830a073807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_21_gram767_run0 : Option (Grid 12) := box27686_21_gram767_run0Rows.map Grid.ofRows
private theorem box27686_21_gram767_run0_eq : (box27686_21_gram765_right.bind (run row27686Orientation.signs 16 0xa1848174a481847184a084909830a073807387a1403187a38493a37143717031)) = box27686_21_gram767_run0 := by decide +kernel

private theorem box27686_21_gram767_run : box27686_21_gram765_right.bind (run row27686Orientation.signs 16 0xa1848174a481847184a084909830a073807387a1403187a38493a37143717031) = box27686_21_gram767_run0 :=
  box27686_21_gram767_run0_eq

def box27686_21_gram767 : Tree 12 := .close 16 0xa1848174a481847184a084909830a073807387a1403187a38493a37143717031
private theorem box27686_21_gram767_checked : box27686_21_gram767.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram765_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram767_run (by decide +kernel)

def box27686_21_gram765 : Tree 12 := .split 3 0x435154a1a471 3 7 (53600824158824) box27686_21_gram766 box27686_21_gram767
private theorem box27686_21_gram765_checked : box27686_21_gram765.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram763_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram765_run box27686_21_gram765_left_eq box27686_21_gram765_right_eq box27686_21_gram766_checked box27686_21_gram767_checked

def box27686_21_gram763 : Tree 12 := .split 0 0x0 1 7 (-93538505663266) box27686_21_gram764 box27686_21_gram765
private theorem box27686_21_gram763_checked : box27686_21_gram763.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram762_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram763_run box27686_21_gram763_left_eq box27686_21_gram763_right_eq box27686_21_gram764_checked box27686_21_gram765_checked

private def box27686_21_gram768_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram762_right.bind (run row27686Orientation.signs 2 0xa941a471))).map Grid.toRows)
private def box27686_21_gram768_run0 : Option (Grid 12) := box27686_21_gram768_run0Rows.map Grid.ofRows
private theorem box27686_21_gram768_run0_eq : (box27686_21_gram762_right.bind (run row27686Orientation.signs 2 0xa941a471)) = box27686_21_gram768_run0 := by decide +kernel

private theorem box27686_21_gram768_run : box27686_21_gram762_right.bind (run row27686Orientation.signs 2 0xa941a471) = box27686_21_gram768_run0 :=
  box27686_21_gram768_run0_eq

private def box27686_21_gram768_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram768_run0 0 0 1 7 (-93538505663266) false).map Grid.toRows)
private def box27686_21_gram768_left : Option (Grid 12) := box27686_21_gram768_leftRows.map Grid.ofRows
private theorem box27686_21_gram768_left_eq : splitChild? row27686Orientation.signs box27686_21_gram768_run0 0 0 1 7 (-93538505663266) false = box27686_21_gram768_left := by decide +kernel

private def box27686_21_gram768_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram768_run0 0 0 1 7 (-93538505663266) true).map Grid.toRows)
private def box27686_21_gram768_right : Option (Grid 12) := box27686_21_gram768_rightRows.map Grid.ofRows
private theorem box27686_21_gram768_right_eq : splitChild? row27686Orientation.signs box27686_21_gram768_run0 0 0 1 7 (-93538505663266) true = box27686_21_gram768_right := by decide +kernel

private def box27686_21_gram769_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram768_left.bind (run row27686Orientation.signs 5 0x437575a154a1a4719731))).map Grid.toRows)
private def box27686_21_gram769_run0 : Option (Grid 12) := box27686_21_gram769_run0Rows.map Grid.ofRows
private theorem box27686_21_gram769_run0_eq : (box27686_21_gram768_left.bind (run row27686Orientation.signs 5 0x437575a154a1a4719731)) = box27686_21_gram769_run0 := by decide +kernel

private theorem box27686_21_gram769_run : box27686_21_gram768_left.bind (run row27686Orientation.signs 5 0x437575a154a1a4719731) = box27686_21_gram769_run0 :=
  box27686_21_gram769_run0_eq

private def box27686_21_gram769_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram769_run0 0 0 3 7 (53600824158824) false).map Grid.toRows)
private def box27686_21_gram769_left : Option (Grid 12) := box27686_21_gram769_leftRows.map Grid.ofRows
private theorem box27686_21_gram769_left_eq : splitChild? row27686Orientation.signs box27686_21_gram769_run0 0 0 3 7 (53600824158824) false = box27686_21_gram769_left := by decide +kernel

private def box27686_21_gram769_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram769_run0 0 0 3 7 (53600824158824) true).map Grid.toRows)
private def box27686_21_gram769_right : Option (Grid 12) := box27686_21_gram769_rightRows.map Grid.ofRows
private theorem box27686_21_gram769_right_eq : splitChild? row27686Orientation.signs box27686_21_gram769_run0 0 0 3 7 (53600824158824) true = box27686_21_gram769_right := by decide +kernel

private def box27686_21_gram770_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram769_left.bind (run row27686Orientation.signs 25 0x71a881a771948193978398739173874184a084909810917484939783807387a19871974087a39173a073a341403143717031))).map Grid.toRows)
private def box27686_21_gram770_run0 : Option (Grid 12) := box27686_21_gram770_run0Rows.map Grid.ofRows
private theorem box27686_21_gram770_run0_eq : (box27686_21_gram769_left.bind (run row27686Orientation.signs 25 0x71a881a771948193978398739173874184a084909810917484939783807387a19871974087a39173a073a341403143717031)) = box27686_21_gram770_run0 := by decide +kernel

private theorem box27686_21_gram770_run : box27686_21_gram769_left.bind (run row27686Orientation.signs 25 0x71a881a771948193978398739173874184a084909810917484939783807387a19871974087a39173a073a341403143717031) = box27686_21_gram770_run0 :=
  box27686_21_gram770_run0_eq

def box27686_21_gram770 : Tree 12 := .close 25 0x71a881a771948193978398739173874184a084909810917484939783807387a19871974087a39173a073a341403143717031
private theorem box27686_21_gram770_checked : box27686_21_gram770.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram769_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram770_run (by decide +kernel)

private def box27686_21_gram771_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram769_right.bind (run row27686Orientation.signs 5 0x97404031507343717031))).map Grid.toRows)
private def box27686_21_gram771_run0 : Option (Grid 12) := box27686_21_gram771_run0Rows.map Grid.ofRows
private theorem box27686_21_gram771_run0_eq : (box27686_21_gram769_right.bind (run row27686Orientation.signs 5 0x97404031507343717031)) = box27686_21_gram771_run0 := by decide +kernel

private theorem box27686_21_gram771_run : box27686_21_gram769_right.bind (run row27686Orientation.signs 5 0x97404031507343717031) = box27686_21_gram771_run0 :=
  box27686_21_gram771_run0_eq

private def box27686_21_gram771_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram771_run0 0 0 1 10 (104969822908416) false).map Grid.toRows)
private def box27686_21_gram771_left : Option (Grid 12) := box27686_21_gram771_leftRows.map Grid.ofRows
private theorem box27686_21_gram771_left_eq : splitChild? row27686Orientation.signs box27686_21_gram771_run0 0 0 1 10 (104969822908416) false = box27686_21_gram771_left := by decide +kernel

private def box27686_21_gram771_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram771_run0 0 0 1 10 (104969822908416) true).map Grid.toRows)
private def box27686_21_gram771_right : Option (Grid 12) := box27686_21_gram771_rightRows.map Grid.ofRows
private theorem box27686_21_gram771_right_eq : splitChild? row27686Orientation.signs box27686_21_gram771_run0 0 0 1 10 (104969822908416) true = box27686_21_gram771_right := by decide +kernel

private def box27686_21_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram771_left.bind (run row27686Orientation.signs 11 0x90a8a983807387a19870a94087a380a3a073a051a341))).map Grid.toRows)
private def box27686_21_gram772_run0 : Option (Grid 12) := box27686_21_gram772_run0Rows.map Grid.ofRows
private theorem box27686_21_gram772_run0_eq : (box27686_21_gram771_left.bind (run row27686Orientation.signs 11 0x90a8a983807387a19870a94087a380a3a073a051a341)) = box27686_21_gram772_run0 := by decide +kernel

private theorem box27686_21_gram772_run : box27686_21_gram771_left.bind (run row27686Orientation.signs 11 0x90a8a983807387a19870a94087a380a3a073a051a341) = box27686_21_gram772_run0 :=
  box27686_21_gram772_run0_eq

def box27686_21_gram772 : Tree 12 := .close 11 0x90a8a983807387a19870a94087a380a3a073a051a341
private theorem box27686_21_gram772_checked : box27686_21_gram772.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram771_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram772_run (by decide +kernel)

private def box27686_21_gram773_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram771_right.bind (run row27686Orientation.signs 25 0xa0949074a983978387a1a34198a0a490a940984084a587a38493a98385734351a341987087a380a3a07354a1a471a051a341))).map Grid.toRows)
private def box27686_21_gram773_run0 : Option (Grid 12) := box27686_21_gram773_run0Rows.map Grid.ofRows
private theorem box27686_21_gram773_run0_eq : (box27686_21_gram771_right.bind (run row27686Orientation.signs 25 0xa0949074a983978387a1a34198a0a490a940984084a587a38493a98385734351a341987087a380a3a07354a1a471a051a341)) = box27686_21_gram773_run0 := by decide +kernel

private theorem box27686_21_gram773_run : box27686_21_gram771_right.bind (run row27686Orientation.signs 25 0xa0949074a983978387a1a34198a0a490a940984084a587a38493a98385734351a341987087a380a3a07354a1a471a051a341) = box27686_21_gram773_run0 :=
  box27686_21_gram773_run0_eq

def box27686_21_gram773 : Tree 12 := .close 25 0xa0949074a983978387a1a34198a0a490a940984084a587a38493a98385734351a341987087a380a3a07354a1a471a051a341
private theorem box27686_21_gram773_checked : box27686_21_gram773.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram771_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram773_run (by decide +kernel)

def box27686_21_gram771 : Tree 12 := .split 5 0x97404031507343717031 1 10 (104969822908416) box27686_21_gram772 box27686_21_gram773
private theorem box27686_21_gram771_checked : box27686_21_gram771.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram769_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram771_run box27686_21_gram771_left_eq box27686_21_gram771_right_eq box27686_21_gram772_checked box27686_21_gram773_checked

def box27686_21_gram769 : Tree 12 := .split 5 0x437575a154a1a4719731 3 7 (53600824158824) box27686_21_gram770 box27686_21_gram771
private theorem box27686_21_gram769_checked : box27686_21_gram769.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram768_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram769_run box27686_21_gram769_left_eq box27686_21_gram769_right_eq box27686_21_gram770_checked box27686_21_gram771_checked

private def box27686_21_gram774_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram768_right.bind (run row27686Orientation.signs 5 0x954143a754a1a471a371))).map Grid.toRows)
private def box27686_21_gram774_run0 : Option (Grid 12) := box27686_21_gram774_run0Rows.map Grid.ofRows
private theorem box27686_21_gram774_run0_eq : (box27686_21_gram768_right.bind (run row27686Orientation.signs 5 0x954143a754a1a471a371)) = box27686_21_gram774_run0 := by decide +kernel

private theorem box27686_21_gram774_run : box27686_21_gram768_right.bind (run row27686Orientation.signs 5 0x954143a754a1a471a371) = box27686_21_gram774_run0 :=
  box27686_21_gram774_run0_eq

private def box27686_21_gram774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram774_run0 0 0 3 7 (53600824158824) false).map Grid.toRows)
private def box27686_21_gram774_left : Option (Grid 12) := box27686_21_gram774_leftRows.map Grid.ofRows
private theorem box27686_21_gram774_left_eq : splitChild? row27686Orientation.signs box27686_21_gram774_run0 0 0 3 7 (53600824158824) false = box27686_21_gram774_left := by decide +kernel

private def box27686_21_gram774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram774_run0 0 0 3 7 (53600824158824) true).map Grid.toRows)
private def box27686_21_gram774_right : Option (Grid 12) := box27686_21_gram774_rightRows.map Grid.ofRows
private theorem box27686_21_gram774_right_eq : splitChild? row27686Orientation.signs box27686_21_gram774_run0 0 0 3 7 (53600824158824) true = box27686_21_gram774_right := by decide +kernel

private def box27686_21_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram774_left.bind (run row27686Orientation.signs 32 0xa87187418490819071949174978398739173807387a1809197319031917481939783987387a18193987391738741973198109174849397839840849384a098308430807387a187a3a073a3414031a37143717031))).map Grid.toRows)
private def box27686_21_gram775_run0 : Option (Grid 12) := box27686_21_gram775_run0Rows.map Grid.ofRows
private theorem box27686_21_gram775_run0_eq : (box27686_21_gram774_left.bind (run row27686Orientation.signs 32 0xa87187418490819071949174978398739173807387a1809197319031917481939783987387a18193987391738741973198109174849397839840849384a098308430807387a187a3a073a3414031a37143717031)) = box27686_21_gram775_run0 := by decide +kernel

private def box27686_21_gram775_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram775_run0.bind (run row27686Orientation.signs 10 0xa871874184908190719491749783987391738073))).map Grid.toRows)
private def box27686_21_gram775_run32 : Option (Grid 12) := box27686_21_gram775_run32Rows.map Grid.ofRows
private theorem box27686_21_gram775_run32_eq : (box27686_21_gram775_run0.bind (run row27686Orientation.signs 10 0xa871874184908190719491749783987391738073)) = box27686_21_gram775_run32 := by decide +kernel

private theorem box27686_21_gram775_run : box27686_21_gram774_left.bind (run row27686Orientation.signs 42 0xa87187418490819071949174978398739173807387a1809197319031917481939783987387a18193987391738741973198109174849397839840849384a098308430807387a187a3a073a3414031a37143717031) = box27686_21_gram775_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xa87187418490819071949174978398739173807387a1809197319031917481939783987387a18193987391738741973198109174849397839840849384a098308430807387a187a3a073a3414031a37143717031 box27686_21_gram775_run0_eq (box27686_21_gram775_run32_eq)

def box27686_21_gram775 : Tree 12 := .close 42 0xa87187418490819071949174978398739173807387a1809197319031917481939783987387a18193987391738741973198109174849397839840849384a098308430807387a187a3a073a3414031a37143717031
private theorem box27686_21_gram775_checked : box27686_21_gram775.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram774_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram775_run (by decide +kernel)

private def box27686_21_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram774_right.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_21_gram776_run0 : Option (Grid 12) := box27686_21_gram776_run0Rows.map Grid.ofRows
private theorem box27686_21_gram776_run0_eq : (box27686_21_gram774_right.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_21_gram776_run0 := by decide +kernel

private theorem box27686_21_gram776_run : box27686_21_gram774_right.bind (run row27686Orientation.signs 2 0x40314371) = box27686_21_gram776_run0 :=
  box27686_21_gram776_run0_eq

private def box27686_21_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram776_run0 0 0 1 7 (-82107188418115) false).map Grid.toRows)
private def box27686_21_gram776_left : Option (Grid 12) := box27686_21_gram776_leftRows.map Grid.ofRows
private theorem box27686_21_gram776_left_eq : splitChild? row27686Orientation.signs box27686_21_gram776_run0 0 0 1 7 (-82107188418115) false = box27686_21_gram776_left := by decide +kernel

private def box27686_21_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram776_run0 0 0 1 7 (-82107188418115) true).map Grid.toRows)
private def box27686_21_gram776_right : Option (Grid 12) := box27686_21_gram776_rightRows.map Grid.ofRows
private theorem box27686_21_gram776_right_eq : splitChild? row27686Orientation.signs box27686_21_gram776_run0 0 0 1 7 (-82107188418115) true = box27686_21_gram776_right := by decide +kernel

private def box27686_21_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram776_left.bind (run row27686Orientation.signs 24 0x10a991a490a4a094a08491748493a9839783a073807387a19871a341a940974087a3a0739143a471a371437197317031))).map Grid.toRows)
private def box27686_21_gram777_run0 : Option (Grid 12) := box27686_21_gram777_run0Rows.map Grid.ofRows
private theorem box27686_21_gram777_run0_eq : (box27686_21_gram776_left.bind (run row27686Orientation.signs 24 0x10a991a490a4a094a08491748493a9839783a073807387a19871a341a940974087a3a0739143a471a371437197317031)) = box27686_21_gram777_run0 := by decide +kernel

private theorem box27686_21_gram777_run : box27686_21_gram776_left.bind (run row27686Orientation.signs 24 0x10a991a490a4a094a08491748493a9839783a073807387a19871a341a940974087a3a0739143a471a371437197317031) = box27686_21_gram777_run0 :=
  box27686_21_gram777_run0_eq

def box27686_21_gram777 : Tree 12 := .close 24 0x10a991a490a4a094a08491748493a9839783a073807387a19871a341a940974087a3a0739143a471a371437197317031
private theorem box27686_21_gram777_checked : box27686_21_gram777.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram776_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram777_run (by decide +kernel)

private def box27686_21_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram776_right.bind (run row27686Orientation.signs 23 0x817487a184938193987391739740981091749783807387a198714031974087a397539543914375a1a37143717031))).map Grid.toRows)
private def box27686_21_gram778_run0 : Option (Grid 12) := box27686_21_gram778_run0Rows.map Grid.ofRows
private theorem box27686_21_gram778_run0_eq : (box27686_21_gram776_right.bind (run row27686Orientation.signs 23 0x817487a184938193987391739740981091749783807387a198714031974087a397539543914375a1a37143717031)) = box27686_21_gram778_run0 := by decide +kernel

private theorem box27686_21_gram778_run : box27686_21_gram776_right.bind (run row27686Orientation.signs 23 0x817487a184938193987391739740981091749783807387a198714031974087a397539543914375a1a37143717031) = box27686_21_gram778_run0 :=
  box27686_21_gram778_run0_eq

def box27686_21_gram778 : Tree 12 := .close 23 0x817487a184938193987391739740981091749783807387a198714031974087a397539543914375a1a37143717031
private theorem box27686_21_gram778_checked : box27686_21_gram778.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram776_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram778_run (by decide +kernel)

def box27686_21_gram776 : Tree 12 := .split 2 0x40314371 1 7 (-82107188418115) box27686_21_gram777 box27686_21_gram778
private theorem box27686_21_gram776_checked : box27686_21_gram776.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram774_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram776_run box27686_21_gram776_left_eq box27686_21_gram776_right_eq box27686_21_gram777_checked box27686_21_gram778_checked

def box27686_21_gram774 : Tree 12 := .split 5 0x954143a754a1a471a371 3 7 (53600824158824) box27686_21_gram775 box27686_21_gram776
private theorem box27686_21_gram774_checked : box27686_21_gram774.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram768_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram774_run box27686_21_gram774_left_eq box27686_21_gram774_right_eq box27686_21_gram775_checked box27686_21_gram776_checked

def box27686_21_gram768 : Tree 12 := .split 2 0xa941a471 1 7 (-93538505663266) box27686_21_gram769 box27686_21_gram774
private theorem box27686_21_gram768_checked : box27686_21_gram768.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram762_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram768_run box27686_21_gram768_left_eq box27686_21_gram768_right_eq box27686_21_gram769_checked box27686_21_gram774_checked

def box27686_21_gram762 : Tree 12 := .split 0 0x0 1 10 (93538505663265) box27686_21_gram763 box27686_21_gram768
private theorem box27686_21_gram762_checked : box27686_21_gram762.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram746_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram762_run box27686_21_gram762_left_eq box27686_21_gram762_right_eq box27686_21_gram763_checked box27686_21_gram768_checked

def box27686_21_gram746 : Tree 12 := .split 0 0x0 3 7 (41735373854520) box27686_21_gram747 box27686_21_gram762
private theorem box27686_21_gram746_checked : box27686_21_gram746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram716_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram746_run box27686_21_gram746_left_eq box27686_21_gram746_right_eq box27686_21_gram747_checked box27686_21_gram762_checked

def box27686_21_gram716 : Tree 12 := .split 0 0x0 1 10 (70675871172963) box27686_21_gram717 box27686_21_gram746
theorem box27686_21_gram716_checked : box27686_21_gram716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram715_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram716_run box27686_21_gram716_left_eq box27686_21_gram716_right_eq box27686_21_gram717_checked box27686_21_gram746_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
