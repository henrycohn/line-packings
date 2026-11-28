module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_2_gram334_run : box27686_2_gram333_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram333_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram333_left

private def box27686_2_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram333_left 0 0 1 10 (62096059921958) false).map Grid.toRows)
private def box27686_2_gram334_left : Option (Grid 12) := box27686_2_gram334_leftRows.map Grid.ofRows
private theorem box27686_2_gram334_left_eq : splitChild? row27686Orientation.signs box27686_2_gram333_left 0 0 1 10 (62096059921958) false = box27686_2_gram334_left := by decide +kernel

private def box27686_2_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram333_left 0 0 1 10 (62096059921958) true).map Grid.toRows)
private def box27686_2_gram334_right : Option (Grid 12) := box27686_2_gram334_rightRows.map Grid.ofRows
private theorem box27686_2_gram334_right_eq : splitChild? row27686Orientation.signs box27686_2_gram333_left 0 0 1 10 (62096059921958) true = box27686_2_gram334_right := by decide +kernel

private theorem box27686_2_gram335_run : box27686_2_gram334_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram334_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram334_left

private def box27686_2_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram334_left 0 0 3 7 (34518578818362) false).map Grid.toRows)
private def box27686_2_gram335_left : Option (Grid 12) := box27686_2_gram335_leftRows.map Grid.ofRows
private theorem box27686_2_gram335_left_eq : splitChild? row27686Orientation.signs box27686_2_gram334_left 0 0 3 7 (34518578818362) false = box27686_2_gram335_left := by decide +kernel

private def box27686_2_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram334_left 0 0 3 7 (34518578818362) true).map Grid.toRows)
private def box27686_2_gram335_right : Option (Grid 12) := box27686_2_gram335_rightRows.map Grid.ofRows
private theorem box27686_2_gram335_right_eq : splitChild? row27686Orientation.signs box27686_2_gram334_left 0 0 3 7 (34518578818362) true = box27686_2_gram335_right := by decide +kernel

private theorem box27686_2_gram336_run : box27686_2_gram335_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram335_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram335_left

private def box27686_2_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram335_left 0 0 1 7 (-85803722768117) false).map Grid.toRows)
private def box27686_2_gram336_left : Option (Grid 12) := box27686_2_gram336_leftRows.map Grid.ofRows
private theorem box27686_2_gram336_left_eq : splitChild? row27686Orientation.signs box27686_2_gram335_left 0 0 1 7 (-85803722768117) false = box27686_2_gram336_left := by decide +kernel

private def box27686_2_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram335_left 0 0 1 7 (-85803722768117) true).map Grid.toRows)
private def box27686_2_gram336_right : Option (Grid 12) := box27686_2_gram336_rightRows.map Grid.ofRows
private theorem box27686_2_gram336_right_eq : splitChild? row27686Orientation.signs box27686_2_gram335_left 0 0 1 7 (-85803722768117) true = box27686_2_gram336_right := by decide +kernel

private def box27686_2_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram336_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_2_gram337_run0 : Option (Grid 12) := box27686_2_gram337_run0Rows.map Grid.ofRows
private theorem box27686_2_gram337_run0_eq : (box27686_2_gram336_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_2_gram337_run0 := by decide +kernel

private theorem box27686_2_gram337_run : box27686_2_gram336_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_2_gram337_run0 :=
  box27686_2_gram337_run0_eq

private def box27686_2_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram337_run0 0 0 1 10 (38388397075799) false).map Grid.toRows)
private def box27686_2_gram337_left : Option (Grid 12) := box27686_2_gram337_leftRows.map Grid.ofRows
private theorem box27686_2_gram337_left_eq : splitChild? row27686Orientation.signs box27686_2_gram337_run0 0 0 1 10 (38388397075799) false = box27686_2_gram337_left := by decide +kernel

private def box27686_2_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram337_run0 0 0 1 10 (38388397075799) true).map Grid.toRows)
private def box27686_2_gram337_right : Option (Grid 12) := box27686_2_gram337_rightRows.map Grid.ofRows
private theorem box27686_2_gram337_right_eq : splitChild? row27686Orientation.signs box27686_2_gram337_run0 0 0 1 10 (38388397075799) true = box27686_2_gram337_right := by decide +kernel

private def box27686_2_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram337_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_2_gram338_run0 : Option (Grid 12) := box27686_2_gram338_run0Rows.map Grid.ofRows
private theorem box27686_2_gram338_run0_eq : (box27686_2_gram337_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471)) = box27686_2_gram338_run0 := by decide +kernel

private theorem box27686_2_gram338_run : box27686_2_gram337_left.bind (run row27686Orientation.signs 7 0x84909840983084a7807387a1a471) = box27686_2_gram338_run0 :=
  box27686_2_gram338_run0_eq

def box27686_2_gram338 : Tree 12 := .close 7 0x84909840983084a7807387a1a471
private theorem box27686_2_gram338_checked : box27686_2_gram338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram337_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram338_run (by decide +kernel)

private def box27686_2_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram337_right.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471))).map Grid.toRows)
private def box27686_2_gram339_run0 : Option (Grid 12) := box27686_2_gram339_run0Rows.map Grid.ofRows
private theorem box27686_2_gram339_run0_eq : (box27686_2_gram337_right.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471)) = box27686_2_gram339_run0 := by decide +kernel

private theorem box27686_2_gram339_run : box27686_2_gram337_right.bind (run row27686Orientation.signs 8 0x874184909840983084a7807387a1a471) = box27686_2_gram339_run0 :=
  box27686_2_gram339_run0_eq

def box27686_2_gram339 : Tree 12 := .close 8 0x874184909840983084a7807387a1a471
private theorem box27686_2_gram339_checked : box27686_2_gram339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram337_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram339_run (by decide +kernel)

def box27686_2_gram337 : Tree 12 := .split 2 0x84717031 1 10 (38388397075799) box27686_2_gram338 box27686_2_gram339
private theorem box27686_2_gram337_checked : box27686_2_gram337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram336_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram337_run box27686_2_gram337_left_eq box27686_2_gram337_right_eq box27686_2_gram338_checked box27686_2_gram339_checked

private def box27686_2_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram336_right.bind (run row27686Orientation.signs 11 0x87a187418490984084a78173807387a1a47184717031))).map Grid.toRows)
private def box27686_2_gram340_run0 : Option (Grid 12) := box27686_2_gram340_run0Rows.map Grid.ofRows
private theorem box27686_2_gram340_run0_eq : (box27686_2_gram336_right.bind (run row27686Orientation.signs 11 0x87a187418490984084a78173807387a1a47184717031)) = box27686_2_gram340_run0 := by decide +kernel

private theorem box27686_2_gram340_run : box27686_2_gram336_right.bind (run row27686Orientation.signs 11 0x87a187418490984084a78173807387a1a47184717031) = box27686_2_gram340_run0 :=
  box27686_2_gram340_run0_eq

def box27686_2_gram340 : Tree 12 := .close 11 0x87a187418490984084a78173807387a1a47184717031
private theorem box27686_2_gram340_checked : box27686_2_gram340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram336_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram340_run (by decide +kernel)

def box27686_2_gram336 : Tree 12 := .split 0 0x0 1 7 (-85803722768117) box27686_2_gram337 box27686_2_gram340
private theorem box27686_2_gram336_checked : box27686_2_gram336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram335_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram336_run box27686_2_gram336_left_eq box27686_2_gram336_right_eq box27686_2_gram337_checked box27686_2_gram340_checked

private theorem box27686_2_gram341_run : box27686_2_gram335_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram335_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram335_right

private def box27686_2_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram335_right 0 0 1 7 (-85803722768117) false).map Grid.toRows)
private def box27686_2_gram341_left : Option (Grid 12) := box27686_2_gram341_leftRows.map Grid.ofRows
private theorem box27686_2_gram341_left_eq : splitChild? row27686Orientation.signs box27686_2_gram335_right 0 0 1 7 (-85803722768117) false = box27686_2_gram341_left := by decide +kernel

private def box27686_2_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram335_right 0 0 1 7 (-85803722768117) true).map Grid.toRows)
private def box27686_2_gram341_right : Option (Grid 12) := box27686_2_gram341_rightRows.map Grid.ofRows
private theorem box27686_2_gram341_right_eq : splitChild? row27686Orientation.signs box27686_2_gram335_right 0 0 1 7 (-85803722768117) true = box27686_2_gram341_right := by decide +kernel

private def box27686_2_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram341_left.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_2_gram342_run0 : Option (Grid 12) := box27686_2_gram342_run0Rows.map Grid.ofRows
private theorem box27686_2_gram342_run0_eq : (box27686_2_gram341_left.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_2_gram342_run0 := by decide +kernel

private theorem box27686_2_gram342_run : box27686_2_gram341_left.bind (run row27686Orientation.signs 2 0x84717031) = box27686_2_gram342_run0 :=
  box27686_2_gram342_run0_eq

private def box27686_2_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram342_run0 0 0 1 10 (38388397075799) false).map Grid.toRows)
private def box27686_2_gram342_left : Option (Grid 12) := box27686_2_gram342_leftRows.map Grid.ofRows
private theorem box27686_2_gram342_left_eq : splitChild? row27686Orientation.signs box27686_2_gram342_run0 0 0 1 10 (38388397075799) false = box27686_2_gram342_left := by decide +kernel

private def box27686_2_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram342_run0 0 0 1 10 (38388397075799) true).map Grid.toRows)
private def box27686_2_gram342_right : Option (Grid 12) := box27686_2_gram342_rightRows.map Grid.ofRows
private theorem box27686_2_gram342_right_eq : splitChild? row27686Orientation.signs box27686_2_gram342_run0 0 0 1 10 (38388397075799) true = box27686_2_gram342_right := by decide +kernel

private def box27686_2_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram342_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471))).map Grid.toRows)
private def box27686_2_gram343_run0 : Option (Grid 12) := box27686_2_gram343_run0Rows.map Grid.ofRows
private theorem box27686_2_gram343_run0_eq : (box27686_2_gram342_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471)) = box27686_2_gram343_run0 := by decide +kernel

private theorem box27686_2_gram343_run : box27686_2_gram342_left.bind (run row27686Orientation.signs 6 0x8490983084a7807387a1a471) = box27686_2_gram343_run0 :=
  box27686_2_gram343_run0_eq

def box27686_2_gram343 : Tree 12 := .close 6 0x8490983084a7807387a1a471
private theorem box27686_2_gram343_checked : box27686_2_gram343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram342_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram343_run (by decide +kernel)

private def box27686_2_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram342_right.bind (run row27686Orientation.signs 7 0x87418490983084a7807387a1a471))).map Grid.toRows)
private def box27686_2_gram344_run0 : Option (Grid 12) := box27686_2_gram344_run0Rows.map Grid.ofRows
private theorem box27686_2_gram344_run0_eq : (box27686_2_gram342_right.bind (run row27686Orientation.signs 7 0x87418490983084a7807387a1a471)) = box27686_2_gram344_run0 := by decide +kernel

private theorem box27686_2_gram344_run : box27686_2_gram342_right.bind (run row27686Orientation.signs 7 0x87418490983084a7807387a1a471) = box27686_2_gram344_run0 :=
  box27686_2_gram344_run0_eq

def box27686_2_gram344 : Tree 12 := .close 7 0x87418490983084a7807387a1a471
private theorem box27686_2_gram344_checked : box27686_2_gram344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram342_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram344_run (by decide +kernel)

def box27686_2_gram342 : Tree 12 := .split 2 0x84717031 1 10 (38388397075799) box27686_2_gram343 box27686_2_gram344
private theorem box27686_2_gram342_checked : box27686_2_gram342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram341_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram342_run box27686_2_gram342_left_eq box27686_2_gram342_right_eq box27686_2_gram343_checked box27686_2_gram344_checked

private def box27686_2_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram341_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031))).map Grid.toRows)
private def box27686_2_gram345_run0 : Option (Grid 12) := box27686_2_gram345_run0Rows.map Grid.ofRows
private theorem box27686_2_gram345_run0_eq : (box27686_2_gram341_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031)) = box27686_2_gram345_run0 := by decide +kernel

private theorem box27686_2_gram345_run : box27686_2_gram341_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a1a47184717031) = box27686_2_gram345_run0 :=
  box27686_2_gram345_run0_eq

def box27686_2_gram345 : Tree 12 := .close 9 0x87418490984084a7807387a1a47184717031
private theorem box27686_2_gram345_checked : box27686_2_gram345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram341_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram345_run (by decide +kernel)

def box27686_2_gram341 : Tree 12 := .split 0 0x0 1 7 (-85803722768117) box27686_2_gram342 box27686_2_gram345
private theorem box27686_2_gram341_checked : box27686_2_gram341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram335_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram341_run box27686_2_gram341_left_eq box27686_2_gram341_right_eq box27686_2_gram342_checked box27686_2_gram345_checked

def box27686_2_gram335 : Tree 12 := .split 0 0x0 3 7 (34518578818362) box27686_2_gram336 box27686_2_gram341
private theorem box27686_2_gram335_checked : box27686_2_gram335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram334_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram335_run box27686_2_gram335_left_eq box27686_2_gram335_right_eq box27686_2_gram336_checked box27686_2_gram341_checked

private def box27686_2_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram334_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_2_gram346_run0 : Option (Grid 12) := box27686_2_gram346_run0Rows.map Grid.ofRows
private theorem box27686_2_gram346_run0_eq : (box27686_2_gram334_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_2_gram346_run0 := by decide +kernel

private theorem box27686_2_gram346_run : box27686_2_gram334_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_2_gram346_run0 :=
  box27686_2_gram346_run0_eq

private def box27686_2_gram346_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram346_run0 0 0 3 7 (34518578818362) false).map Grid.toRows)
private def box27686_2_gram346_left : Option (Grid 12) := box27686_2_gram346_leftRows.map Grid.ofRows
private theorem box27686_2_gram346_left_eq : splitChild? row27686Orientation.signs box27686_2_gram346_run0 0 0 3 7 (34518578818362) false = box27686_2_gram346_left := by decide +kernel

private def box27686_2_gram346_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram346_run0 0 0 3 7 (34518578818362) true).map Grid.toRows)
private def box27686_2_gram346_right : Option (Grid 12) := box27686_2_gram346_rightRows.map Grid.ofRows
private theorem box27686_2_gram346_right_eq : splitChild? row27686Orientation.signs box27686_2_gram346_run0 0 0 3 7 (34518578818362) true = box27686_2_gram346_right := by decide +kernel

private theorem box27686_2_gram347_run : box27686_2_gram346_left.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram346_left :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram346_left

private def box27686_2_gram347_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram346_left 0 0 1 7 (-85803722768117) false).map Grid.toRows)
private def box27686_2_gram347_left : Option (Grid 12) := box27686_2_gram347_leftRows.map Grid.ofRows
private theorem box27686_2_gram347_left_eq : splitChild? row27686Orientation.signs box27686_2_gram346_left 0 0 1 7 (-85803722768117) false = box27686_2_gram347_left := by decide +kernel

private def box27686_2_gram347_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram346_left 0 0 1 7 (-85803722768117) true).map Grid.toRows)
private def box27686_2_gram347_right : Option (Grid 12) := box27686_2_gram347_rightRows.map Grid.ofRows
private theorem box27686_2_gram347_right_eq : splitChild? row27686Orientation.signs box27686_2_gram346_left 0 0 1 7 (-85803722768117) true = box27686_2_gram347_right := by decide +kernel

private def box27686_2_gram348_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram347_left.bind (run row27686Orientation.signs 6 0x8493437143515471a3717031))).map Grid.toRows)
private def box27686_2_gram348_run0 : Option (Grid 12) := box27686_2_gram348_run0Rows.map Grid.ofRows
private theorem box27686_2_gram348_run0_eq : (box27686_2_gram347_left.bind (run row27686Orientation.signs 6 0x8493437143515471a3717031)) = box27686_2_gram348_run0 := by decide +kernel

private theorem box27686_2_gram348_run : box27686_2_gram347_left.bind (run row27686Orientation.signs 6 0x8493437143515471a3717031) = box27686_2_gram348_run0 :=
  box27686_2_gram348_run0_eq

private def box27686_2_gram348_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram348_run0 0 0 1 10 (85803722768117) false).map Grid.toRows)
private def box27686_2_gram348_left : Option (Grid 12) := box27686_2_gram348_leftRows.map Grid.ofRows
private theorem box27686_2_gram348_left_eq : splitChild? row27686Orientation.signs box27686_2_gram348_run0 0 0 1 10 (85803722768117) false = box27686_2_gram348_left := by decide +kernel

private def box27686_2_gram348_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram348_run0 0 0 1 10 (85803722768117) true).map Grid.toRows)
private def box27686_2_gram348_right : Option (Grid 12) := box27686_2_gram348_rightRows.map Grid.ofRows
private theorem box27686_2_gram348_right_eq : splitChild? row27686Orientation.signs box27686_2_gram348_run0 0 0 1 10 (85803722768117) true = box27686_2_gram348_right := by decide +kernel

private def box27686_2_gram349_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram348_left.bind (run row27686Orientation.signs 8 0x8741849098408473807387a187a3a371))).map Grid.toRows)
private def box27686_2_gram349_run0 : Option (Grid 12) := box27686_2_gram349_run0Rows.map Grid.ofRows
private theorem box27686_2_gram349_run0_eq : (box27686_2_gram348_left.bind (run row27686Orientation.signs 8 0x8741849098408473807387a187a3a371)) = box27686_2_gram349_run0 := by decide +kernel

private theorem box27686_2_gram349_run : box27686_2_gram348_left.bind (run row27686Orientation.signs 8 0x8741849098408473807387a187a3a371) = box27686_2_gram349_run0 :=
  box27686_2_gram349_run0_eq

def box27686_2_gram349 : Tree 12 := .close 8 0x8741849098408473807387a187a3a371
private theorem box27686_2_gram349_checked : box27686_2_gram349.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram348_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram349_run (by decide +kernel)

private def box27686_2_gram350_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram348_right.bind (run row27686Orientation.signs 12 0x81748490984084a58573807387a187a375a154a1a471a341))).map Grid.toRows)
private def box27686_2_gram350_run0 : Option (Grid 12) := box27686_2_gram350_run0Rows.map Grid.ofRows
private theorem box27686_2_gram350_run0_eq : (box27686_2_gram348_right.bind (run row27686Orientation.signs 12 0x81748490984084a58573807387a187a375a154a1a471a341)) = box27686_2_gram350_run0 := by decide +kernel

private theorem box27686_2_gram350_run : box27686_2_gram348_right.bind (run row27686Orientation.signs 12 0x81748490984084a58573807387a187a375a154a1a471a341) = box27686_2_gram350_run0 :=
  box27686_2_gram350_run0_eq

def box27686_2_gram350 : Tree 12 := .close 12 0x81748490984084a58573807387a187a375a154a1a471a341
private theorem box27686_2_gram350_checked : box27686_2_gram350.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram348_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram350_run (by decide +kernel)

def box27686_2_gram348 : Tree 12 := .split 6 0x8493437143515471a3717031 1 10 (85803722768117) box27686_2_gram349 box27686_2_gram350
private theorem box27686_2_gram348_checked : box27686_2_gram348.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram347_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram348_run box27686_2_gram348_left_eq box27686_2_gram348_right_eq box27686_2_gram349_checked box27686_2_gram350_checked

private def box27686_2_gram351_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram347_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_2_gram351_run0 : Option (Grid 12) := box27686_2_gram351_run0Rows.map Grid.ofRows
private theorem box27686_2_gram351_run0_eq : (box27686_2_gram347_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_2_gram351_run0 := by decide +kernel

private theorem box27686_2_gram351_run : box27686_2_gram347_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_2_gram351_run0 :=
  box27686_2_gram351_run0_eq

private def box27686_2_gram351_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram351_run0 0 0 1 10 (85803722768117) false).map Grid.toRows)
private def box27686_2_gram351_left : Option (Grid 12) := box27686_2_gram351_leftRows.map Grid.ofRows
private theorem box27686_2_gram351_left_eq : splitChild? row27686Orientation.signs box27686_2_gram351_run0 0 0 1 10 (85803722768117) false = box27686_2_gram351_left := by decide +kernel

private def box27686_2_gram351_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram351_run0 0 0 1 10 (85803722768117) true).map Grid.toRows)
private def box27686_2_gram351_right : Option (Grid 12) := box27686_2_gram351_rightRows.map Grid.ofRows
private theorem box27686_2_gram351_right_eq : splitChild? row27686Orientation.signs box27686_2_gram351_run0 0 0 1 10 (85803722768117) true = box27686_2_gram351_right := by decide +kernel

private def box27686_2_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram351_left.bind (run row27686Orientation.signs 12 0x9174978387a1974191809840983084a78173807387a1a471))).map Grid.toRows)
private def box27686_2_gram352_run0 : Option (Grid 12) := box27686_2_gram352_run0Rows.map Grid.ofRows
private theorem box27686_2_gram352_run0_eq : (box27686_2_gram351_left.bind (run row27686Orientation.signs 12 0x9174978387a1974191809840983084a78173807387a1a471)) = box27686_2_gram352_run0 := by decide +kernel

private theorem box27686_2_gram352_run : box27686_2_gram351_left.bind (run row27686Orientation.signs 12 0x9174978387a1974191809840983084a78173807387a1a471) = box27686_2_gram352_run0 :=
  box27686_2_gram352_run0_eq

def box27686_2_gram352 : Tree 12 := .close 12 0x9174978387a1974191809840983084a78173807387a1a471
private theorem box27686_2_gram352_checked : box27686_2_gram352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram351_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram352_run (by decide +kernel)

private def box27686_2_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram351_right.bind (run row27686Orientation.signs 32 0x91749783917397a187a1a981a97181909174978390839173807387a18091981091749783817387a19840981084a58493857381738073914387a153714371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_2_gram353_run0 : Option (Grid 12) := box27686_2_gram353_run0Rows.map Grid.ofRows
private theorem box27686_2_gram353_run0_eq : (box27686_2_gram351_right.bind (run row27686Orientation.signs 32 0x91749783917397a187a1a981a97181909174978390839173807387a18091981091749783817387a19840981084a58493857381738073914387a153714371437587a375a154a1a471a371)) = box27686_2_gram353_run0 := by decide +kernel

private def box27686_2_gram353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram353_run0.bind (run row27686Orientation.signs 5 0x91749783917397a187a1))).map Grid.toRows)
private def box27686_2_gram353_run32 : Option (Grid 12) := box27686_2_gram353_run32Rows.map Grid.ofRows
private theorem box27686_2_gram353_run32_eq : (box27686_2_gram353_run0.bind (run row27686Orientation.signs 5 0x91749783917397a187a1)) = box27686_2_gram353_run32 := by decide +kernel

private theorem box27686_2_gram353_run : box27686_2_gram351_right.bind (run row27686Orientation.signs 37 0x91749783917397a187a1a981a97181909174978390839173807387a18091981091749783817387a19840981084a58493857381738073914387a153714371437587a375a154a1a471a371) = box27686_2_gram353_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x91749783917397a187a1a981a97181909174978390839173807387a18091981091749783817387a19840981084a58493857381738073914387a153714371437587a375a154a1a471a371 box27686_2_gram353_run0_eq (box27686_2_gram353_run32_eq)

def box27686_2_gram353 : Tree 12 := .close 37 0x91749783917397a187a1a981a97181909174978390839173807387a18091981091749783817387a19840981084a58493857381738073914387a153714371437587a375a154a1a471a371
private theorem box27686_2_gram353_checked : box27686_2_gram353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram351_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram353_run (by decide +kernel)

def box27686_2_gram351 : Tree 12 := .split 2 0x84717031 1 10 (85803722768117) box27686_2_gram352 box27686_2_gram353
private theorem box27686_2_gram351_checked : box27686_2_gram351.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram347_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram351_run box27686_2_gram351_left_eq box27686_2_gram351_right_eq box27686_2_gram352_checked box27686_2_gram353_checked

def box27686_2_gram347 : Tree 12 := .split 0 0x0 1 7 (-85803722768117) box27686_2_gram348 box27686_2_gram351
private theorem box27686_2_gram347_checked : box27686_2_gram347.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram346_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram347_run box27686_2_gram347_left_eq box27686_2_gram347_right_eq box27686_2_gram348_checked box27686_2_gram351_checked

private theorem box27686_2_gram354_run : box27686_2_gram346_right.bind (run row27686Orientation.signs 0 0x0) = box27686_2_gram346_right :=
  run_from_zero row27686Orientation.signs 0 box27686_2_gram346_right

private def box27686_2_gram354_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram346_right 0 0 1 7 (-85803722768117) false).map Grid.toRows)
private def box27686_2_gram354_left : Option (Grid 12) := box27686_2_gram354_leftRows.map Grid.ofRows
private theorem box27686_2_gram354_left_eq : splitChild? row27686Orientation.signs box27686_2_gram346_right 0 0 1 7 (-85803722768117) false = box27686_2_gram354_left := by decide +kernel

private def box27686_2_gram354_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram346_right 0 0 1 7 (-85803722768117) true).map Grid.toRows)
private def box27686_2_gram354_right : Option (Grid 12) := box27686_2_gram354_rightRows.map Grid.ofRows
private theorem box27686_2_gram354_right_eq : splitChild? row27686Orientation.signs box27686_2_gram346_right 0 0 1 7 (-85803722768117) true = box27686_2_gram354_right := by decide +kernel

private def box27686_2_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram354_left.bind (run row27686Orientation.signs 6 0x849343714351a47154717031))).map Grid.toRows)
private def box27686_2_gram355_run0 : Option (Grid 12) := box27686_2_gram355_run0Rows.map Grid.ofRows
private theorem box27686_2_gram355_run0_eq : (box27686_2_gram354_left.bind (run row27686Orientation.signs 6 0x849343714351a47154717031)) = box27686_2_gram355_run0 := by decide +kernel

private theorem box27686_2_gram355_run : box27686_2_gram354_left.bind (run row27686Orientation.signs 6 0x849343714351a47154717031) = box27686_2_gram355_run0 :=
  box27686_2_gram355_run0_eq

private def box27686_2_gram355_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram355_run0 0 0 1 10 (85803722768117) false).map Grid.toRows)
private def box27686_2_gram355_left : Option (Grid 12) := box27686_2_gram355_leftRows.map Grid.ofRows
private theorem box27686_2_gram355_left_eq : splitChild? row27686Orientation.signs box27686_2_gram355_run0 0 0 1 10 (85803722768117) false = box27686_2_gram355_left := by decide +kernel

private def box27686_2_gram355_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram355_run0 0 0 1 10 (85803722768117) true).map Grid.toRows)
private def box27686_2_gram355_right : Option (Grid 12) := box27686_2_gram355_rightRows.map Grid.ofRows
private theorem box27686_2_gram355_right_eq : splitChild? row27686Orientation.signs box27686_2_gram355_run0 0 0 1 10 (85803722768117) true = box27686_2_gram355_right := by decide +kernel

private def box27686_2_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram355_left.bind (run row27686Orientation.signs 10 0x874184a084909840a073807387a184a787a3a341))).map Grid.toRows)
private def box27686_2_gram356_run0 : Option (Grid 12) := box27686_2_gram356_run0Rows.map Grid.ofRows
private theorem box27686_2_gram356_run0_eq : (box27686_2_gram355_left.bind (run row27686Orientation.signs 10 0x874184a084909840a073807387a184a787a3a341)) = box27686_2_gram356_run0 := by decide +kernel

private theorem box27686_2_gram356_run : box27686_2_gram355_left.bind (run row27686Orientation.signs 10 0x874184a084909840a073807387a184a787a3a341) = box27686_2_gram356_run0 :=
  box27686_2_gram356_run0_eq

def box27686_2_gram356 : Tree 12 := .close 10 0x874184a084909840a073807387a184a787a3a341
private theorem box27686_2_gram356_checked : box27686_2_gram356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram355_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram356_run (by decide +kernel)

private def box27686_2_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram355_right.bind (run row27686Orientation.signs 10 0x874184a084909830a073807387a184a787a3a341))).map Grid.toRows)
private def box27686_2_gram357_run0 : Option (Grid 12) := box27686_2_gram357_run0Rows.map Grid.ofRows
private theorem box27686_2_gram357_run0_eq : (box27686_2_gram355_right.bind (run row27686Orientation.signs 10 0x874184a084909830a073807387a184a787a3a341)) = box27686_2_gram357_run0 := by decide +kernel

private theorem box27686_2_gram357_run : box27686_2_gram355_right.bind (run row27686Orientation.signs 10 0x874184a084909830a073807387a184a787a3a341) = box27686_2_gram357_run0 :=
  box27686_2_gram357_run0_eq

def box27686_2_gram357 : Tree 12 := .close 10 0x874184a084909830a073807387a184a787a3a341
private theorem box27686_2_gram357_checked : box27686_2_gram357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram355_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram357_run (by decide +kernel)

def box27686_2_gram355 : Tree 12 := .split 6 0x849343714351a47154717031 1 10 (85803722768117) box27686_2_gram356 box27686_2_gram357
private theorem box27686_2_gram355_checked : box27686_2_gram355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram354_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram355_run box27686_2_gram355_left_eq box27686_2_gram355_right_eq box27686_2_gram356_checked box27686_2_gram357_checked

private def box27686_2_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram354_right.bind (run row27686Orientation.signs 3 0x847143717031))).map Grid.toRows)
private def box27686_2_gram358_run0 : Option (Grid 12) := box27686_2_gram358_run0Rows.map Grid.ofRows
private theorem box27686_2_gram358_run0_eq : (box27686_2_gram354_right.bind (run row27686Orientation.signs 3 0x847143717031)) = box27686_2_gram358_run0 := by decide +kernel

private theorem box27686_2_gram358_run : box27686_2_gram354_right.bind (run row27686Orientation.signs 3 0x847143717031) = box27686_2_gram358_run0 :=
  box27686_2_gram358_run0_eq

private def box27686_2_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram358_run0 0 0 1 10 (85803722768117) false).map Grid.toRows)
private def box27686_2_gram358_left : Option (Grid 12) := box27686_2_gram358_leftRows.map Grid.ofRows
private theorem box27686_2_gram358_left_eq : splitChild? row27686Orientation.signs box27686_2_gram358_run0 0 0 1 10 (85803722768117) false = box27686_2_gram358_left := by decide +kernel

private def box27686_2_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram358_run0 0 0 1 10 (85803722768117) true).map Grid.toRows)
private def box27686_2_gram358_right : Option (Grid 12) := box27686_2_gram358_rightRows.map Grid.ofRows
private theorem box27686_2_gram358_right_eq : splitChild? row27686Orientation.signs box27686_2_gram358_run0 0 0 1 10 (85803722768117) true = box27686_2_gram358_right := by decide +kernel

private def box27686_2_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram358_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471))).map Grid.toRows)
private def box27686_2_gram359_run0 : Option (Grid 12) := box27686_2_gram359_run0Rows.map Grid.ofRows
private theorem box27686_2_gram359_run0_eq : (box27686_2_gram358_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471)) = box27686_2_gram359_run0 := by decide +kernel

private theorem box27686_2_gram359_run : box27686_2_gram358_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471) = box27686_2_gram359_run0 :=
  box27686_2_gram359_run0_eq

def box27686_2_gram359 : Tree 12 := .close 7 0x81748490984084a7807387a1a471
private theorem box27686_2_gram359_checked : box27686_2_gram359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram358_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram359_run (by decide +kernel)

private def box27686_2_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram358_right.bind (run row27686Orientation.signs 24 0x7193978387a1874184908190981091749783984084a584938573807387a1547143714031437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_2_gram360_run0 : Option (Grid 12) := box27686_2_gram360_run0Rows.map Grid.ofRows
private theorem box27686_2_gram360_run0_eq : (box27686_2_gram358_right.bind (run row27686Orientation.signs 24 0x7193978387a1874184908190981091749783984084a584938573807387a1547143714031437587a375a154a1a471a371)) = box27686_2_gram360_run0 := by decide +kernel

private theorem box27686_2_gram360_run : box27686_2_gram358_right.bind (run row27686Orientation.signs 24 0x7193978387a1874184908190981091749783984084a584938573807387a1547143714031437587a375a154a1a471a371) = box27686_2_gram360_run0 :=
  box27686_2_gram360_run0_eq

def box27686_2_gram360 : Tree 12 := .close 24 0x7193978387a1874184908190981091749783984084a584938573807387a1547143714031437587a375a154a1a471a371
private theorem box27686_2_gram360_checked : box27686_2_gram360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram358_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram360_run (by decide +kernel)

def box27686_2_gram358 : Tree 12 := .split 3 0x847143717031 1 10 (85803722768117) box27686_2_gram359 box27686_2_gram360
private theorem box27686_2_gram358_checked : box27686_2_gram358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram354_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram358_run box27686_2_gram358_left_eq box27686_2_gram358_right_eq box27686_2_gram359_checked box27686_2_gram360_checked

def box27686_2_gram354 : Tree 12 := .split 0 0x0 1 7 (-85803722768117) box27686_2_gram355 box27686_2_gram358
private theorem box27686_2_gram354_checked : box27686_2_gram354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram346_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram354_run box27686_2_gram354_left_eq box27686_2_gram354_right_eq box27686_2_gram355_checked box27686_2_gram358_checked

def box27686_2_gram346 : Tree 12 := .split 1 0x75a1 3 7 (34518578818362) box27686_2_gram347 box27686_2_gram354
private theorem box27686_2_gram346_checked : box27686_2_gram346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram334_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram346_run box27686_2_gram346_left_eq box27686_2_gram346_right_eq box27686_2_gram347_checked box27686_2_gram354_checked

def box27686_2_gram334 : Tree 12 := .split 0 0x0 1 10 (62096059921958) box27686_2_gram335 box27686_2_gram346
theorem box27686_2_gram334_checked : box27686_2_gram334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram333_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram334_run box27686_2_gram334_left_eq box27686_2_gram334_right_eq box27686_2_gram335_checked box27686_2_gram346_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
