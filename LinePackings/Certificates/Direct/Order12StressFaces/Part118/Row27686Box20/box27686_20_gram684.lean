module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_20_gram684_run : box27686_20_gram683_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram683_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram683_left

private def box27686_20_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram683_left 0 0 1 10 (70221029188514) false).map Grid.toRows)
private def box27686_20_gram684_left : Option (Grid 12) := box27686_20_gram684_leftRows.map Grid.ofRows
private theorem box27686_20_gram684_left_eq : splitChild? row27686Orientation.signs box27686_20_gram683_left 0 0 1 10 (70221029188514) false = box27686_20_gram684_left := by decide +kernel

private def box27686_20_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram683_left 0 0 1 10 (70221029188514) true).map Grid.toRows)
private def box27686_20_gram684_right : Option (Grid 12) := box27686_20_gram684_rightRows.map Grid.ofRows
private theorem box27686_20_gram684_right_eq : splitChild? row27686Orientation.signs box27686_20_gram683_left 0 0 1 10 (70221029188514) true = box27686_20_gram684_right := by decide +kernel

private theorem box27686_20_gram685_run : box27686_20_gram684_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram684_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram684_left

private def box27686_20_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram684_left 0 0 3 7 (41347146304805) false).map Grid.toRows)
private def box27686_20_gram685_left : Option (Grid 12) := box27686_20_gram685_leftRows.map Grid.ofRows
private theorem box27686_20_gram685_left_eq : splitChild? row27686Orientation.signs box27686_20_gram684_left 0 0 3 7 (41347146304805) false = box27686_20_gram685_left := by decide +kernel

private def box27686_20_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram684_left 0 0 3 7 (41347146304805) true).map Grid.toRows)
private def box27686_20_gram685_right : Option (Grid 12) := box27686_20_gram685_rightRows.map Grid.ofRows
private theorem box27686_20_gram685_right_eq : splitChild? row27686Orientation.signs box27686_20_gram684_left 0 0 3 7 (41347146304805) true = box27686_20_gram685_right := by decide +kernel

private theorem box27686_20_gram686_run : box27686_20_gram685_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram685_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram685_left

private def box27686_20_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram685_left 0 0 1 7 (-93128684350647) false).map Grid.toRows)
private def box27686_20_gram686_left : Option (Grid 12) := box27686_20_gram686_leftRows.map Grid.ofRows
private theorem box27686_20_gram686_left_eq : splitChild? row27686Orientation.signs box27686_20_gram685_left 0 0 1 7 (-93128684350647) false = box27686_20_gram686_left := by decide +kernel

private def box27686_20_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram685_left 0 0 1 7 (-93128684350647) true).map Grid.toRows)
private def box27686_20_gram686_right : Option (Grid 12) := box27686_20_gram686_rightRows.map Grid.ofRows
private theorem box27686_20_gram686_right_eq : splitChild? row27686Orientation.signs box27686_20_gram685_left 0 0 1 7 (-93128684350647) true = box27686_20_gram686_right := by decide +kernel

private def box27686_20_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram686_left.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
private def box27686_20_gram687_run0 : Option (Grid 12) := box27686_20_gram687_run0Rows.map Grid.ofRows
private theorem box27686_20_gram687_run0_eq : (box27686_20_gram686_left.bind (run row27686Orientation.signs 1 0x8471)) = box27686_20_gram687_run0 := by decide +kernel

private theorem box27686_20_gram687_run : box27686_20_gram686_left.bind (run row27686Orientation.signs 1 0x8471) = box27686_20_gram687_run0 :=
  box27686_20_gram687_run0_eq

private def box27686_20_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram687_run0 0 0 1 10 (47313374026382) false).map Grid.toRows)
private def box27686_20_gram687_left : Option (Grid 12) := box27686_20_gram687_leftRows.map Grid.ofRows
private theorem box27686_20_gram687_left_eq : splitChild? row27686Orientation.signs box27686_20_gram687_run0 0 0 1 10 (47313374026382) false = box27686_20_gram687_left := by decide +kernel

private def box27686_20_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram687_run0 0 0 1 10 (47313374026382) true).map Grid.toRows)
private def box27686_20_gram687_right : Option (Grid 12) := box27686_20_gram687_rightRows.map Grid.ofRows
private theorem box27686_20_gram687_right_eq : splitChild? row27686Orientation.signs box27686_20_gram687_run0 0 0 1 10 (47313374026382) true = box27686_20_gram687_right := by decide +kernel

private def box27686_20_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram687_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_20_gram688_run0 : Option (Grid 12) := box27686_20_gram688_run0Rows.map Grid.ofRows
private theorem box27686_20_gram688_run0_eq : (box27686_20_gram687_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_20_gram688_run0 := by decide +kernel

private theorem box27686_20_gram688_run : box27686_20_gram687_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_20_gram688_run0 :=
  box27686_20_gram688_run0_eq

private def box27686_20_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram688_run0 0 0 3 7 (29467159600769) false).map Grid.toRows)
private def box27686_20_gram688_left : Option (Grid 12) := box27686_20_gram688_leftRows.map Grid.ofRows
private theorem box27686_20_gram688_left_eq : splitChild? row27686Orientation.signs box27686_20_gram688_run0 0 0 3 7 (29467159600769) false = box27686_20_gram688_left := by decide +kernel

private def box27686_20_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram688_run0 0 0 3 7 (29467159600769) true).map Grid.toRows)
private def box27686_20_gram688_right : Option (Grid 12) := box27686_20_gram688_rightRows.map Grid.ofRows
private theorem box27686_20_gram688_right_eq : splitChild? row27686Orientation.signs box27686_20_gram688_run0 0 0 3 7 (29467159600769) true = box27686_20_gram688_right := by decide +kernel

private def box27686_20_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram688_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_20_gram689_run0 : Option (Grid 12) := box27686_20_gram689_run0Rows.map Grid.ofRows
private theorem box27686_20_gram689_run0_eq : (box27686_20_gram688_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031)) = box27686_20_gram689_run0 := by decide +kernel

private theorem box27686_20_gram689_run : box27686_20_gram688_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031) = box27686_20_gram689_run0 :=
  box27686_20_gram689_run0_eq

def box27686_20_gram689 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a3717031
private theorem box27686_20_gram689_checked : box27686_20_gram689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram688_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram689_run (by decide +kernel)

private def box27686_20_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram688_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_20_gram690_run0 : Option (Grid 12) := box27686_20_gram690_run0Rows.map Grid.ofRows
private theorem box27686_20_gram690_run0_eq : (box27686_20_gram688_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_20_gram690_run0 := by decide +kernel

private theorem box27686_20_gram690_run : box27686_20_gram688_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_20_gram690_run0 :=
  box27686_20_gram690_run0_eq

def box27686_20_gram690 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_20_gram690_checked : box27686_20_gram690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram688_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram690_run (by decide +kernel)

def box27686_20_gram688 : Tree 12 := .split 1 0xa471 3 7 (29467159600769) box27686_20_gram689 box27686_20_gram690
private theorem box27686_20_gram688_checked : box27686_20_gram688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram687_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram688_run box27686_20_gram688_left_eq box27686_20_gram688_right_eq box27686_20_gram689_checked box27686_20_gram690_checked

private def box27686_20_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram687_right.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_20_gram691_run0 : Option (Grid 12) := box27686_20_gram691_run0Rows.map Grid.ofRows
private theorem box27686_20_gram691_run0_eq : (box27686_20_gram687_right.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_20_gram691_run0 := by decide +kernel

private theorem box27686_20_gram691_run : box27686_20_gram687_right.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_20_gram691_run0 :=
  box27686_20_gram691_run0_eq

private def box27686_20_gram691_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram691_run0 0 0 3 7 (29467159600769) false).map Grid.toRows)
private def box27686_20_gram691_left : Option (Grid 12) := box27686_20_gram691_leftRows.map Grid.ofRows
private theorem box27686_20_gram691_left_eq : splitChild? row27686Orientation.signs box27686_20_gram691_run0 0 0 3 7 (29467159600769) false = box27686_20_gram691_left := by decide +kernel

private def box27686_20_gram691_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram691_run0 0 0 3 7 (29467159600769) true).map Grid.toRows)
private def box27686_20_gram691_right : Option (Grid 12) := box27686_20_gram691_rightRows.map Grid.ofRows
private theorem box27686_20_gram691_right_eq : splitChild? row27686Orientation.signs box27686_20_gram691_run0 0 0 3 7 (29467159600769) true = box27686_20_gram691_right := by decide +kernel

private def box27686_20_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram691_left.bind (run row27686Orientation.signs 12 0x87418490984084a78493807387a14371437587a3a3717031))).map Grid.toRows)
private def box27686_20_gram692_run0 : Option (Grid 12) := box27686_20_gram692_run0Rows.map Grid.ofRows
private theorem box27686_20_gram692_run0_eq : (box27686_20_gram691_left.bind (run row27686Orientation.signs 12 0x87418490984084a78493807387a14371437587a3a3717031)) = box27686_20_gram692_run0 := by decide +kernel

private theorem box27686_20_gram692_run : box27686_20_gram691_left.bind (run row27686Orientation.signs 12 0x87418490984084a78493807387a14371437587a3a3717031) = box27686_20_gram692_run0 :=
  box27686_20_gram692_run0_eq

def box27686_20_gram692 : Tree 12 := .close 12 0x87418490984084a78493807387a14371437587a3a3717031
private theorem box27686_20_gram692_checked : box27686_20_gram692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram691_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram692_run (by decide +kernel)

private def box27686_20_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram691_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_20_gram693_run0 : Option (Grid 12) := box27686_20_gram693_run0Rows.map Grid.ofRows
private theorem box27686_20_gram693_run0_eq : (box27686_20_gram691_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_20_gram693_run0 := by decide +kernel

private theorem box27686_20_gram693_run : box27686_20_gram691_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_20_gram693_run0 :=
  box27686_20_gram693_run0_eq

def box27686_20_gram693 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_20_gram693_checked : box27686_20_gram693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram691_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram693_run (by decide +kernel)

def box27686_20_gram691 : Tree 12 := .split 3 0x75a154a1a471 3 7 (29467159600769) box27686_20_gram692 box27686_20_gram693
private theorem box27686_20_gram691_checked : box27686_20_gram691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram687_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram691_run box27686_20_gram691_left_eq box27686_20_gram691_right_eq box27686_20_gram692_checked box27686_20_gram693_checked

def box27686_20_gram687 : Tree 12 := .split 1 0x8471 1 10 (47313374026382) box27686_20_gram688 box27686_20_gram691
private theorem box27686_20_gram687_checked : box27686_20_gram687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram686_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram687_run box27686_20_gram687_left_eq box27686_20_gram687_right_eq box27686_20_gram688_checked box27686_20_gram691_checked

private def box27686_20_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram686_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_20_gram694_run0 : Option (Grid 12) := box27686_20_gram694_run0Rows.map Grid.ofRows
private theorem box27686_20_gram694_run0_eq : (box27686_20_gram686_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_20_gram694_run0 := by decide +kernel

private theorem box27686_20_gram694_run : box27686_20_gram686_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_20_gram694_run0 :=
  box27686_20_gram694_run0_eq

private def box27686_20_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram694_run0 0 0 1 10 (47313374026382) false).map Grid.toRows)
private def box27686_20_gram694_left : Option (Grid 12) := box27686_20_gram694_leftRows.map Grid.ofRows
private theorem box27686_20_gram694_left_eq : splitChild? row27686Orientation.signs box27686_20_gram694_run0 0 0 1 10 (47313374026382) false = box27686_20_gram694_left := by decide +kernel

private def box27686_20_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram694_run0 0 0 1 10 (47313374026382) true).map Grid.toRows)
private def box27686_20_gram694_right : Option (Grid 12) := box27686_20_gram694_rightRows.map Grid.ofRows
private theorem box27686_20_gram694_right_eq : splitChild? row27686Orientation.signs box27686_20_gram694_run0 0 0 1 10 (47313374026382) true = box27686_20_gram694_right := by decide +kernel

private def box27686_20_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram694_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471))).map Grid.toRows)
private def box27686_20_gram695_run0 : Option (Grid 12) := box27686_20_gram695_run0Rows.map Grid.ofRows
private theorem box27686_20_gram695_run0_eq : (box27686_20_gram694_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471)) = box27686_20_gram695_run0 := by decide +kernel

private theorem box27686_20_gram695_run : box27686_20_gram694_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471) = box27686_20_gram695_run0 :=
  box27686_20_gram695_run0_eq

def box27686_20_gram695 : Tree 12 := .close 7 0x81748490984084a7807387a1a471
private theorem box27686_20_gram695_checked : box27686_20_gram695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram694_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram695_run (by decide +kernel)

private def box27686_20_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram694_right.bind (run row27686Orientation.signs 12 0x98108094917497838471984084a7807387a187a3a471a371))).map Grid.toRows)
private def box27686_20_gram696_run0 : Option (Grid 12) := box27686_20_gram696_run0Rows.map Grid.ofRows
private theorem box27686_20_gram696_run0_eq : (box27686_20_gram694_right.bind (run row27686Orientation.signs 12 0x98108094917497838471984084a7807387a187a3a471a371)) = box27686_20_gram696_run0 := by decide +kernel

private theorem box27686_20_gram696_run : box27686_20_gram694_right.bind (run row27686Orientation.signs 12 0x98108094917497838471984084a7807387a187a3a471a371) = box27686_20_gram696_run0 :=
  box27686_20_gram696_run0_eq

def box27686_20_gram696 : Tree 12 := .close 12 0x98108094917497838471984084a7807387a187a3a471a371
private theorem box27686_20_gram696_checked : box27686_20_gram696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram694_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram696_run (by decide +kernel)

def box27686_20_gram694 : Tree 12 := .split 2 0x84717031 1 10 (47313374026382) box27686_20_gram695 box27686_20_gram696
private theorem box27686_20_gram694_checked : box27686_20_gram694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram686_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram694_run box27686_20_gram694_left_eq box27686_20_gram694_right_eq box27686_20_gram695_checked box27686_20_gram696_checked

def box27686_20_gram686 : Tree 12 := .split 0 0x0 1 7 (-93128684350647) box27686_20_gram687 box27686_20_gram694
private theorem box27686_20_gram686_checked : box27686_20_gram686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram685_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram686_run box27686_20_gram686_left_eq box27686_20_gram686_right_eq box27686_20_gram687_checked box27686_20_gram694_checked

private theorem box27686_20_gram697_run : box27686_20_gram685_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram685_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram685_right

private def box27686_20_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram685_right 0 0 1 7 (-93128684350647) false).map Grid.toRows)
private def box27686_20_gram697_left : Option (Grid 12) := box27686_20_gram697_leftRows.map Grid.ofRows
private theorem box27686_20_gram697_left_eq : splitChild? row27686Orientation.signs box27686_20_gram685_right 0 0 1 7 (-93128684350647) false = box27686_20_gram697_left := by decide +kernel

private def box27686_20_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram685_right 0 0 1 7 (-93128684350647) true).map Grid.toRows)
private def box27686_20_gram697_right : Option (Grid 12) := box27686_20_gram697_rightRows.map Grid.ofRows
private theorem box27686_20_gram697_right_eq : splitChild? row27686Orientation.signs box27686_20_gram685_right 0 0 1 7 (-93128684350647) true = box27686_20_gram697_right := by decide +kernel

private def box27686_20_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram697_left.bind (run row27686Orientation.signs 1 0x4371))).map Grid.toRows)
private def box27686_20_gram698_run0 : Option (Grid 12) := box27686_20_gram698_run0Rows.map Grid.ofRows
private theorem box27686_20_gram698_run0_eq : (box27686_20_gram697_left.bind (run row27686Orientation.signs 1 0x4371)) = box27686_20_gram698_run0 := by decide +kernel

private theorem box27686_20_gram698_run : box27686_20_gram697_left.bind (run row27686Orientation.signs 1 0x4371) = box27686_20_gram698_run0 :=
  box27686_20_gram698_run0_eq

private def box27686_20_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram698_run0 0 0 1 10 (47313374026382) false).map Grid.toRows)
private def box27686_20_gram698_left : Option (Grid 12) := box27686_20_gram698_leftRows.map Grid.ofRows
private theorem box27686_20_gram698_left_eq : splitChild? row27686Orientation.signs box27686_20_gram698_run0 0 0 1 10 (47313374026382) false = box27686_20_gram698_left := by decide +kernel

private def box27686_20_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram698_run0 0 0 1 10 (47313374026382) true).map Grid.toRows)
private def box27686_20_gram698_right : Option (Grid 12) := box27686_20_gram698_rightRows.map Grid.ofRows
private theorem box27686_20_gram698_right_eq : splitChild? row27686Orientation.signs box27686_20_gram698_run0 0 0 1 10 (47313374026382) true = box27686_20_gram698_right := by decide +kernel

private def box27686_20_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram698_left.bind (run row27686Orientation.signs 2 0xa341a471))).map Grid.toRows)
private def box27686_20_gram699_run0 : Option (Grid 12) := box27686_20_gram699_run0Rows.map Grid.ofRows
private theorem box27686_20_gram699_run0_eq : (box27686_20_gram698_left.bind (run row27686Orientation.signs 2 0xa341a471)) = box27686_20_gram699_run0 := by decide +kernel

private theorem box27686_20_gram699_run : box27686_20_gram698_left.bind (run row27686Orientation.signs 2 0xa341a471) = box27686_20_gram699_run0 :=
  box27686_20_gram699_run0_eq

private def box27686_20_gram699_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram699_run0 0 0 3 7 (53227133008841) false).map Grid.toRows)
private def box27686_20_gram699_left : Option (Grid 12) := box27686_20_gram699_leftRows.map Grid.ofRows
private theorem box27686_20_gram699_left_eq : splitChild? row27686Orientation.signs box27686_20_gram699_run0 0 0 3 7 (53227133008841) false = box27686_20_gram699_left := by decide +kernel

private def box27686_20_gram699_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram699_run0 0 0 3 7 (53227133008841) true).map Grid.toRows)
private def box27686_20_gram699_right : Option (Grid 12) := box27686_20_gram699_rightRows.map Grid.ofRows
private theorem box27686_20_gram699_right_eq : splitChild? row27686Orientation.signs box27686_20_gram699_run0 0 0 3 7 (53227133008841) true = box27686_20_gram699_right := by decide +kernel

private theorem box27686_20_gram700_run : box27686_20_gram699_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram699_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram699_left

private def box27686_20_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram699_left 0 0 1 7 (-104582511931713) false).map Grid.toRows)
private def box27686_20_gram700_left : Option (Grid 12) := box27686_20_gram700_leftRows.map Grid.ofRows
private theorem box27686_20_gram700_left_eq : splitChild? row27686Orientation.signs box27686_20_gram699_left 0 0 1 7 (-104582511931713) false = box27686_20_gram700_left := by decide +kernel

private def box27686_20_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram699_left 0 0 1 7 (-104582511931713) true).map Grid.toRows)
private def box27686_20_gram700_right : Option (Grid 12) := box27686_20_gram700_rightRows.map Grid.ofRows
private theorem box27686_20_gram700_right_eq : splitChild? row27686Orientation.signs box27686_20_gram699_left 0 0 1 7 (-104582511931713) true = box27686_20_gram700_right := by decide +kernel

private def box27686_20_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram700_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371))).map Grid.toRows)
private def box27686_20_gram701_run0 : Option (Grid 12) := box27686_20_gram701_run0Rows.map Grid.ofRows
private theorem box27686_20_gram701_run0_eq : (box27686_20_gram700_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371)) = box27686_20_gram701_run0 := by decide +kernel

private theorem box27686_20_gram701_run : box27686_20_gram700_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371) = box27686_20_gram701_run0 :=
  box27686_20_gram701_run0_eq

def box27686_20_gram701 : Tree 12 := .close 9 0x987387a19871974187a391739143a3714371
private theorem box27686_20_gram701_checked : box27686_20_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram700_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram701_run (by decide +kernel)

private def box27686_20_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram700_right.bind (run row27686Orientation.signs 9 0x8490981084a78073914387a1a47143717031))).map Grid.toRows)
private def box27686_20_gram702_run0 : Option (Grid 12) := box27686_20_gram702_run0Rows.map Grid.ofRows
private theorem box27686_20_gram702_run0_eq : (box27686_20_gram700_right.bind (run row27686Orientation.signs 9 0x8490981084a78073914387a1a47143717031)) = box27686_20_gram702_run0 := by decide +kernel

private theorem box27686_20_gram702_run : box27686_20_gram700_right.bind (run row27686Orientation.signs 9 0x8490981084a78073914387a1a47143717031) = box27686_20_gram702_run0 :=
  box27686_20_gram702_run0_eq

def box27686_20_gram702 : Tree 12 := .close 9 0x8490981084a78073914387a1a47143717031
private theorem box27686_20_gram702_checked : box27686_20_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram700_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram702_run (by decide +kernel)

def box27686_20_gram700 : Tree 12 := .split 0 0x0 1 7 (-104582511931713) box27686_20_gram701 box27686_20_gram702
private theorem box27686_20_gram700_checked : box27686_20_gram700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram699_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram700_run box27686_20_gram700_left_eq box27686_20_gram700_right_eq box27686_20_gram701_checked box27686_20_gram702_checked

private theorem box27686_20_gram703_run : box27686_20_gram699_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram699_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram699_right

private def box27686_20_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram699_right 0 0 1 7 (-104582511931713) false).map Grid.toRows)
private def box27686_20_gram703_left : Option (Grid 12) := box27686_20_gram703_leftRows.map Grid.ofRows
private theorem box27686_20_gram703_left_eq : splitChild? row27686Orientation.signs box27686_20_gram699_right 0 0 1 7 (-104582511931713) false = box27686_20_gram703_left := by decide +kernel

private def box27686_20_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram699_right 0 0 1 7 (-104582511931713) true).map Grid.toRows)
private def box27686_20_gram703_right : Option (Grid 12) := box27686_20_gram703_rightRows.map Grid.ofRows
private theorem box27686_20_gram703_right_eq : splitChild? row27686Orientation.signs box27686_20_gram699_right 0 0 1 7 (-104582511931713) true = box27686_20_gram703_right := by decide +kernel

private def box27686_20_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram703_left.bind (run row27686Orientation.signs 17 0x987387a19841974184a0984084a787a38493a0839173a0738073a471a37143717031))).map Grid.toRows)
private def box27686_20_gram704_run0 : Option (Grid 12) := box27686_20_gram704_run0Rows.map Grid.ofRows
private theorem box27686_20_gram704_run0_eq : (box27686_20_gram703_left.bind (run row27686Orientation.signs 17 0x987387a19841974184a0984084a787a38493a0839173a0738073a471a37143717031)) = box27686_20_gram704_run0 := by decide +kernel

private theorem box27686_20_gram704_run : box27686_20_gram703_left.bind (run row27686Orientation.signs 17 0x987387a19841974184a0984084a787a38493a0839173a0738073a471a37143717031) = box27686_20_gram704_run0 :=
  box27686_20_gram704_run0_eq

def box27686_20_gram704 : Tree 12 := .close 17 0x987387a19841974184a0984084a787a38493a0839173a0738073a471a37143717031
private theorem box27686_20_gram704_checked : box27686_20_gram704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram703_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram704_run (by decide +kernel)

private def box27686_20_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram703_right.bind (run row27686Orientation.signs 8 0x8490984084a78493807387a1a4717031))).map Grid.toRows)
private def box27686_20_gram705_run0 : Option (Grid 12) := box27686_20_gram705_run0Rows.map Grid.ofRows
private theorem box27686_20_gram705_run0_eq : (box27686_20_gram703_right.bind (run row27686Orientation.signs 8 0x8490984084a78493807387a1a4717031)) = box27686_20_gram705_run0 := by decide +kernel

private theorem box27686_20_gram705_run : box27686_20_gram703_right.bind (run row27686Orientation.signs 8 0x8490984084a78493807387a1a4717031) = box27686_20_gram705_run0 :=
  box27686_20_gram705_run0_eq

def box27686_20_gram705 : Tree 12 := .close 8 0x8490984084a78493807387a1a4717031
private theorem box27686_20_gram705_checked : box27686_20_gram705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram703_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram705_run (by decide +kernel)

def box27686_20_gram703 : Tree 12 := .split 0 0x0 1 7 (-104582511931713) box27686_20_gram704 box27686_20_gram705
private theorem box27686_20_gram703_checked : box27686_20_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram699_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram703_run box27686_20_gram703_left_eq box27686_20_gram703_right_eq box27686_20_gram704_checked box27686_20_gram705_checked

def box27686_20_gram699 : Tree 12 := .split 2 0xa341a471 3 7 (53227133008841) box27686_20_gram700 box27686_20_gram703
private theorem box27686_20_gram699_checked : box27686_20_gram699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram698_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram699_run box27686_20_gram699_left_eq box27686_20_gram699_right_eq box27686_20_gram700_checked box27686_20_gram703_checked

private def box27686_20_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram698_right.bind (run row27686Orientation.signs 3 0xa3418493a471))).map Grid.toRows)
private def box27686_20_gram706_run0 : Option (Grid 12) := box27686_20_gram706_run0Rows.map Grid.ofRows
private theorem box27686_20_gram706_run0_eq : (box27686_20_gram698_right.bind (run row27686Orientation.signs 3 0xa3418493a471)) = box27686_20_gram706_run0 := by decide +kernel

private theorem box27686_20_gram706_run : box27686_20_gram698_right.bind (run row27686Orientation.signs 3 0xa3418493a471) = box27686_20_gram706_run0 :=
  box27686_20_gram706_run0_eq

private def box27686_20_gram706_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram706_run0 0 0 3 7 (53227133008841) false).map Grid.toRows)
private def box27686_20_gram706_left : Option (Grid 12) := box27686_20_gram706_leftRows.map Grid.ofRows
private theorem box27686_20_gram706_left_eq : splitChild? row27686Orientation.signs box27686_20_gram706_run0 0 0 3 7 (53227133008841) false = box27686_20_gram706_left := by decide +kernel

private def box27686_20_gram706_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram706_run0 0 0 3 7 (53227133008841) true).map Grid.toRows)
private def box27686_20_gram706_right : Option (Grid 12) := box27686_20_gram706_rightRows.map Grid.ofRows
private theorem box27686_20_gram706_right_eq : splitChild? row27686Orientation.signs box27686_20_gram706_run0 0 0 3 7 (53227133008841) true = box27686_20_gram706_right := by decide +kernel

private def box27686_20_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram706_left.bind (run row27686Orientation.signs 9 0x87418490983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_20_gram707_run0 : Option (Grid 12) := box27686_20_gram707_run0Rows.map Grid.ofRows
private theorem box27686_20_gram707_run0_eq : (box27686_20_gram706_left.bind (run row27686Orientation.signs 9 0x87418490983084a7807387a187a3a3717031)) = box27686_20_gram707_run0 := by decide +kernel

private theorem box27686_20_gram707_run : box27686_20_gram706_left.bind (run row27686Orientation.signs 9 0x87418490983084a7807387a187a3a3717031) = box27686_20_gram707_run0 :=
  box27686_20_gram707_run0_eq

def box27686_20_gram707 : Tree 12 := .close 9 0x87418490983084a7807387a187a3a3717031
private theorem box27686_20_gram707_checked : box27686_20_gram707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram706_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram707_run (by decide +kernel)

private def box27686_20_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram706_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_20_gram708_run0 : Option (Grid 12) := box27686_20_gram708_run0Rows.map Grid.ofRows
private theorem box27686_20_gram708_run0_eq : (box27686_20_gram706_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_20_gram708_run0 := by decide +kernel

private theorem box27686_20_gram708_run : box27686_20_gram706_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_20_gram708_run0 :=
  box27686_20_gram708_run0_eq

private def box27686_20_gram708_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram708_run0 0 0 1 7 (-104582511931713) false).map Grid.toRows)
private def box27686_20_gram708_left : Option (Grid 12) := box27686_20_gram708_leftRows.map Grid.ofRows
private theorem box27686_20_gram708_left_eq : splitChild? row27686Orientation.signs box27686_20_gram708_run0 0 0 1 7 (-104582511931713) false = box27686_20_gram708_left := by decide +kernel

private def box27686_20_gram708_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram708_run0 0 0 1 7 (-104582511931713) true).map Grid.toRows)
private def box27686_20_gram708_right : Option (Grid 12) := box27686_20_gram708_rightRows.map Grid.ofRows
private theorem box27686_20_gram708_right_eq : splitChild? row27686Orientation.signs box27686_20_gram708_run0 0 0 1 7 (-104582511931713) true = box27686_20_gram708_right := by decide +kernel

private def box27686_20_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram708_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371))).map Grid.toRows)
private def box27686_20_gram709_run0 : Option (Grid 12) := box27686_20_gram709_run0Rows.map Grid.ofRows
private theorem box27686_20_gram709_run0_eq : (box27686_20_gram708_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371)) = box27686_20_gram709_run0 := by decide +kernel

private theorem box27686_20_gram709_run : box27686_20_gram708_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371) = box27686_20_gram709_run0 :=
  box27686_20_gram709_run0_eq

def box27686_20_gram709 : Tree 12 := .close 9 0x987387a19871974187a391739143a3714371
private theorem box27686_20_gram709_checked : box27686_20_gram709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram708_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram709_run (by decide +kernel)

private def box27686_20_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram708_right.bind (run row27686Orientation.signs 10 0xa9839871a9419741a34187a39143a471a3714371))).map Grid.toRows)
private def box27686_20_gram710_run0 : Option (Grid 12) := box27686_20_gram710_run0Rows.map Grid.ofRows
private theorem box27686_20_gram710_run0_eq : (box27686_20_gram708_right.bind (run row27686Orientation.signs 10 0xa9839871a9419741a34187a39143a471a3714371)) = box27686_20_gram710_run0 := by decide +kernel

private theorem box27686_20_gram710_run : box27686_20_gram708_right.bind (run row27686Orientation.signs 10 0xa9839871a9419741a34187a39143a471a3714371) = box27686_20_gram710_run0 :=
  box27686_20_gram710_run0_eq

def box27686_20_gram710 : Tree 12 := .close 10 0xa9839871a9419741a34187a39143a471a3714371
private theorem box27686_20_gram710_checked : box27686_20_gram710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram708_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram710_run (by decide +kernel)

def box27686_20_gram708 : Tree 12 := .split 1 0x9173 1 7 (-104582511931713) box27686_20_gram709 box27686_20_gram710
private theorem box27686_20_gram708_checked : box27686_20_gram708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram706_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram708_run box27686_20_gram708_left_eq box27686_20_gram708_right_eq box27686_20_gram709_checked box27686_20_gram710_checked

def box27686_20_gram706 : Tree 12 := .split 3 0xa3418493a471 3 7 (53227133008841) box27686_20_gram707 box27686_20_gram708
private theorem box27686_20_gram706_checked : box27686_20_gram706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram698_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram706_run box27686_20_gram706_left_eq box27686_20_gram706_right_eq box27686_20_gram707_checked box27686_20_gram708_checked

def box27686_20_gram698 : Tree 12 := .split 1 0x4371 1 10 (47313374026382) box27686_20_gram699 box27686_20_gram706
private theorem box27686_20_gram698_checked : box27686_20_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram697_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram698_run box27686_20_gram698_left_eq box27686_20_gram698_right_eq box27686_20_gram699_checked box27686_20_gram706_checked

private def box27686_20_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram697_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_20_gram711_run0 : Option (Grid 12) := box27686_20_gram711_run0Rows.map Grid.ofRows
private theorem box27686_20_gram711_run0_eq : (box27686_20_gram697_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_20_gram711_run0 := by decide +kernel

private theorem box27686_20_gram711_run : box27686_20_gram697_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_20_gram711_run0 :=
  box27686_20_gram711_run0_eq

private def box27686_20_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram711_run0 0 0 1 10 (47313374026382) false).map Grid.toRows)
private def box27686_20_gram711_left : Option (Grid 12) := box27686_20_gram711_leftRows.map Grid.ofRows
private theorem box27686_20_gram711_left_eq : splitChild? row27686Orientation.signs box27686_20_gram711_run0 0 0 1 10 (47313374026382) false = box27686_20_gram711_left := by decide +kernel

private def box27686_20_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram711_run0 0 0 1 10 (47313374026382) true).map Grid.toRows)
private def box27686_20_gram711_right : Option (Grid 12) := box27686_20_gram711_rightRows.map Grid.ofRows
private theorem box27686_20_gram711_right_eq : splitChild? row27686Orientation.signs box27686_20_gram711_run0 0 0 1 10 (47313374026382) true = box27686_20_gram711_right := by decide +kernel

private def box27686_20_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram711_left.bind (run row27686Orientation.signs 8 0x87418490984084a78173807387a1a471))).map Grid.toRows)
private def box27686_20_gram712_run0 : Option (Grid 12) := box27686_20_gram712_run0Rows.map Grid.ofRows
private theorem box27686_20_gram712_run0_eq : (box27686_20_gram711_left.bind (run row27686Orientation.signs 8 0x87418490984084a78173807387a1a471)) = box27686_20_gram712_run0 := by decide +kernel

private theorem box27686_20_gram712_run : box27686_20_gram711_left.bind (run row27686Orientation.signs 8 0x87418490984084a78173807387a1a471) = box27686_20_gram712_run0 :=
  box27686_20_gram712_run0_eq

def box27686_20_gram712 : Tree 12 := .close 8 0x87418490984084a78173807387a1a471
private theorem box27686_20_gram712_checked : box27686_20_gram712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram711_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram712_run (by decide +kernel)

private def box27686_20_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram711_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a187a3a471a371))).map Grid.toRows)
private def box27686_20_gram713_run0 : Option (Grid 12) := box27686_20_gram713_run0Rows.map Grid.ofRows
private theorem box27686_20_gram713_run0_eq : (box27686_20_gram711_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a187a3a471a371)) = box27686_20_gram713_run0 := by decide +kernel

private theorem box27686_20_gram713_run : box27686_20_gram711_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a187a3a471a371) = box27686_20_gram713_run0 :=
  box27686_20_gram713_run0_eq

def box27686_20_gram713 : Tree 12 := .close 9 0x81748490984084a7807387a187a3a471a371
private theorem box27686_20_gram713_checked : box27686_20_gram713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram711_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram713_run (by decide +kernel)

def box27686_20_gram711 : Tree 12 := .split 2 0x84717031 1 10 (47313374026382) box27686_20_gram712 box27686_20_gram713
private theorem box27686_20_gram711_checked : box27686_20_gram711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram697_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram711_run box27686_20_gram711_left_eq box27686_20_gram711_right_eq box27686_20_gram712_checked box27686_20_gram713_checked

def box27686_20_gram697 : Tree 12 := .split 0 0x0 1 7 (-93128684350647) box27686_20_gram698 box27686_20_gram711
private theorem box27686_20_gram697_checked : box27686_20_gram697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram685_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram697_run box27686_20_gram697_left_eq box27686_20_gram697_right_eq box27686_20_gram698_checked box27686_20_gram711_checked

def box27686_20_gram685 : Tree 12 := .split 0 0x0 3 7 (41347146304805) box27686_20_gram686 box27686_20_gram697
private theorem box27686_20_gram685_checked : box27686_20_gram685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram684_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram685_run box27686_20_gram685_left_eq box27686_20_gram685_right_eq box27686_20_gram686_checked box27686_20_gram697_checked

private theorem box27686_20_gram714_run : box27686_20_gram684_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram684_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram684_right

private def box27686_20_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram684_right 0 0 3 7 (41347146304805) false).map Grid.toRows)
private def box27686_20_gram714_left : Option (Grid 12) := box27686_20_gram714_leftRows.map Grid.ofRows
private theorem box27686_20_gram714_left_eq : splitChild? row27686Orientation.signs box27686_20_gram684_right 0 0 3 7 (41347146304805) false = box27686_20_gram714_left := by decide +kernel

private def box27686_20_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram684_right 0 0 3 7 (41347146304805) true).map Grid.toRows)
private def box27686_20_gram714_right : Option (Grid 12) := box27686_20_gram714_rightRows.map Grid.ofRows
private theorem box27686_20_gram714_right_eq : splitChild? row27686Orientation.signs box27686_20_gram684_right 0 0 3 7 (41347146304805) true = box27686_20_gram714_right := by decide +kernel

private theorem box27686_20_gram715_run : box27686_20_gram714_left.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram714_left :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram714_left

private def box27686_20_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram714_left 0 0 1 7 (-93128684350647) false).map Grid.toRows)
private def box27686_20_gram715_left : Option (Grid 12) := box27686_20_gram715_leftRows.map Grid.ofRows
private theorem box27686_20_gram715_left_eq : splitChild? row27686Orientation.signs box27686_20_gram714_left 0 0 1 7 (-93128684350647) false = box27686_20_gram715_left := by decide +kernel

private def box27686_20_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram714_left 0 0 1 7 (-93128684350647) true).map Grid.toRows)
private def box27686_20_gram715_right : Option (Grid 12) := box27686_20_gram715_rightRows.map Grid.ofRows
private theorem box27686_20_gram715_right_eq : splitChild? row27686Orientation.signs box27686_20_gram714_left 0 0 1 7 (-93128684350647) true = box27686_20_gram715_right := by decide +kernel

private def box27686_20_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram715_left.bind (run row27686Orientation.signs 3 0xa941a4717031))).map Grid.toRows)
private def box27686_20_gram716_run0 : Option (Grid 12) := box27686_20_gram716_run0Rows.map Grid.ofRows
private theorem box27686_20_gram716_run0_eq : (box27686_20_gram715_left.bind (run row27686Orientation.signs 3 0xa941a4717031)) = box27686_20_gram716_run0 := by decide +kernel

private theorem box27686_20_gram716_run : box27686_20_gram715_left.bind (run row27686Orientation.signs 3 0xa941a4717031) = box27686_20_gram716_run0 :=
  box27686_20_gram716_run0_eq

private def box27686_20_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram716_run0 0 0 1 10 (93128684350646) false).map Grid.toRows)
private def box27686_20_gram716_left : Option (Grid 12) := box27686_20_gram716_leftRows.map Grid.ofRows
private theorem box27686_20_gram716_left_eq : splitChild? row27686Orientation.signs box27686_20_gram716_run0 0 0 1 10 (93128684350646) false = box27686_20_gram716_left := by decide +kernel

private def box27686_20_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram716_run0 0 0 1 10 (93128684350646) true).map Grid.toRows)
private def box27686_20_gram716_right : Option (Grid 12) := box27686_20_gram716_rightRows.map Grid.ofRows
private theorem box27686_20_gram716_right_eq : splitChild? row27686Orientation.signs box27686_20_gram716_run0 0 0 1 10 (93128684350646) true = box27686_20_gram716_right := by decide +kernel

private def box27686_20_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram716_left.bind (run row27686Orientation.signs 14 0x81748490984084a7807387a187a3a341403184934371435154a1a471))).map Grid.toRows)
private def box27686_20_gram717_run0 : Option (Grid 12) := box27686_20_gram717_run0Rows.map Grid.ofRows
private theorem box27686_20_gram717_run0_eq : (box27686_20_gram716_left.bind (run row27686Orientation.signs 14 0x81748490984084a7807387a187a3a341403184934371435154a1a471)) = box27686_20_gram717_run0 := by decide +kernel

private theorem box27686_20_gram717_run : box27686_20_gram716_left.bind (run row27686Orientation.signs 14 0x81748490984084a7807387a187a3a341403184934371435154a1a471) = box27686_20_gram717_run0 :=
  box27686_20_gram717_run0_eq

def box27686_20_gram717 : Tree 12 := .close 14 0x81748490984084a7807387a187a3a341403184934371435154a1a471
private theorem box27686_20_gram717_checked : box27686_20_gram717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram716_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram717_run (by decide +kernel)

private def box27686_20_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram716_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471))).map Grid.toRows)
private def box27686_20_gram718_run0 : Option (Grid 12) := box27686_20_gram718_run0Rows.map Grid.ofRows
private theorem box27686_20_gram718_run0_eq : (box27686_20_gram716_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471)) = box27686_20_gram718_run0 := by decide +kernel

private theorem box27686_20_gram718_run : box27686_20_gram716_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471) = box27686_20_gram718_run0 :=
  box27686_20_gram718_run0_eq

private def box27686_20_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram718_run0 0 0 3 7 (29467159600769) false).map Grid.toRows)
private def box27686_20_gram718_left : Option (Grid 12) := box27686_20_gram718_leftRows.map Grid.ofRows
private theorem box27686_20_gram718_left_eq : splitChild? row27686Orientation.signs box27686_20_gram718_run0 0 0 3 7 (29467159600769) false = box27686_20_gram718_left := by decide +kernel

private def box27686_20_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram718_run0 0 0 3 7 (29467159600769) true).map Grid.toRows)
private def box27686_20_gram718_right : Option (Grid 12) := box27686_20_gram718_rightRows.map Grid.ofRows
private theorem box27686_20_gram718_right_eq : splitChild? row27686Orientation.signs box27686_20_gram718_run0 0 0 3 7 (29467159600769) true = box27686_20_gram718_right := by decide +kernel

private def box27686_20_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram718_left.bind (run row27686Orientation.signs 20 0x7193978387a181909174978398a0a9409810807387a1a051403187a3a983a0735073914343717031))).map Grid.toRows)
private def box27686_20_gram719_run0 : Option (Grid 12) := box27686_20_gram719_run0Rows.map Grid.ofRows
private theorem box27686_20_gram719_run0_eq : (box27686_20_gram718_left.bind (run row27686Orientation.signs 20 0x7193978387a181909174978398a0a9409810807387a1a051403187a3a983a0735073914343717031)) = box27686_20_gram719_run0 := by decide +kernel

private theorem box27686_20_gram719_run : box27686_20_gram718_left.bind (run row27686Orientation.signs 20 0x7193978387a181909174978398a0a9409810807387a1a051403187a3a983a0735073914343717031) = box27686_20_gram719_run0 :=
  box27686_20_gram719_run0_eq

def box27686_20_gram719 : Tree 12 := .close 20 0x7193978387a181909174978398a0a9409810807387a1a051403187a3a983a0735073914343717031
private theorem box27686_20_gram719_checked : box27686_20_gram719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram718_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram719_run (by decide +kernel)

private def box27686_20_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram718_right.bind (run row27686Orientation.signs 20 0x98318190981081a77194917487939783918098709740807387a19741403187a39173a37143717031))).map Grid.toRows)
private def box27686_20_gram720_run0 : Option (Grid 12) := box27686_20_gram720_run0Rows.map Grid.ofRows
private theorem box27686_20_gram720_run0_eq : (box27686_20_gram718_right.bind (run row27686Orientation.signs 20 0x98318190981081a77194917487939783918098709740807387a19741403187a39173a37143717031)) = box27686_20_gram720_run0 := by decide +kernel

private theorem box27686_20_gram720_run : box27686_20_gram718_right.bind (run row27686Orientation.signs 20 0x98318190981081a77194917487939783918098709740807387a19741403187a39173a37143717031) = box27686_20_gram720_run0 :=
  box27686_20_gram720_run0_eq

def box27686_20_gram720 : Tree 12 := .close 20 0x98318190981081a77194917487939783918098709740807387a19741403187a39173a37143717031
private theorem box27686_20_gram720_checked : box27686_20_gram720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram718_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram720_run (by decide +kernel)

def box27686_20_gram718 : Tree 12 := .split 6 0xa3414371437575a154a1a471 3 7 (29467159600769) box27686_20_gram719 box27686_20_gram720
private theorem box27686_20_gram718_checked : box27686_20_gram718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram716_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram718_run box27686_20_gram718_left_eq box27686_20_gram718_right_eq box27686_20_gram719_checked box27686_20_gram720_checked

def box27686_20_gram716 : Tree 12 := .split 3 0xa941a4717031 1 10 (93128684350646) box27686_20_gram717 box27686_20_gram718
private theorem box27686_20_gram716_checked : box27686_20_gram716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram715_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram716_run box27686_20_gram716_left_eq box27686_20_gram716_right_eq box27686_20_gram717_checked box27686_20_gram718_checked

private def box27686_20_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram715_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_20_gram721_run0 : Option (Grid 12) := box27686_20_gram721_run0Rows.map Grid.ofRows
private theorem box27686_20_gram721_run0_eq : (box27686_20_gram715_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_20_gram721_run0 := by decide +kernel

private theorem box27686_20_gram721_run : box27686_20_gram715_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_20_gram721_run0 :=
  box27686_20_gram721_run0_eq

private def box27686_20_gram721_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram721_run0 0 0 1 10 (93128684350646) false).map Grid.toRows)
private def box27686_20_gram721_left : Option (Grid 12) := box27686_20_gram721_leftRows.map Grid.ofRows
private theorem box27686_20_gram721_left_eq : splitChild? row27686Orientation.signs box27686_20_gram721_run0 0 0 1 10 (93128684350646) false = box27686_20_gram721_left := by decide +kernel

private def box27686_20_gram721_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram721_run0 0 0 1 10 (93128684350646) true).map Grid.toRows)
private def box27686_20_gram721_right : Option (Grid 12) := box27686_20_gram721_rightRows.map Grid.ofRows
private theorem box27686_20_gram721_right_eq : splitChild? row27686Orientation.signs box27686_20_gram721_run0 0 0 1 10 (93128684350646) true = box27686_20_gram721_right := by decide +kernel

private def box27686_20_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram721_left.bind (run row27686Orientation.signs 32 0x8197719491749783917387a18741973184908190981091749783807387a19810917484939783817387a1403198308173807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_20_gram722_run0 : Option (Grid 12) := box27686_20_gram722_run0Rows.map Grid.ofRows
private theorem box27686_20_gram722_run0_eq : (box27686_20_gram721_left.bind (run row27686Orientation.signs 32 0x8197719491749783917387a18741973184908190981091749783807387a19810917484939783817387a1403198308173807387a14371437587a375a154a1a471a371)) = box27686_20_gram722_run0 := by decide +kernel

private def box27686_20_gram722_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram722_run0.bind (run row27686Orientation.signs 1 0x8197))).map Grid.toRows)
private def box27686_20_gram722_run32 : Option (Grid 12) := box27686_20_gram722_run32Rows.map Grid.ofRows
private theorem box27686_20_gram722_run32_eq : (box27686_20_gram722_run0.bind (run row27686Orientation.signs 1 0x8197)) = box27686_20_gram722_run32 := by decide +kernel

private theorem box27686_20_gram722_run : box27686_20_gram721_left.bind (run row27686Orientation.signs 33 0x8197719491749783917387a18741973184908190981091749783807387a19810917484939783817387a1403198308173807387a14371437587a375a154a1a471a371) = box27686_20_gram722_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x8197719491749783917387a18741973184908190981091749783807387a19810917484939783817387a1403198308173807387a14371437587a375a154a1a471a371 box27686_20_gram722_run0_eq (box27686_20_gram722_run32_eq)

def box27686_20_gram722 : Tree 12 := .close 33 0x8197719491749783917387a18741973184908190981091749783807387a19810917484939783817387a1403198308173807387a14371437587a375a154a1a471a371
private theorem box27686_20_gram722_checked : box27686_20_gram722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram721_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram722_run (by decide +kernel)

private def box27686_20_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram721_right.bind (run row27686Orientation.signs 3 0x43a7a471a371))).map Grid.toRows)
private def box27686_20_gram723_run0 : Option (Grid 12) := box27686_20_gram723_run0Rows.map Grid.ofRows
private theorem box27686_20_gram723_run0_eq : (box27686_20_gram721_right.bind (run row27686Orientation.signs 3 0x43a7a471a371)) = box27686_20_gram723_run0 := by decide +kernel

private theorem box27686_20_gram723_run : box27686_20_gram721_right.bind (run row27686Orientation.signs 3 0x43a7a471a371) = box27686_20_gram723_run0 :=
  box27686_20_gram723_run0_eq

private def box27686_20_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram723_run0 0 0 3 7 (29467159600769) false).map Grid.toRows)
private def box27686_20_gram723_left : Option (Grid 12) := box27686_20_gram723_leftRows.map Grid.ofRows
private theorem box27686_20_gram723_left_eq : splitChild? row27686Orientation.signs box27686_20_gram723_run0 0 0 3 7 (29467159600769) false = box27686_20_gram723_left := by decide +kernel

private def box27686_20_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram723_run0 0 0 3 7 (29467159600769) true).map Grid.toRows)
private def box27686_20_gram723_right : Option (Grid 12) := box27686_20_gram723_rightRows.map Grid.ofRows
private theorem box27686_20_gram723_right_eq : splitChild? row27686Orientation.signs box27686_20_gram723_run0 0 0 3 7 (29467159600769) true = box27686_20_gram723_right := by decide +kernel

private def box27686_20_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram723_left.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_20_gram724_run0 : Option (Grid 12) := box27686_20_gram724_run0Rows.map Grid.ofRows
private theorem box27686_20_gram724_run0_eq : (box27686_20_gram723_left.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_20_gram724_run0 := by decide +kernel

private theorem box27686_20_gram724_run : box27686_20_gram723_left.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_20_gram724_run0 :=
  box27686_20_gram724_run0_eq

private def box27686_20_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram724_run0 0 0 1 7 (-81674856769581) false).map Grid.toRows)
private def box27686_20_gram724_left : Option (Grid 12) := box27686_20_gram724_leftRows.map Grid.ofRows
private theorem box27686_20_gram724_left_eq : splitChild? row27686Orientation.signs box27686_20_gram724_run0 0 0 1 7 (-81674856769581) false = box27686_20_gram724_left := by decide +kernel

private def box27686_20_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram724_run0 0 0 1 7 (-81674856769581) true).map Grid.toRows)
private def box27686_20_gram724_right : Option (Grid 12) := box27686_20_gram724_rightRows.map Grid.ofRows
private theorem box27686_20_gram724_right_eq : splitChild? row27686Orientation.signs box27686_20_gram724_run0 0 0 1 7 (-81674856769581) true = box27686_20_gram724_right := by decide +kernel

private def box27686_20_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram724_left.bind (run row27686Orientation.signs 26 0xa084a07380738091a34184a0a490a9409140a09491748493a9839783a073a3414031981087a38073914387a1a471a37143717031))).map Grid.toRows)
private def box27686_20_gram725_run0 : Option (Grid 12) := box27686_20_gram725_run0Rows.map Grid.ofRows
private theorem box27686_20_gram725_run0_eq : (box27686_20_gram724_left.bind (run row27686Orientation.signs 26 0xa084a07380738091a34184a0a490a9409140a09491748493a9839783a073a3414031981087a38073914387a1a471a37143717031)) = box27686_20_gram725_run0 := by decide +kernel

private theorem box27686_20_gram725_run : box27686_20_gram724_left.bind (run row27686Orientation.signs 26 0xa084a07380738091a34184a0a490a9409140a09491748493a9839783a073a3414031981087a38073914387a1a471a37143717031) = box27686_20_gram725_run0 :=
  box27686_20_gram725_run0_eq

def box27686_20_gram725 : Tree 12 := .close 26 0xa084a07380738091a34184a0a490a9409140a09491748493a9839783a073a3414031981087a38073914387a1a471a37143717031
private theorem box27686_20_gram725_checked : box27686_20_gram725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram724_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram725_run (by decide +kernel)

private def box27686_20_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram724_right.bind (run row27686Orientation.signs 32 0x52b6b284b573b2738273527387a1b781b481847187414231b398b19884a7b794b1849174b193978398739173817387a1847187419731b398917498a39783817387a18741a94098408493a98381732173a07384715371a3413270981087a384738073914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_20_gram726_run0 : Option (Grid 12) := box27686_20_gram726_run0Rows.map Grid.ofRows
private theorem box27686_20_gram726_run0_eq : (box27686_20_gram724_right.bind (run row27686Orientation.signs 32 0x52b6b284b573b2738273527387a1b781b481847187414231b398b19884a7b794b1849174b193978398739173817387a1847187419731b398917498a39783817387a18741a94098408493a98381732173a07384715371a3413270981087a384738073914387a175a1a471a37143717031)) = box27686_20_gram726_run0 := by decide +kernel

private def box27686_20_gram726_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram726_run0.bind (run row27686Orientation.signs 24 0x52b6b284b573b2738273527387a1b781b481847187414231b398b19884a7b794b1849174b193978398739173817387a1))).map Grid.toRows)
private def box27686_20_gram726_run32 : Option (Grid 12) := box27686_20_gram726_run32Rows.map Grid.ofRows
private theorem box27686_20_gram726_run32_eq : (box27686_20_gram726_run0.bind (run row27686Orientation.signs 24 0x52b6b284b573b2738273527387a1b781b481847187414231b398b19884a7b794b1849174b193978398739173817387a1)) = box27686_20_gram726_run32 := by decide +kernel

private theorem box27686_20_gram726_run : box27686_20_gram724_right.bind (run row27686Orientation.signs 56 0x52b6b284b573b2738273527387a1b781b481847187414231b398b19884a7b794b1849174b193978398739173817387a1847187419731b398917498a39783817387a18741a94098408493a98381732173a07384715371a3413270981087a384738073914387a175a1a471a37143717031) = box27686_20_gram726_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x52b6b284b573b2738273527387a1b781b481847187414231b398b19884a7b794b1849174b193978398739173817387a1847187419731b398917498a39783817387a18741a94098408493a98381732173a07384715371a3413270981087a384738073914387a175a1a471a37143717031 box27686_20_gram726_run0_eq (box27686_20_gram726_run32_eq)

def box27686_20_gram726 : Tree 12 := .close 56 0x52b6b284b573b2738273527387a1b781b481847187414231b398b19884a7b794b1849174b193978398739173817387a1847187419731b398917498a39783817387a18741a94098408493a98381732173a07384715371a3413270981087a384738073914387a175a1a471a37143717031
private theorem box27686_20_gram726_checked : box27686_20_gram726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram724_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram726_run (by decide +kernel)

def box27686_20_gram724 : Tree 12 := .split 2 0x87a3a371 1 7 (-81674856769581) box27686_20_gram725 box27686_20_gram726
private theorem box27686_20_gram724_checked : box27686_20_gram724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram723_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram724_run box27686_20_gram724_left_eq box27686_20_gram724_right_eq box27686_20_gram725_checked box27686_20_gram726_checked

private def box27686_20_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram723_right.bind (run row27686Orientation.signs 19 0x91739810917497839810917497839840849398408473807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_20_gram727_run0 : Option (Grid 12) := box27686_20_gram727_run0Rows.map Grid.ofRows
private theorem box27686_20_gram727_run0_eq : (box27686_20_gram723_right.bind (run row27686Orientation.signs 19 0x91739810917497839810917497839840849398408473807387a1403187a38493a37143717031)) = box27686_20_gram727_run0 := by decide +kernel

private theorem box27686_20_gram727_run : box27686_20_gram723_right.bind (run row27686Orientation.signs 19 0x91739810917497839810917497839840849398408473807387a1403187a38493a37143717031) = box27686_20_gram727_run0 :=
  box27686_20_gram727_run0_eq

private def box27686_20_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram727_run0 0 0 1 7 (-81674856769581) false).map Grid.toRows)
private def box27686_20_gram727_left : Option (Grid 12) := box27686_20_gram727_leftRows.map Grid.ofRows
private theorem box27686_20_gram727_left_eq : splitChild? row27686Orientation.signs box27686_20_gram727_run0 0 0 1 7 (-81674856769581) false = box27686_20_gram727_left := by decide +kernel

private def box27686_20_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram727_run0 0 0 1 7 (-81674856769581) true).map Grid.toRows)
private def box27686_20_gram727_right : Option (Grid 12) := box27686_20_gram727_rightRows.map Grid.ofRows
private theorem box27686_20_gram727_right_eq : splitChild? row27686Orientation.signs box27686_20_gram727_run0 0 0 1 7 (-81674856769581) true = box27686_20_gram727_right := by decide +kernel

private def box27686_20_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram727_left.bind (run row27686Orientation.signs 8 0x817487a1849381939873917343719741))).map Grid.toRows)
private def box27686_20_gram728_run0 : Option (Grid 12) := box27686_20_gram728_run0Rows.map Grid.ofRows
private theorem box27686_20_gram728_run0_eq : (box27686_20_gram727_left.bind (run row27686Orientation.signs 8 0x817487a1849381939873917343719741)) = box27686_20_gram728_run0 := by decide +kernel

private theorem box27686_20_gram728_run : box27686_20_gram727_left.bind (run row27686Orientation.signs 8 0x817487a1849381939873917343719741) = box27686_20_gram728_run0 :=
  box27686_20_gram728_run0_eq

def box27686_20_gram728 : Tree 12 := .close 8 0x817487a1849381939873917343719741
private theorem box27686_20_gram728_checked : box27686_20_gram728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram727_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram728_run (by decide +kernel)

private def box27686_20_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram727_right.bind (run row27686Orientation.signs 31 0xa084a083a073807387a1809184a7a487a387917497839173817387a187419783817387a184718741403184a0849381939873a073a471a371437197317031))).map Grid.toRows)
private def box27686_20_gram729_run0 : Option (Grid 12) := box27686_20_gram729_run0Rows.map Grid.ofRows
private theorem box27686_20_gram729_run0_eq : (box27686_20_gram727_right.bind (run row27686Orientation.signs 31 0xa084a083a073807387a1809184a7a487a387917497839173817387a187419783817387a184718741403184a0849381939873a073a471a371437197317031)) = box27686_20_gram729_run0 := by decide +kernel

private theorem box27686_20_gram729_run : box27686_20_gram727_right.bind (run row27686Orientation.signs 31 0xa084a083a073807387a1809184a7a487a387917497839173817387a187419783817387a184718741403184a0849381939873a073a471a371437197317031) = box27686_20_gram729_run0 :=
  box27686_20_gram729_run0_eq

def box27686_20_gram729 : Tree 12 := .close 31 0xa084a083a073807387a1809184a7a487a387917497839173817387a187419783817387a184718741403184a0849381939873a073a471a371437197317031
private theorem box27686_20_gram729_checked : box27686_20_gram729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram727_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram729_run (by decide +kernel)

def box27686_20_gram727 : Tree 12 := .split 19 0x91739810917497839810917497839840849398408473807387a1403187a38493a37143717031 1 7 (-81674856769581) box27686_20_gram728 box27686_20_gram729
private theorem box27686_20_gram727_checked : box27686_20_gram727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram723_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram727_run box27686_20_gram727_left_eq box27686_20_gram727_right_eq box27686_20_gram728_checked box27686_20_gram729_checked

def box27686_20_gram723 : Tree 12 := .split 3 0x43a7a471a371 3 7 (29467159600769) box27686_20_gram724 box27686_20_gram727
private theorem box27686_20_gram723_checked : box27686_20_gram723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram721_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram723_run box27686_20_gram723_left_eq box27686_20_gram723_right_eq box27686_20_gram724_checked box27686_20_gram727_checked

def box27686_20_gram721 : Tree 12 := .split 1 0x7031 1 10 (93128684350646) box27686_20_gram722 box27686_20_gram723
private theorem box27686_20_gram721_checked : box27686_20_gram721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram715_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram721_run box27686_20_gram721_left_eq box27686_20_gram721_right_eq box27686_20_gram722_checked box27686_20_gram723_checked

def box27686_20_gram715 : Tree 12 := .split 0 0x0 1 7 (-93128684350647) box27686_20_gram716 box27686_20_gram721
private theorem box27686_20_gram715_checked : box27686_20_gram715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram714_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram715_run box27686_20_gram715_left_eq box27686_20_gram715_right_eq box27686_20_gram716_checked box27686_20_gram721_checked

private theorem box27686_20_gram730_run : box27686_20_gram714_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram714_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram714_right

private def box27686_20_gram730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram714_right 0 0 1 7 (-93128684350647) false).map Grid.toRows)
private def box27686_20_gram730_left : Option (Grid 12) := box27686_20_gram730_leftRows.map Grid.ofRows
private theorem box27686_20_gram730_left_eq : splitChild? row27686Orientation.signs box27686_20_gram714_right 0 0 1 7 (-93128684350647) false = box27686_20_gram730_left := by decide +kernel

private def box27686_20_gram730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram714_right 0 0 1 7 (-93128684350647) true).map Grid.toRows)
private def box27686_20_gram730_right : Option (Grid 12) := box27686_20_gram730_rightRows.map Grid.ofRows
private theorem box27686_20_gram730_right_eq : splitChild? row27686Orientation.signs box27686_20_gram714_right 0 0 1 7 (-93128684350647) true = box27686_20_gram730_right := by decide +kernel

private def box27686_20_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram730_left.bind (run row27686Orientation.signs 3 0x974191737031))).map Grid.toRows)
private def box27686_20_gram731_run0 : Option (Grid 12) := box27686_20_gram731_run0Rows.map Grid.ofRows
private theorem box27686_20_gram731_run0_eq : (box27686_20_gram730_left.bind (run row27686Orientation.signs 3 0x974191737031)) = box27686_20_gram731_run0 := by decide +kernel

private theorem box27686_20_gram731_run : box27686_20_gram730_left.bind (run row27686Orientation.signs 3 0x974191737031) = box27686_20_gram731_run0 :=
  box27686_20_gram731_run0_eq

private def box27686_20_gram731_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram731_run0 0 0 1 10 (93128684350646) false).map Grid.toRows)
private def box27686_20_gram731_left : Option (Grid 12) := box27686_20_gram731_leftRows.map Grid.ofRows
private theorem box27686_20_gram731_left_eq : splitChild? row27686Orientation.signs box27686_20_gram731_run0 0 0 1 10 (93128684350646) false = box27686_20_gram731_left := by decide +kernel

private def box27686_20_gram731_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram731_run0 0 0 1 10 (93128684350646) true).map Grid.toRows)
private def box27686_20_gram731_right : Option (Grid 12) := box27686_20_gram731_rightRows.map Grid.ofRows
private theorem box27686_20_gram731_right_eq : splitChild? row27686Orientation.signs box27686_20_gram731_run0 0 0 1 10 (93128684350646) true = box27686_20_gram731_right := by decide +kernel

private def box27686_20_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram731_left.bind (run row27686Orientation.signs 17 0x874184a084909830807387a187a3a073a051a3415041403184934371435154a1a471))).map Grid.toRows)
private def box27686_20_gram732_run0 : Option (Grid 12) := box27686_20_gram732_run0Rows.map Grid.ofRows
private theorem box27686_20_gram732_run0_eq : (box27686_20_gram731_left.bind (run row27686Orientation.signs 17 0x874184a084909830807387a187a3a073a051a3415041403184934371435154a1a471)) = box27686_20_gram732_run0 := by decide +kernel

private theorem box27686_20_gram732_run : box27686_20_gram731_left.bind (run row27686Orientation.signs 17 0x874184a084909830807387a187a3a073a051a3415041403184934371435154a1a471) = box27686_20_gram732_run0 :=
  box27686_20_gram732_run0_eq

def box27686_20_gram732 : Tree 12 := .close 17 0x874184a084909830807387a187a3a073a051a3415041403184934371435154a1a471
private theorem box27686_20_gram732_checked : box27686_20_gram732.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram731_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram732_run (by decide +kernel)

private def box27686_20_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram731_right.bind (run row27686Orientation.signs 8 0x403143714351a051507375a154a1a471))).map Grid.toRows)
private def box27686_20_gram733_run0 : Option (Grid 12) := box27686_20_gram733_run0Rows.map Grid.ofRows
private theorem box27686_20_gram733_run0_eq : (box27686_20_gram731_right.bind (run row27686Orientation.signs 8 0x403143714351a051507375a154a1a471)) = box27686_20_gram733_run0 := by decide +kernel

private theorem box27686_20_gram733_run : box27686_20_gram731_right.bind (run row27686Orientation.signs 8 0x403143714351a051507375a154a1a471) = box27686_20_gram733_run0 :=
  box27686_20_gram733_run0_eq

private def box27686_20_gram733_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram733_run0 0 0 3 7 (53227133008841) false).map Grid.toRows)
private def box27686_20_gram733_left : Option (Grid 12) := box27686_20_gram733_leftRows.map Grid.ofRows
private theorem box27686_20_gram733_left_eq : splitChild? row27686Orientation.signs box27686_20_gram733_run0 0 0 3 7 (53227133008841) false = box27686_20_gram733_left := by decide +kernel

private def box27686_20_gram733_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram733_run0 0 0 3 7 (53227133008841) true).map Grid.toRows)
private def box27686_20_gram733_right : Option (Grid 12) := box27686_20_gram733_rightRows.map Grid.ofRows
private theorem box27686_20_gram733_right_eq : splitChild? row27686Orientation.signs box27686_20_gram733_run0 0 0 3 7 (53227133008841) true = box27686_20_gram733_right := by decide +kernel

private def box27686_20_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram733_left.bind (run row27686Orientation.signs 19 0x87a1874184a084908190981091749783807387a19871974087a39173a3414031974043717031))).map Grid.toRows)
private def box27686_20_gram734_run0 : Option (Grid 12) := box27686_20_gram734_run0Rows.map Grid.ofRows
private theorem box27686_20_gram734_run0_eq : (box27686_20_gram733_left.bind (run row27686Orientation.signs 19 0x87a1874184a084908190981091749783807387a19871974087a39173a3414031974043717031)) = box27686_20_gram734_run0 := by decide +kernel

private theorem box27686_20_gram734_run : box27686_20_gram733_left.bind (run row27686Orientation.signs 19 0x87a1874184a084908190981091749783807387a19871974087a39173a3414031974043717031) = box27686_20_gram734_run0 :=
  box27686_20_gram734_run0_eq

def box27686_20_gram734 : Tree 12 := .close 19 0x87a1874184a084908190981091749783807387a19871974087a39173a3414031974043717031
private theorem box27686_20_gram734_checked : box27686_20_gram734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram733_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram734_run (by decide +kernel)

private def box27686_20_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram733_right.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_20_gram735_run0 : Option (Grid 12) := box27686_20_gram735_run0Rows.map Grid.ofRows
private theorem box27686_20_gram735_run0_eq : (box27686_20_gram733_right.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_20_gram735_run0 := by decide +kernel

private theorem box27686_20_gram735_run : box27686_20_gram733_right.bind (run row27686Orientation.signs 2 0x40314371) = box27686_20_gram735_run0 :=
  box27686_20_gram735_run0_eq

private def box27686_20_gram735_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram735_run0 0 0 1 7 (-104582511931713) false).map Grid.toRows)
private def box27686_20_gram735_left : Option (Grid 12) := box27686_20_gram735_leftRows.map Grid.ofRows
private theorem box27686_20_gram735_left_eq : splitChild? row27686Orientation.signs box27686_20_gram735_run0 0 0 1 7 (-104582511931713) false = box27686_20_gram735_left := by decide +kernel

private def box27686_20_gram735_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram735_run0 0 0 1 7 (-104582511931713) true).map Grid.toRows)
private def box27686_20_gram735_right : Option (Grid 12) := box27686_20_gram735_rightRows.map Grid.ofRows
private theorem box27686_20_gram735_right_eq : splitChild? row27686Orientation.signs box27686_20_gram735_run0 0 0 1 7 (-104582511931713) true = box27686_20_gram735_right := by decide +kernel

private def box27686_20_gram736_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram735_left.bind (run row27686Orientation.signs 17 0xa094a983a07390737051a3419840974084a787a384938073a471a371437187317031))).map Grid.toRows)
private def box27686_20_gram736_run0 : Option (Grid 12) := box27686_20_gram736_run0Rows.map Grid.ofRows
private theorem box27686_20_gram736_run0_eq : (box27686_20_gram735_left.bind (run row27686Orientation.signs 17 0xa094a983a07390737051a3419840974084a787a384938073a471a371437187317031)) = box27686_20_gram736_run0 := by decide +kernel

private theorem box27686_20_gram736_run : box27686_20_gram735_left.bind (run row27686Orientation.signs 17 0xa094a983a07390737051a3419840974084a787a384938073a471a371437187317031) = box27686_20_gram736_run0 :=
  box27686_20_gram736_run0_eq

def box27686_20_gram736 : Tree 12 := .close 17 0xa094a983a07390737051a3419840974084a787a384938073a471a371437187317031
private theorem box27686_20_gram736_checked : box27686_20_gram736.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram735_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram736_run (by decide +kernel)

private def box27686_20_gram737_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram735_right.bind (run row27686Orientation.signs 14 0xa08484939873a073807387a19871974087a39143a471a37143717031))).map Grid.toRows)
private def box27686_20_gram737_run0 : Option (Grid 12) := box27686_20_gram737_run0Rows.map Grid.ofRows
private theorem box27686_20_gram737_run0_eq : (box27686_20_gram735_right.bind (run row27686Orientation.signs 14 0xa08484939873a073807387a19871974087a39143a471a37143717031)) = box27686_20_gram737_run0 := by decide +kernel

private theorem box27686_20_gram737_run : box27686_20_gram735_right.bind (run row27686Orientation.signs 14 0xa08484939873a073807387a19871974087a39143a471a37143717031) = box27686_20_gram737_run0 :=
  box27686_20_gram737_run0_eq

def box27686_20_gram737 : Tree 12 := .close 14 0xa08484939873a073807387a19871974087a39143a471a37143717031
private theorem box27686_20_gram737_checked : box27686_20_gram737.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram735_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram737_run (by decide +kernel)

def box27686_20_gram735 : Tree 12 := .split 2 0x40314371 1 7 (-104582511931713) box27686_20_gram736 box27686_20_gram737
private theorem box27686_20_gram735_checked : box27686_20_gram735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram733_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram735_run box27686_20_gram735_left_eq box27686_20_gram735_right_eq box27686_20_gram736_checked box27686_20_gram737_checked

def box27686_20_gram733 : Tree 12 := .split 8 0x403143714351a051507375a154a1a471 3 7 (53227133008841) box27686_20_gram734 box27686_20_gram735
private theorem box27686_20_gram733_checked : box27686_20_gram733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram731_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram733_run box27686_20_gram733_left_eq box27686_20_gram733_right_eq box27686_20_gram734_checked box27686_20_gram735_checked

def box27686_20_gram731 : Tree 12 := .split 3 0x974191737031 1 10 (93128684350646) box27686_20_gram732 box27686_20_gram733
private theorem box27686_20_gram731_checked : box27686_20_gram731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram730_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram731_run box27686_20_gram731_left_eq box27686_20_gram731_right_eq box27686_20_gram732_checked box27686_20_gram733_checked

private theorem box27686_20_gram738_run : box27686_20_gram730_right.bind (run row27686Orientation.signs 0 0x0) = box27686_20_gram730_right :=
  run_from_zero row27686Orientation.signs 0 box27686_20_gram730_right

private def box27686_20_gram738_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram730_right 0 0 1 10 (93128684350646) false).map Grid.toRows)
private def box27686_20_gram738_left : Option (Grid 12) := box27686_20_gram738_leftRows.map Grid.ofRows
private theorem box27686_20_gram738_left_eq : splitChild? row27686Orientation.signs box27686_20_gram730_right 0 0 1 10 (93128684350646) false = box27686_20_gram738_left := by decide +kernel

private def box27686_20_gram738_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram730_right 0 0 1 10 (93128684350646) true).map Grid.toRows)
private def box27686_20_gram738_right : Option (Grid 12) := box27686_20_gram738_rightRows.map Grid.ofRows
private theorem box27686_20_gram738_right_eq : splitChild? row27686Orientation.signs box27686_20_gram730_right 0 0 1 10 (93128684350646) true = box27686_20_gram738_right := by decide +kernel

private def box27686_20_gram739_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram738_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_20_gram739_run0 : Option (Grid 12) := box27686_20_gram739_run0Rows.map Grid.ofRows
private theorem box27686_20_gram739_run0_eq : (box27686_20_gram738_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_20_gram739_run0 := by decide +kernel

private theorem box27686_20_gram739_run : box27686_20_gram738_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_20_gram739_run0 :=
  box27686_20_gram739_run0_eq

private def box27686_20_gram739_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram739_run0 0 0 3 7 (53227133008841) false).map Grid.toRows)
private def box27686_20_gram739_left : Option (Grid 12) := box27686_20_gram739_leftRows.map Grid.ofRows
private theorem box27686_20_gram739_left_eq : splitChild? row27686Orientation.signs box27686_20_gram739_run0 0 0 3 7 (53227133008841) false = box27686_20_gram739_left := by decide +kernel

private def box27686_20_gram739_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram739_run0 0 0 3 7 (53227133008841) true).map Grid.toRows)
private def box27686_20_gram739_right : Option (Grid 12) := box27686_20_gram739_rightRows.map Grid.ofRows
private theorem box27686_20_gram739_right_eq : splitChild? row27686Orientation.signs box27686_20_gram739_run0 0 0 3 7 (53227133008841) true = box27686_20_gram739_right := by decide +kernel

private def box27686_20_gram740_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram739_left.bind (run row27686Orientation.signs 17 0xa1848174a481847184a084909830a073807387a1403184a787a38493a37143717031))).map Grid.toRows)
private def box27686_20_gram740_run0 : Option (Grid 12) := box27686_20_gram740_run0Rows.map Grid.ofRows
private theorem box27686_20_gram740_run0_eq : (box27686_20_gram739_left.bind (run row27686Orientation.signs 17 0xa1848174a481847184a084909830a073807387a1403184a787a38493a37143717031)) = box27686_20_gram740_run0 := by decide +kernel

private theorem box27686_20_gram740_run : box27686_20_gram739_left.bind (run row27686Orientation.signs 17 0xa1848174a481847184a084909830a073807387a1403184a787a38493a37143717031) = box27686_20_gram740_run0 :=
  box27686_20_gram740_run0_eq

def box27686_20_gram740 : Tree 12 := .close 17 0xa1848174a481847184a084909830a073807387a1403184a787a38493a37143717031
private theorem box27686_20_gram740_checked : box27686_20_gram740.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram739_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram740_run (by decide +kernel)

private def box27686_20_gram741_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram739_right.bind (run row27686Orientation.signs 14 0xa184817484718490983084a7807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_20_gram741_run0 : Option (Grid 12) := box27686_20_gram741_run0Rows.map Grid.ofRows
private theorem box27686_20_gram741_run0_eq : (box27686_20_gram739_right.bind (run row27686Orientation.signs 14 0xa184817484718490983084a7807387a1403187a38493a37143717031)) = box27686_20_gram741_run0 := by decide +kernel

private theorem box27686_20_gram741_run : box27686_20_gram739_right.bind (run row27686Orientation.signs 14 0xa184817484718490983084a7807387a1403187a38493a37143717031) = box27686_20_gram741_run0 :=
  box27686_20_gram741_run0_eq

def box27686_20_gram741 : Tree 12 := .close 14 0xa184817484718490983084a7807387a1403187a38493a37143717031
private theorem box27686_20_gram741_checked : box27686_20_gram741.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram739_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram741_run (by decide +kernel)

def box27686_20_gram739 : Tree 12 := .split 3 0x435154a1a471 3 7 (53227133008841) box27686_20_gram740 box27686_20_gram741
private theorem box27686_20_gram739_checked : box27686_20_gram739.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram738_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram739_run box27686_20_gram739_left_eq box27686_20_gram739_right_eq box27686_20_gram740_checked box27686_20_gram741_checked

private def box27686_20_gram742_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram738_right.bind (run row27686Orientation.signs 5 0x4351954175a154a1a471))).map Grid.toRows)
private def box27686_20_gram742_run0 : Option (Grid 12) := box27686_20_gram742_run0Rows.map Grid.ofRows
private theorem box27686_20_gram742_run0_eq : (box27686_20_gram738_right.bind (run row27686Orientation.signs 5 0x4351954175a154a1a471)) = box27686_20_gram742_run0 := by decide +kernel

private theorem box27686_20_gram742_run : box27686_20_gram738_right.bind (run row27686Orientation.signs 5 0x4351954175a154a1a471) = box27686_20_gram742_run0 :=
  box27686_20_gram742_run0_eq

private def box27686_20_gram742_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram742_run0 0 0 3 7 (53227133008841) false).map Grid.toRows)
private def box27686_20_gram742_left : Option (Grid 12) := box27686_20_gram742_leftRows.map Grid.ofRows
private theorem box27686_20_gram742_left_eq : splitChild? row27686Orientation.signs box27686_20_gram742_run0 0 0 3 7 (53227133008841) false = box27686_20_gram742_left := by decide +kernel

private def box27686_20_gram742_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram742_run0 0 0 3 7 (53227133008841) true).map Grid.toRows)
private def box27686_20_gram742_right : Option (Grid 12) := box27686_20_gram742_rightRows.map Grid.ofRows
private theorem box27686_20_gram742_right_eq : splitChild? row27686Orientation.signs box27686_20_gram742_run0 0 0 3 7 (53227133008841) true = box27686_20_gram742_right := by decide +kernel

private def box27686_20_gram743_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram742_left.bind (run row27686Orientation.signs 31 0x987387a197318190719491749783807387a1903181939873917397319810917497839840849384a098308473807387a187a3a073a3414031a37143717031))).map Grid.toRows)
private def box27686_20_gram743_run0 : Option (Grid 12) := box27686_20_gram743_run0Rows.map Grid.ofRows
private theorem box27686_20_gram743_run0_eq : (box27686_20_gram742_left.bind (run row27686Orientation.signs 31 0x987387a197318190719491749783807387a1903181939873917397319810917497839840849384a098308473807387a187a3a073a3414031a37143717031)) = box27686_20_gram743_run0 := by decide +kernel

private theorem box27686_20_gram743_run : box27686_20_gram742_left.bind (run row27686Orientation.signs 31 0x987387a197318190719491749783807387a1903181939873917397319810917497839840849384a098308473807387a187a3a073a3414031a37143717031) = box27686_20_gram743_run0 :=
  box27686_20_gram743_run0_eq

def box27686_20_gram743 : Tree 12 := .close 31 0x987387a197318190719491749783807387a1903181939873917397319810917497839840849384a098308473807387a187a3a073a3414031a37143717031
private theorem box27686_20_gram743_checked : box27686_20_gram743.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram742_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram743_run (by decide +kernel)

private def box27686_20_gram744_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram742_right.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_20_gram744_run0 : Option (Grid 12) := box27686_20_gram744_run0Rows.map Grid.ofRows
private theorem box27686_20_gram744_run0_eq : (box27686_20_gram742_right.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_20_gram744_run0 := by decide +kernel

private theorem box27686_20_gram744_run : box27686_20_gram742_right.bind (run row27686Orientation.signs 2 0x40314371) = box27686_20_gram744_run0 :=
  box27686_20_gram744_run0_eq

private def box27686_20_gram744_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram744_run0 0 0 1 7 (-81674856769581) false).map Grid.toRows)
private def box27686_20_gram744_left : Option (Grid 12) := box27686_20_gram744_leftRows.map Grid.ofRows
private theorem box27686_20_gram744_left_eq : splitChild? row27686Orientation.signs box27686_20_gram744_run0 0 0 1 7 (-81674856769581) false = box27686_20_gram744_left := by decide +kernel

private def box27686_20_gram744_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram744_run0 0 0 1 7 (-81674856769581) true).map Grid.toRows)
private def box27686_20_gram744_right : Option (Grid 12) := box27686_20_gram744_rightRows.map Grid.ofRows
private theorem box27686_20_gram744_right_eq : splitChild? row27686Orientation.signs box27686_20_gram744_run0 0 0 1 7 (-81674856769581) true = box27686_20_gram744_right := by decide +kernel

private def box27686_20_gram745_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram744_left.bind (run row27686Orientation.signs 22 0x10a550a4a0949074a98397839873a07387a198715471a3414031974087a3914375a1a471a371437197317031))).map Grid.toRows)
private def box27686_20_gram745_run0 : Option (Grid 12) := box27686_20_gram745_run0Rows.map Grid.ofRows
private theorem box27686_20_gram745_run0_eq : (box27686_20_gram744_left.bind (run row27686Orientation.signs 22 0x10a550a4a0949074a98397839873a07387a198715471a3414031974087a3914375a1a471a371437197317031)) = box27686_20_gram745_run0 := by decide +kernel

private theorem box27686_20_gram745_run : box27686_20_gram744_left.bind (run row27686Orientation.signs 22 0x10a550a4a0949074a98397839873a07387a198715471a3414031974087a3914375a1a471a371437197317031) = box27686_20_gram745_run0 :=
  box27686_20_gram745_run0_eq

def box27686_20_gram745 : Tree 12 := .close 22 0x10a550a4a0949074a98397839873a07387a198715471a3414031974087a3914375a1a471a371437197317031
private theorem box27686_20_gram745_checked : box27686_20_gram745.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram744_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram745_run (by decide +kernel)

private def box27686_20_gram746_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram744_right.bind (run row27686Orientation.signs 24 0x817487a1849381939173984384718430981091749783807387a198714031974087a39753954391435471a37143717031))).map Grid.toRows)
private def box27686_20_gram746_run0 : Option (Grid 12) := box27686_20_gram746_run0Rows.map Grid.ofRows
private theorem box27686_20_gram746_run0_eq : (box27686_20_gram744_right.bind (run row27686Orientation.signs 24 0x817487a1849381939173984384718430981091749783807387a198714031974087a39753954391435471a37143717031)) = box27686_20_gram746_run0 := by decide +kernel

private theorem box27686_20_gram746_run : box27686_20_gram744_right.bind (run row27686Orientation.signs 24 0x817487a1849381939173984384718430981091749783807387a198714031974087a39753954391435471a37143717031) = box27686_20_gram746_run0 :=
  box27686_20_gram746_run0_eq

def box27686_20_gram746 : Tree 12 := .close 24 0x817487a1849381939173984384718430981091749783807387a198714031974087a39753954391435471a37143717031
private theorem box27686_20_gram746_checked : box27686_20_gram746.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram744_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram746_run (by decide +kernel)

def box27686_20_gram744 : Tree 12 := .split 2 0x40314371 1 7 (-81674856769581) box27686_20_gram745 box27686_20_gram746
private theorem box27686_20_gram744_checked : box27686_20_gram744.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram742_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram744_run box27686_20_gram744_left_eq box27686_20_gram744_right_eq box27686_20_gram745_checked box27686_20_gram746_checked

def box27686_20_gram742 : Tree 12 := .split 5 0x4351954175a154a1a471 3 7 (53227133008841) box27686_20_gram743 box27686_20_gram744
private theorem box27686_20_gram742_checked : box27686_20_gram742.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram738_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram742_run box27686_20_gram742_left_eq box27686_20_gram742_right_eq box27686_20_gram743_checked box27686_20_gram744_checked

def box27686_20_gram738 : Tree 12 := .split 0 0x0 1 10 (93128684350646) box27686_20_gram739 box27686_20_gram742
private theorem box27686_20_gram738_checked : box27686_20_gram738.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram730_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram738_run box27686_20_gram738_left_eq box27686_20_gram738_right_eq box27686_20_gram739_checked box27686_20_gram742_checked

def box27686_20_gram730 : Tree 12 := .split 0 0x0 1 7 (-93128684350647) box27686_20_gram731 box27686_20_gram738
private theorem box27686_20_gram730_checked : box27686_20_gram730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram714_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram730_run box27686_20_gram730_left_eq box27686_20_gram730_right_eq box27686_20_gram731_checked box27686_20_gram738_checked

def box27686_20_gram714 : Tree 12 := .split 0 0x0 3 7 (41347146304805) box27686_20_gram715 box27686_20_gram730
private theorem box27686_20_gram714_checked : box27686_20_gram714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram684_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram714_run box27686_20_gram714_left_eq box27686_20_gram714_right_eq box27686_20_gram715_checked box27686_20_gram730_checked

def box27686_20_gram684 : Tree 12 := .split 0 0x0 1 10 (70221029188514) box27686_20_gram685 box27686_20_gram714
theorem box27686_20_gram684_checked : box27686_20_gram684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram683_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram684_run box27686_20_gram684_left_eq box27686_20_gram684_right_eq box27686_20_gram685_checked box27686_20_gram714_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
