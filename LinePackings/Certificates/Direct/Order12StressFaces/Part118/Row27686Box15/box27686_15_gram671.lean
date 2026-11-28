module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box15.Bounds

/-! # Gram checks for row 27686 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_15_gram671_run : box27686_15_gram670_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram670_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram670_left

private def box27686_15_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram670_left 0 0 1 10 (67952274218334) false).map Grid.toRows)
private def box27686_15_gram671_left : Option (Grid 12) := box27686_15_gram671_leftRows.map Grid.ofRows
private theorem box27686_15_gram671_left_eq : splitChild? row27686Orientation.signs box27686_15_gram670_left 0 0 1 10 (67952274218334) false = box27686_15_gram671_left := by decide +kernel

private def box27686_15_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram670_left 0 0 1 10 (67952274218334) true).map Grid.toRows)
private def box27686_15_gram671_right : Option (Grid 12) := box27686_15_gram671_rightRows.map Grid.ofRows
private theorem box27686_15_gram671_right_eq : splitChild? row27686Orientation.signs box27686_15_gram670_left 0 0 1 10 (67952274218334) true = box27686_15_gram671_right := by decide +kernel

private theorem box27686_15_gram672_run : box27686_15_gram671_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram671_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram671_left

private def box27686_15_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram671_left 0 0 3 7 (87226717654262) false).map Grid.toRows)
private def box27686_15_gram672_left : Option (Grid 12) := box27686_15_gram672_leftRows.map Grid.ofRows
private theorem box27686_15_gram672_left_eq : splitChild? row27686Orientation.signs box27686_15_gram671_left 0 0 3 7 (87226717654262) false = box27686_15_gram672_left := by decide +kernel

private def box27686_15_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram671_left 0 0 3 7 (87226717654262) true).map Grid.toRows)
private def box27686_15_gram672_right : Option (Grid 12) := box27686_15_gram672_rightRows.map Grid.ofRows
private theorem box27686_15_gram672_right_eq : splitChild? row27686Orientation.signs box27686_15_gram671_left 0 0 3 7 (87226717654262) true = box27686_15_gram672_right := by decide +kernel

private theorem box27686_15_gram673_run : box27686_15_gram672_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram672_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram672_left

private def box27686_15_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram672_left 0 0 1 7 (-91084123580941) false).map Grid.toRows)
private def box27686_15_gram673_left : Option (Grid 12) := box27686_15_gram673_leftRows.map Grid.ofRows
private theorem box27686_15_gram673_left_eq : splitChild? row27686Orientation.signs box27686_15_gram672_left 0 0 1 7 (-91084123580941) false = box27686_15_gram673_left := by decide +kernel

private def box27686_15_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram672_left 0 0 1 7 (-91084123580941) true).map Grid.toRows)
private def box27686_15_gram673_right : Option (Grid 12) := box27686_15_gram673_rightRows.map Grid.ofRows
private theorem box27686_15_gram673_right_eq : splitChild? row27686Orientation.signs box27686_15_gram672_left 0 0 1 7 (-91084123580941) true = box27686_15_gram673_right := by decide +kernel

private def box27686_15_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram673_left.bind (run row27686Orientation.signs 11 0x82733210a25121303210213032102173327187319230))).map Grid.toRows)
private def box27686_15_gram674_run0 : Option (Grid 12) := box27686_15_gram674_run0Rows.map Grid.ofRows
private theorem box27686_15_gram674_run0_eq : (box27686_15_gram673_left.bind (run row27686Orientation.signs 11 0x82733210a25121303210213032102173327187319230)) = box27686_15_gram674_run0 := by decide +kernel

private theorem box27686_15_gram674_run : box27686_15_gram673_left.bind (run row27686Orientation.signs 11 0x82733210a25121303210213032102173327187319230) = box27686_15_gram674_run0 :=
  box27686_15_gram674_run0_eq

private def box27686_15_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram674_run0 0 0 1 10 (44820424855727) false).map Grid.toRows)
private def box27686_15_gram674_left : Option (Grid 12) := box27686_15_gram674_leftRows.map Grid.ofRows
private theorem box27686_15_gram674_left_eq : splitChild? row27686Orientation.signs box27686_15_gram674_run0 0 0 1 10 (44820424855727) false = box27686_15_gram674_left := by decide +kernel

private def box27686_15_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram674_run0 0 0 1 10 (44820424855727) true).map Grid.toRows)
private def box27686_15_gram674_right : Option (Grid 12) := box27686_15_gram674_rightRows.map Grid.ofRows
private theorem box27686_15_gram674_right_eq : splitChild? row27686Orientation.signs box27686_15_gram674_run0 0 0 1 10 (44820424855727) true = box27686_15_gram674_right := by decide +kernel

private def box27686_15_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram674_left.bind (run row27686Orientation.signs 8 0x81a7a1877183817387a1872182a1a271))).map Grid.toRows)
private def box27686_15_gram675_run0 : Option (Grid 12) := box27686_15_gram675_run0Rows.map Grid.ofRows
private theorem box27686_15_gram675_run0_eq : (box27686_15_gram674_left.bind (run row27686Orientation.signs 8 0x81a7a1877183817387a1872182a1a271)) = box27686_15_gram675_run0 := by decide +kernel

private theorem box27686_15_gram675_run : box27686_15_gram674_left.bind (run row27686Orientation.signs 8 0x81a7a1877183817387a1872182a1a271) = box27686_15_gram675_run0 :=
  box27686_15_gram675_run0_eq

def box27686_15_gram675 : Tree 12 := .close 8 0x81a7a1877183817387a1872182a1a271
private theorem box27686_15_gram675_checked : box27686_15_gram675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram674_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram675_run (by decide +kernel)

private def box27686_15_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram674_right.bind (run row27686Orientation.signs 4 0xa32175a1a471a271))).map Grid.toRows)
private def box27686_15_gram676_run0 : Option (Grid 12) := box27686_15_gram676_run0Rows.map Grid.ofRows
private theorem box27686_15_gram676_run0_eq : (box27686_15_gram674_right.bind (run row27686Orientation.signs 4 0xa32175a1a471a271)) = box27686_15_gram676_run0 := by decide +kernel

private theorem box27686_15_gram676_run : box27686_15_gram674_right.bind (run row27686Orientation.signs 4 0xa32175a1a471a271) = box27686_15_gram676_run0 :=
  box27686_15_gram676_run0_eq

private def box27686_15_gram676_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram676_run0 0 0 3 7 (75275052380290) false).map Grid.toRows)
private def box27686_15_gram676_left : Option (Grid 12) := box27686_15_gram676_leftRows.map Grid.ofRows
private theorem box27686_15_gram676_left_eq : splitChild? row27686Orientation.signs box27686_15_gram676_run0 0 0 3 7 (75275052380290) false = box27686_15_gram676_left := by decide +kernel

private def box27686_15_gram676_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram676_run0 0 0 3 7 (75275052380290) true).map Grid.toRows)
private def box27686_15_gram676_right : Option (Grid 12) := box27686_15_gram676_rightRows.map Grid.ofRows
private theorem box27686_15_gram676_right_eq : splitChild? row27686Orientation.signs box27686_15_gram676_run0 0 0 3 7 (75275052380290) true = box27686_15_gram676_right := by decide +kernel

private def box27686_15_gram677_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram676_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_15_gram677_run0 : Option (Grid 12) := box27686_15_gram677_run0Rows.map Grid.ofRows
private theorem box27686_15_gram677_run0_eq : (box27686_15_gram676_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_15_gram677_run0 := by decide +kernel

private theorem box27686_15_gram677_run : box27686_15_gram676_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_15_gram677_run0 :=
  box27686_15_gram677_run0_eq

private def box27686_15_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram677_run0 0 0 1 7 (-102650048262245) false).map Grid.toRows)
private def box27686_15_gram677_left : Option (Grid 12) := box27686_15_gram677_leftRows.map Grid.ofRows
private theorem box27686_15_gram677_left_eq : splitChild? row27686Orientation.signs box27686_15_gram677_run0 0 0 1 7 (-102650048262245) false = box27686_15_gram677_left := by decide +kernel

private def box27686_15_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram677_run0 0 0 1 7 (-102650048262245) true).map Grid.toRows)
private def box27686_15_gram677_right : Option (Grid 12) := box27686_15_gram677_rightRows.map Grid.ofRows
private theorem box27686_15_gram677_right_eq : splitChild? row27686Orientation.signs box27686_15_gram677_run0 0 0 1 7 (-102650048262245) true = box27686_15_gram677_right := by decide +kernel

private def box27686_15_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram677_left.bind (run row27686Orientation.signs 5 0x71a881a787a3a3718731))).map Grid.toRows)
private def box27686_15_gram678_run0 : Option (Grid 12) := box27686_15_gram678_run0Rows.map Grid.ofRows
private theorem box27686_15_gram678_run0_eq : (box27686_15_gram677_left.bind (run row27686Orientation.signs 5 0x71a881a787a3a3718731)) = box27686_15_gram678_run0 := by decide +kernel

private theorem box27686_15_gram678_run : box27686_15_gram677_left.bind (run row27686Orientation.signs 5 0x71a881a787a3a3718731) = box27686_15_gram678_run0 :=
  box27686_15_gram678_run0_eq

def box27686_15_gram678 : Tree 12 := .close 5 0x71a881a787a3a3718731
private theorem box27686_15_gram678_checked : box27686_15_gram678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram677_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram678_run (by decide +kernel)

private def box27686_15_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram677_right.bind (run row27686Orientation.signs 15 0x987387a19841974184a084a787a38493a083a07380739143a37143717031))).map Grid.toRows)
private def box27686_15_gram679_run0 : Option (Grid 12) := box27686_15_gram679_run0Rows.map Grid.ofRows
private theorem box27686_15_gram679_run0_eq : (box27686_15_gram677_right.bind (run row27686Orientation.signs 15 0x987387a19841974184a084a787a38493a083a07380739143a37143717031)) = box27686_15_gram679_run0 := by decide +kernel

private theorem box27686_15_gram679_run : box27686_15_gram677_right.bind (run row27686Orientation.signs 15 0x987387a19841974184a084a787a38493a083a07380739143a37143717031) = box27686_15_gram679_run0 :=
  box27686_15_gram679_run0_eq

def box27686_15_gram679 : Tree 12 := .close 15 0x987387a19841974184a084a787a38493a083a07380739143a37143717031
private theorem box27686_15_gram679_checked : box27686_15_gram679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram677_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram679_run (by decide +kernel)

def box27686_15_gram677 : Tree 12 := .split 1 0x9173 1 7 (-102650048262245) box27686_15_gram678 box27686_15_gram679
private theorem box27686_15_gram677_checked : box27686_15_gram677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram676_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram677_run box27686_15_gram677_left_eq box27686_15_gram677_right_eq box27686_15_gram678_checked box27686_15_gram679_checked

private def box27686_15_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram676_right.bind (run row27686Orientation.signs 28 0x70a8a09880a7a983a073807387a27082983282a1a281a081a271a051a941923180318230213081a78273917380735073a371327187317031))).map Grid.toRows)
private def box27686_15_gram680_run0 : Option (Grid 12) := box27686_15_gram680_run0Rows.map Grid.ofRows
private theorem box27686_15_gram680_run0_eq : (box27686_15_gram676_right.bind (run row27686Orientation.signs 28 0x70a8a09880a7a983a073807387a27082983282a1a281a081a271a051a941923180318230213081a78273917380735073a371327187317031)) = box27686_15_gram680_run0 := by decide +kernel

private theorem box27686_15_gram680_run : box27686_15_gram676_right.bind (run row27686Orientation.signs 28 0x70a8a09880a7a983a073807387a27082983282a1a281a081a271a051a941923180318230213081a78273917380735073a371327187317031) = box27686_15_gram680_run0 :=
  box27686_15_gram680_run0_eq

def box27686_15_gram680 : Tree 12 := .close 28 0x70a8a09880a7a983a073807387a27082983282a1a281a081a271a051a941923180318230213081a78273917380735073a371327187317031
private theorem box27686_15_gram680_checked : box27686_15_gram680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram676_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram680_run (by decide +kernel)

def box27686_15_gram676 : Tree 12 := .split 4 0xa32175a1a471a271 3 7 (75275052380290) box27686_15_gram677 box27686_15_gram680
private theorem box27686_15_gram676_checked : box27686_15_gram676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram674_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram676_run box27686_15_gram676_left_eq box27686_15_gram676_right_eq box27686_15_gram677_checked box27686_15_gram680_checked

def box27686_15_gram674 : Tree 12 := .split 11 0x82733210a25121303210213032102173327187319230 1 10 (44820424855727) box27686_15_gram675 box27686_15_gram676
private theorem box27686_15_gram674_checked : box27686_15_gram674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram673_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram674_run box27686_15_gram674_left_eq box27686_15_gram674_right_eq box27686_15_gram675_checked box27686_15_gram676_checked

private def box27686_15_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram673_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_15_gram681_run0 : Option (Grid 12) := box27686_15_gram681_run0Rows.map Grid.ofRows
private theorem box27686_15_gram681_run0_eq : (box27686_15_gram673_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_15_gram681_run0 := by decide +kernel

private theorem box27686_15_gram681_run : box27686_15_gram673_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_15_gram681_run0 :=
  box27686_15_gram681_run0_eq

private def box27686_15_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram681_run0 0 0 1 10 (44820424855727) false).map Grid.toRows)
private def box27686_15_gram681_left : Option (Grid 12) := box27686_15_gram681_leftRows.map Grid.ofRows
private theorem box27686_15_gram681_left_eq : splitChild? row27686Orientation.signs box27686_15_gram681_run0 0 0 1 10 (44820424855727) false = box27686_15_gram681_left := by decide +kernel

private def box27686_15_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram681_run0 0 0 1 10 (44820424855727) true).map Grid.toRows)
private def box27686_15_gram681_right : Option (Grid 12) := box27686_15_gram681_rightRows.map Grid.ofRows
private theorem box27686_15_gram681_right_eq : splitChild? row27686Orientation.signs box27686_15_gram681_run0 0 0 1 10 (44820424855727) true = box27686_15_gram681_right := by decide +kernel

private def box27686_15_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram681_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_15_gram682_run0 : Option (Grid 12) := box27686_15_gram682_run0Rows.map Grid.ofRows
private theorem box27686_15_gram682_run0_eq : (box27686_15_gram681_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_15_gram682_run0 := by decide +kernel

private theorem box27686_15_gram682_run : box27686_15_gram681_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_15_gram682_run0 :=
  box27686_15_gram682_run0_eq

def box27686_15_gram682 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_15_gram682_checked : box27686_15_gram682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram681_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram682_run (by decide +kernel)

private def box27686_15_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram681_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_15_gram683_run0 : Option (Grid 12) := box27686_15_gram683_run0Rows.map Grid.ofRows
private theorem box27686_15_gram683_run0_eq : (box27686_15_gram681_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_15_gram683_run0 := by decide +kernel

private theorem box27686_15_gram683_run : box27686_15_gram681_right.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_15_gram683_run0 :=
  box27686_15_gram683_run0_eq

def box27686_15_gram683 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_15_gram683_checked : box27686_15_gram683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram681_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram683_run (by decide +kernel)

def box27686_15_gram681 : Tree 12 := .split 2 0x84717031 1 10 (44820424855727) box27686_15_gram682 box27686_15_gram683
private theorem box27686_15_gram681_checked : box27686_15_gram681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram673_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram681_run box27686_15_gram681_left_eq box27686_15_gram681_right_eq box27686_15_gram682_checked box27686_15_gram683_checked

def box27686_15_gram673 : Tree 12 := .split 0 0x0 1 7 (-91084123580941) box27686_15_gram674 box27686_15_gram681
private theorem box27686_15_gram673_checked : box27686_15_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram672_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram673_run box27686_15_gram673_left_eq box27686_15_gram673_right_eq box27686_15_gram674_checked box27686_15_gram681_checked

private def box27686_15_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram672_right.bind (run row27686Orientation.signs 8 0x21303210a27382732130321021303271))).map Grid.toRows)
private def box27686_15_gram684_run0 : Option (Grid 12) := box27686_15_gram684_run0Rows.map Grid.ofRows
private theorem box27686_15_gram684_run0_eq : (box27686_15_gram672_right.bind (run row27686Orientation.signs 8 0x21303210a27382732130321021303271)) = box27686_15_gram684_run0 := by decide +kernel

private theorem box27686_15_gram684_run : box27686_15_gram672_right.bind (run row27686Orientation.signs 8 0x21303210a27382732130321021303271) = box27686_15_gram684_run0 :=
  box27686_15_gram684_run0_eq

private def box27686_15_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram684_run0 0 0 1 7 (-91084123580941) false).map Grid.toRows)
private def box27686_15_gram684_left : Option (Grid 12) := box27686_15_gram684_leftRows.map Grid.ofRows
private theorem box27686_15_gram684_left_eq : splitChild? row27686Orientation.signs box27686_15_gram684_run0 0 0 1 7 (-91084123580941) false = box27686_15_gram684_left := by decide +kernel

private def box27686_15_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram684_run0 0 0 1 7 (-91084123580941) true).map Grid.toRows)
private def box27686_15_gram684_right : Option (Grid 12) := box27686_15_gram684_rightRows.map Grid.ofRows
private theorem box27686_15_gram684_right_eq : splitChild? row27686Orientation.signs box27686_15_gram684_run0 0 0 1 7 (-91084123580941) true = box27686_15_gram684_right := by decide +kernel

private def box27686_15_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram684_left.bind (run row27686Orientation.signs 4 0x81a7a18787a18731))).map Grid.toRows)
private def box27686_15_gram685_run0 : Option (Grid 12) := box27686_15_gram685_run0Rows.map Grid.ofRows
private theorem box27686_15_gram685_run0_eq : (box27686_15_gram684_left.bind (run row27686Orientation.signs 4 0x81a7a18787a18731)) = box27686_15_gram685_run0 := by decide +kernel

private theorem box27686_15_gram685_run : box27686_15_gram684_left.bind (run row27686Orientation.signs 4 0x81a7a18787a18731) = box27686_15_gram685_run0 :=
  box27686_15_gram685_run0_eq

def box27686_15_gram685 : Tree 12 := .close 4 0x81a7a18787a18731
private theorem box27686_15_gram685_checked : box27686_15_gram685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram684_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram685_run (by decide +kernel)

private def box27686_15_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram684_right.bind (run row27686Orientation.signs 7 0x71a881a787a1872182a1a2718731))).map Grid.toRows)
private def box27686_15_gram686_run0 : Option (Grid 12) := box27686_15_gram686_run0Rows.map Grid.ofRows
private theorem box27686_15_gram686_run0_eq : (box27686_15_gram684_right.bind (run row27686Orientation.signs 7 0x71a881a787a1872182a1a2718731)) = box27686_15_gram686_run0 := by decide +kernel

private theorem box27686_15_gram686_run : box27686_15_gram684_right.bind (run row27686Orientation.signs 7 0x71a881a787a1872182a1a2718731) = box27686_15_gram686_run0 :=
  box27686_15_gram686_run0_eq

def box27686_15_gram686 : Tree 12 := .close 7 0x71a881a787a1872182a1a2718731
private theorem box27686_15_gram686_checked : box27686_15_gram686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram684_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram686_run (by decide +kernel)

def box27686_15_gram684 : Tree 12 := .split 8 0x21303210a27382732130321021303271 1 7 (-91084123580941) box27686_15_gram685 box27686_15_gram686
private theorem box27686_15_gram684_checked : box27686_15_gram684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram672_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram684_run box27686_15_gram684_left_eq box27686_15_gram684_right_eq box27686_15_gram685_checked box27686_15_gram686_checked

def box27686_15_gram672 : Tree 12 := .split 0 0x0 3 7 (87226717654262) box27686_15_gram673 box27686_15_gram684
private theorem box27686_15_gram672_checked : box27686_15_gram672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram671_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram672_run box27686_15_gram672_left_eq box27686_15_gram672_right_eq box27686_15_gram673_checked box27686_15_gram684_checked

private theorem box27686_15_gram687_run : box27686_15_gram671_right.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram671_right :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram671_right

private def box27686_15_gram687_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram671_right 0 0 3 7 (87226717654262) false).map Grid.toRows)
private def box27686_15_gram687_left : Option (Grid 12) := box27686_15_gram687_leftRows.map Grid.ofRows
private theorem box27686_15_gram687_left_eq : splitChild? row27686Orientation.signs box27686_15_gram671_right 0 0 3 7 (87226717654262) false = box27686_15_gram687_left := by decide +kernel

private def box27686_15_gram687_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram671_right 0 0 3 7 (87226717654262) true).map Grid.toRows)
private def box27686_15_gram687_right : Option (Grid 12) := box27686_15_gram687_rightRows.map Grid.ofRows
private theorem box27686_15_gram687_right_eq : splitChild? row27686Orientation.signs box27686_15_gram671_right 0 0 3 7 (87226717654262) true = box27686_15_gram687_right := by decide +kernel

private theorem box27686_15_gram688_run : box27686_15_gram687_left.bind (run row27686Orientation.signs 0 0x0) = box27686_15_gram687_left :=
  run_from_zero row27686Orientation.signs 0 box27686_15_gram687_left

private def box27686_15_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram687_left 0 0 1 7 (-91084123580941) false).map Grid.toRows)
private def box27686_15_gram688_left : Option (Grid 12) := box27686_15_gram688_leftRows.map Grid.ofRows
private theorem box27686_15_gram688_left_eq : splitChild? row27686Orientation.signs box27686_15_gram687_left 0 0 1 7 (-91084123580941) false = box27686_15_gram688_left := by decide +kernel

private def box27686_15_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram687_left 0 0 1 7 (-91084123580941) true).map Grid.toRows)
private def box27686_15_gram688_right : Option (Grid 12) := box27686_15_gram688_rightRows.map Grid.ofRows
private theorem box27686_15_gram688_right_eq : splitChild? row27686Orientation.signs box27686_15_gram687_left 0 0 1 7 (-91084123580941) true = box27686_15_gram688_right := by decide +kernel

private def box27686_15_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram688_left.bind (run row27686Orientation.signs 12 0x21303210a2732130321091732173a3714371327187317031))).map Grid.toRows)
private def box27686_15_gram689_run0 : Option (Grid 12) := box27686_15_gram689_run0Rows.map Grid.ofRows
private theorem box27686_15_gram689_run0_eq : (box27686_15_gram688_left.bind (run row27686Orientation.signs 12 0x21303210a2732130321091732173a3714371327187317031)) = box27686_15_gram689_run0 := by decide +kernel

private theorem box27686_15_gram689_run : box27686_15_gram688_left.bind (run row27686Orientation.signs 12 0x21303210a2732130321091732173a3714371327187317031) = box27686_15_gram689_run0 :=
  box27686_15_gram689_run0_eq

private def box27686_15_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram689_run0 0 0 1 10 (91084123580941) false).map Grid.toRows)
private def box27686_15_gram689_left : Option (Grid 12) := box27686_15_gram689_leftRows.map Grid.ofRows
private theorem box27686_15_gram689_left_eq : splitChild? row27686Orientation.signs box27686_15_gram689_run0 0 0 1 10 (91084123580941) false = box27686_15_gram689_left := by decide +kernel

private def box27686_15_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram689_run0 0 0 1 10 (91084123580941) true).map Grid.toRows)
private def box27686_15_gram689_right : Option (Grid 12) := box27686_15_gram689_rightRows.map Grid.ofRows
private theorem box27686_15_gram689_right_eq : splitChild? row27686Orientation.signs box27686_15_gram689_run0 0 0 1 10 (91084123580941) true = box27686_15_gram689_right := by decide +kernel

private def box27686_15_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram689_left.bind (run row27686Orientation.signs 9 0xa3414351a051a941507375a154a1a471a271))).map Grid.toRows)
private def box27686_15_gram690_run0 : Option (Grid 12) := box27686_15_gram690_run0Rows.map Grid.ofRows
private theorem box27686_15_gram690_run0_eq : (box27686_15_gram689_left.bind (run row27686Orientation.signs 9 0xa3414351a051a941507375a154a1a471a271)) = box27686_15_gram690_run0 := by decide +kernel

private theorem box27686_15_gram690_run : box27686_15_gram689_left.bind (run row27686Orientation.signs 9 0xa3414351a051a941507375a154a1a471a271) = box27686_15_gram690_run0 :=
  box27686_15_gram690_run0_eq

private def box27686_15_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram690_run0 0 0 3 7 (75275052380290) false).map Grid.toRows)
private def box27686_15_gram690_left : Option (Grid 12) := box27686_15_gram690_leftRows.map Grid.ofRows
private theorem box27686_15_gram690_left_eq : splitChild? row27686Orientation.signs box27686_15_gram690_run0 0 0 3 7 (75275052380290) false = box27686_15_gram690_left := by decide +kernel

private def box27686_15_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram690_run0 0 0 3 7 (75275052380290) true).map Grid.toRows)
private def box27686_15_gram690_right : Option (Grid 12) := box27686_15_gram690_rightRows.map Grid.ofRows
private theorem box27686_15_gram690_right_eq : splitChild? row27686Orientation.signs box27686_15_gram690_run0 0 0 3 7 (75275052380290) true = box27686_15_gram690_right := by decide +kernel

private def box27686_15_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram690_left.bind (run row27686Orientation.signs 22 0x80a4a0948493a983a34198a0a490a983984084938073984084a787a38493a073a34140318073a37143717031))).map Grid.toRows)
private def box27686_15_gram691_run0 : Option (Grid 12) := box27686_15_gram691_run0Rows.map Grid.ofRows
private theorem box27686_15_gram691_run0_eq : (box27686_15_gram690_left.bind (run row27686Orientation.signs 22 0x80a4a0948493a983a34198a0a490a983984084938073984084a787a38493a073a34140318073a37143717031)) = box27686_15_gram691_run0 := by decide +kernel

private theorem box27686_15_gram691_run : box27686_15_gram690_left.bind (run row27686Orientation.signs 22 0x80a4a0948493a983a34198a0a490a983984084938073984084a787a38493a073a34140318073a37143717031) = box27686_15_gram691_run0 :=
  box27686_15_gram691_run0_eq

def box27686_15_gram691 : Tree 12 := .close 22 0x80a4a0948493a983a34198a0a490a983984084938073984084a787a38493a073a34140318073a37143717031
private theorem box27686_15_gram691_checked : box27686_15_gram691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram690_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram691_run (by decide +kernel)

private def box27686_15_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram690_right.bind (run row27686Orientation.signs 13 0x90a8a983807387a1a32187a0a94098302130a073807332717031))).map Grid.toRows)
private def box27686_15_gram692_run0 : Option (Grid 12) := box27686_15_gram692_run0Rows.map Grid.ofRows
private theorem box27686_15_gram692_run0_eq : (box27686_15_gram690_right.bind (run row27686Orientation.signs 13 0x90a8a983807387a1a32187a0a94098302130a073807332717031)) = box27686_15_gram692_run0 := by decide +kernel

private theorem box27686_15_gram692_run : box27686_15_gram690_right.bind (run row27686Orientation.signs 13 0x90a8a983807387a1a32187a0a94098302130a073807332717031) = box27686_15_gram692_run0 :=
  box27686_15_gram692_run0_eq

def box27686_15_gram692 : Tree 12 := .close 13 0x90a8a983807387a1a32187a0a94098302130a073807332717031
private theorem box27686_15_gram692_checked : box27686_15_gram692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram690_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram692_run (by decide +kernel)

def box27686_15_gram690 : Tree 12 := .split 9 0xa3414351a051a941507375a154a1a471a271 3 7 (75275052380290) box27686_15_gram691 box27686_15_gram692
private theorem box27686_15_gram690_checked : box27686_15_gram690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram689_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram690_run box27686_15_gram690_left_eq box27686_15_gram690_right_eq box27686_15_gram691_checked box27686_15_gram692_checked

private def box27686_15_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram689_right.bind (run row27686Orientation.signs 9 0xa34140314351a051507375a154a1a471a941))).map Grid.toRows)
private def box27686_15_gram693_run0 : Option (Grid 12) := box27686_15_gram693_run0Rows.map Grid.ofRows
private theorem box27686_15_gram693_run0_eq : (box27686_15_gram689_right.bind (run row27686Orientation.signs 9 0xa34140314351a051507375a154a1a471a941)) = box27686_15_gram693_run0 := by decide +kernel

private theorem box27686_15_gram693_run : box27686_15_gram689_right.bind (run row27686Orientation.signs 9 0xa34140314351a051507375a154a1a471a941) = box27686_15_gram693_run0 :=
  box27686_15_gram693_run0_eq

private def box27686_15_gram693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram693_run0 0 0 3 7 (75275052380290) false).map Grid.toRows)
private def box27686_15_gram693_left : Option (Grid 12) := box27686_15_gram693_leftRows.map Grid.ofRows
private theorem box27686_15_gram693_left_eq : splitChild? row27686Orientation.signs box27686_15_gram693_run0 0 0 3 7 (75275052380290) false = box27686_15_gram693_left := by decide +kernel

private def box27686_15_gram693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram693_run0 0 0 3 7 (75275052380290) true).map Grid.toRows)
private def box27686_15_gram693_right : Option (Grid 12) := box27686_15_gram693_rightRows.map Grid.ofRows
private theorem box27686_15_gram693_right_eq : splitChild? row27686Orientation.signs box27686_15_gram693_run0 0 0 3 7 (75275052380290) true = box27686_15_gram693_right := by decide +kernel

private def box27686_15_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram693_left.bind (run row27686Orientation.signs 18 0x9174978387a198a087a0a983807387a09830807387a0a940807387a0a0738073a3717031))).map Grid.toRows)
private def box27686_15_gram694_run0 : Option (Grid 12) := box27686_15_gram694_run0Rows.map Grid.ofRows
private theorem box27686_15_gram694_run0_eq : (box27686_15_gram693_left.bind (run row27686Orientation.signs 18 0x9174978387a198a087a0a983807387a09830807387a0a940807387a0a0738073a3717031)) = box27686_15_gram694_run0 := by decide +kernel

private theorem box27686_15_gram694_run : box27686_15_gram693_left.bind (run row27686Orientation.signs 18 0x9174978387a198a087a0a983807387a09830807387a0a940807387a0a0738073a3717031) = box27686_15_gram694_run0 :=
  box27686_15_gram694_run0_eq

def box27686_15_gram694 : Tree 12 := .close 18 0x9174978387a198a087a0a983807387a09830807387a0a940807387a0a0738073a3717031
private theorem box27686_15_gram694_checked : box27686_15_gram694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram693_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram694_run (by decide +kernel)

private def box27686_15_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram693_right.bind (run row27686Orientation.signs 14 0x90a8a9838073984187a084a0a940983084a784939173a07380737031))).map Grid.toRows)
private def box27686_15_gram695_run0 : Option (Grid 12) := box27686_15_gram695_run0Rows.map Grid.ofRows
private theorem box27686_15_gram695_run0_eq : (box27686_15_gram693_right.bind (run row27686Orientation.signs 14 0x90a8a9838073984187a084a0a940983084a784939173a07380737031)) = box27686_15_gram695_run0 := by decide +kernel

private theorem box27686_15_gram695_run : box27686_15_gram693_right.bind (run row27686Orientation.signs 14 0x90a8a9838073984187a084a0a940983084a784939173a07380737031) = box27686_15_gram695_run0 :=
  box27686_15_gram695_run0_eq

def box27686_15_gram695 : Tree 12 := .close 14 0x90a8a9838073984187a084a0a940983084a784939173a07380737031
private theorem box27686_15_gram695_checked : box27686_15_gram695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram693_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram695_run (by decide +kernel)

def box27686_15_gram693 : Tree 12 := .split 9 0xa34140314351a051507375a154a1a471a941 3 7 (75275052380290) box27686_15_gram694 box27686_15_gram695
private theorem box27686_15_gram693_checked : box27686_15_gram693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram689_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram693_run box27686_15_gram693_left_eq box27686_15_gram693_right_eq box27686_15_gram694_checked box27686_15_gram695_checked

def box27686_15_gram689 : Tree 12 := .split 12 0x21303210a2732130321091732173a3714371327187317031 1 10 (91084123580941) box27686_15_gram690 box27686_15_gram693
private theorem box27686_15_gram689_checked : box27686_15_gram689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram688_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram689_run box27686_15_gram689_left_eq box27686_15_gram689_right_eq box27686_15_gram690_checked box27686_15_gram693_checked

private def box27686_15_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram688_right.bind (run row27686Orientation.signs 2 0xa4717031))).map Grid.toRows)
private def box27686_15_gram696_run0 : Option (Grid 12) := box27686_15_gram696_run0Rows.map Grid.ofRows
private theorem box27686_15_gram696_run0_eq : (box27686_15_gram688_right.bind (run row27686Orientation.signs 2 0xa4717031)) = box27686_15_gram696_run0 := by decide +kernel

private theorem box27686_15_gram696_run : box27686_15_gram688_right.bind (run row27686Orientation.signs 2 0xa4717031) = box27686_15_gram696_run0 :=
  box27686_15_gram696_run0_eq

private def box27686_15_gram696_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram696_run0 0 0 1 10 (91084123580941) false).map Grid.toRows)
private def box27686_15_gram696_left : Option (Grid 12) := box27686_15_gram696_leftRows.map Grid.ofRows
private theorem box27686_15_gram696_left_eq : splitChild? row27686Orientation.signs box27686_15_gram696_run0 0 0 1 10 (91084123580941) false = box27686_15_gram696_left := by decide +kernel

private def box27686_15_gram696_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram696_run0 0 0 1 10 (91084123580941) true).map Grid.toRows)
private def box27686_15_gram696_right : Option (Grid 12) := box27686_15_gram696_rightRows.map Grid.ofRows
private theorem box27686_15_gram696_right_eq : splitChild? row27686Orientation.signs box27686_15_gram696_run0 0 0 1 10 (91084123580941) true = box27686_15_gram696_right := by decide +kernel

private def box27686_15_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram696_left.bind (run row27686Orientation.signs 2 0x75a1a471))).map Grid.toRows)
private def box27686_15_gram697_run0 : Option (Grid 12) := box27686_15_gram697_run0Rows.map Grid.ofRows
private theorem box27686_15_gram697_run0_eq : (box27686_15_gram696_left.bind (run row27686Orientation.signs 2 0x75a1a471)) = box27686_15_gram697_run0 := by decide +kernel

private theorem box27686_15_gram697_run : box27686_15_gram696_left.bind (run row27686Orientation.signs 2 0x75a1a471) = box27686_15_gram697_run0 :=
  box27686_15_gram697_run0_eq

private def box27686_15_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram697_run0 0 0 3 7 (75275052380290) false).map Grid.toRows)
private def box27686_15_gram697_left : Option (Grid 12) := box27686_15_gram697_leftRows.map Grid.ofRows
private theorem box27686_15_gram697_left_eq : splitChild? row27686Orientation.signs box27686_15_gram697_run0 0 0 3 7 (75275052380290) false = box27686_15_gram697_left := by decide +kernel

private def box27686_15_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram697_run0 0 0 3 7 (75275052380290) true).map Grid.toRows)
private def box27686_15_gram697_right : Option (Grid 12) := box27686_15_gram697_rightRows.map Grid.ofRows
private theorem box27686_15_gram697_right_eq : splitChild? row27686Orientation.signs box27686_15_gram697_run0 0 0 3 7 (75275052380290) true = box27686_15_gram697_right := by decide +kernel

private def box27686_15_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram697_left.bind (run row27686Orientation.signs 10 0x81748490983084a7807387a187a38493a3714371))).map Grid.toRows)
private def box27686_15_gram698_run0 : Option (Grid 12) := box27686_15_gram698_run0Rows.map Grid.ofRows
private theorem box27686_15_gram698_run0_eq : (box27686_15_gram697_left.bind (run row27686Orientation.signs 10 0x81748490983084a7807387a187a38493a3714371)) = box27686_15_gram698_run0 := by decide +kernel

private theorem box27686_15_gram698_run : box27686_15_gram697_left.bind (run row27686Orientation.signs 10 0x81748490983084a7807387a187a38493a3714371) = box27686_15_gram698_run0 :=
  box27686_15_gram698_run0_eq

def box27686_15_gram698 : Tree 12 := .close 10 0x81748490983084a7807387a187a38493a3714371
private theorem box27686_15_gram698_checked : box27686_15_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram697_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram698_run (by decide +kernel)

private def box27686_15_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram697_right.bind (run row27686Orientation.signs 15 0x874184a0849098308173807387a1a05187a38493a0735073a37143717031))).map Grid.toRows)
private def box27686_15_gram699_run0 : Option (Grid 12) := box27686_15_gram699_run0Rows.map Grid.ofRows
private theorem box27686_15_gram699_run0_eq : (box27686_15_gram697_right.bind (run row27686Orientation.signs 15 0x874184a0849098308173807387a1a05187a38493a0735073a37143717031)) = box27686_15_gram699_run0 := by decide +kernel

private theorem box27686_15_gram699_run : box27686_15_gram697_right.bind (run row27686Orientation.signs 15 0x874184a0849098308173807387a1a05187a38493a0735073a37143717031) = box27686_15_gram699_run0 :=
  box27686_15_gram699_run0_eq

def box27686_15_gram699 : Tree 12 := .close 15 0x874184a0849098308173807387a1a05187a38493a0735073a37143717031
private theorem box27686_15_gram699_checked : box27686_15_gram699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram697_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram699_run (by decide +kernel)

def box27686_15_gram697 : Tree 12 := .split 2 0x75a1a471 3 7 (75275052380290) box27686_15_gram698 box27686_15_gram699
private theorem box27686_15_gram697_checked : box27686_15_gram697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram696_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram697_run box27686_15_gram697_left_eq box27686_15_gram697_right_eq box27686_15_gram698_checked box27686_15_gram699_checked

private def box27686_15_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram696_right.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a471a941))).map Grid.toRows)
private def box27686_15_gram700_run0 : Option (Grid 12) := box27686_15_gram700_run0Rows.map Grid.ofRows
private theorem box27686_15_gram700_run0_eq : (box27686_15_gram696_right.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a471a941)) = box27686_15_gram700_run0 := by decide +kernel

private theorem box27686_15_gram700_run : box27686_15_gram696_right.bind (run row27686Orientation.signs 7 0x4351a051507375a154a1a471a941) = box27686_15_gram700_run0 :=
  box27686_15_gram700_run0_eq

private def box27686_15_gram700_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram700_run0 0 0 3 7 (75275052380290) false).map Grid.toRows)
private def box27686_15_gram700_left : Option (Grid 12) := box27686_15_gram700_leftRows.map Grid.ofRows
private theorem box27686_15_gram700_left_eq : splitChild? row27686Orientation.signs box27686_15_gram700_run0 0 0 3 7 (75275052380290) false = box27686_15_gram700_left := by decide +kernel

private def box27686_15_gram700_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram700_run0 0 0 3 7 (75275052380290) true).map Grid.toRows)
private def box27686_15_gram700_right : Option (Grid 12) := box27686_15_gram700_rightRows.map Grid.ofRows
private theorem box27686_15_gram700_right_eq : splitChild? row27686Orientation.signs box27686_15_gram700_run0 0 0 3 7 (75275052380290) true = box27686_15_gram700_right := by decide +kernel

private def box27686_15_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram700_left.bind (run row27686Orientation.signs 5 0x87a3a3414031a3714371))).map Grid.toRows)
private def box27686_15_gram701_run0 : Option (Grid 12) := box27686_15_gram701_run0Rows.map Grid.ofRows
private theorem box27686_15_gram701_run0_eq : (box27686_15_gram700_left.bind (run row27686Orientation.signs 5 0x87a3a3414031a3714371)) = box27686_15_gram701_run0 := by decide +kernel

private theorem box27686_15_gram701_run : box27686_15_gram700_left.bind (run row27686Orientation.signs 5 0x87a3a3414031a3714371) = box27686_15_gram701_run0 :=
  box27686_15_gram701_run0_eq

private def box27686_15_gram701_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram701_run0 0 0 1 7 (-79518198899638) false).map Grid.toRows)
private def box27686_15_gram701_left : Option (Grid 12) := box27686_15_gram701_leftRows.map Grid.ofRows
private theorem box27686_15_gram701_left_eq : splitChild? row27686Orientation.signs box27686_15_gram701_run0 0 0 1 7 (-79518198899638) false = box27686_15_gram701_left := by decide +kernel

private def box27686_15_gram701_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram701_run0 0 0 1 7 (-79518198899638) true).map Grid.toRows)
private def box27686_15_gram701_right : Option (Grid 12) := box27686_15_gram701_rightRows.map Grid.ofRows
private theorem box27686_15_gram701_right_eq : splitChild? row27686Orientation.signs box27686_15_gram701_run0 0 0 1 7 (-79518198899638) true = box27686_15_gram701_right := by decide +kernel

private def box27686_15_gram702_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram701_left.bind (run row27686Orientation.signs 17 0xa08484939873807387a198a09870a940974087a3a0738073a471a371437197317031))).map Grid.toRows)
private def box27686_15_gram702_run0 : Option (Grid 12) := box27686_15_gram702_run0Rows.map Grid.ofRows
private theorem box27686_15_gram702_run0_eq : (box27686_15_gram701_left.bind (run row27686Orientation.signs 17 0xa08484939873807387a198a09870a940974087a3a0738073a471a371437197317031)) = box27686_15_gram702_run0 := by decide +kernel

private theorem box27686_15_gram702_run : box27686_15_gram701_left.bind (run row27686Orientation.signs 17 0xa08484939873807387a198a09870a940974087a3a0738073a471a371437197317031) = box27686_15_gram702_run0 :=
  box27686_15_gram702_run0_eq

def box27686_15_gram702 : Tree 12 := .close 17 0xa08484939873807387a198a09870a940974087a3a0738073a471a371437197317031
private theorem box27686_15_gram702_checked : box27686_15_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram701_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram702_run (by decide +kernel)

private def box27686_15_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram701_right.bind (run row27686Orientation.signs 24 0xa81081a780a4a084849381938741403198a084a08490a9809180a94098108493a0738073914387a1a471a37143717031))).map Grid.toRows)
private def box27686_15_gram703_run0 : Option (Grid 12) := box27686_15_gram703_run0Rows.map Grid.ofRows
private theorem box27686_15_gram703_run0_eq : (box27686_15_gram701_right.bind (run row27686Orientation.signs 24 0xa81081a780a4a084849381938741403198a084a08490a9809180a94098108493a0738073914387a1a471a37143717031)) = box27686_15_gram703_run0 := by decide +kernel

private theorem box27686_15_gram703_run : box27686_15_gram701_right.bind (run row27686Orientation.signs 24 0xa81081a780a4a084849381938741403198a084a08490a9809180a94098108493a0738073914387a1a471a37143717031) = box27686_15_gram703_run0 :=
  box27686_15_gram703_run0_eq

def box27686_15_gram703 : Tree 12 := .close 24 0xa81081a780a4a084849381938741403198a084a08490a9809180a94098108493a0738073914387a1a471a37143717031
private theorem box27686_15_gram703_checked : box27686_15_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram701_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram703_run (by decide +kernel)

def box27686_15_gram701 : Tree 12 := .split 5 0x87a3a3414031a3714371 1 7 (-79518198899638) box27686_15_gram702 box27686_15_gram703
private theorem box27686_15_gram701_checked : box27686_15_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram700_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram701_run box27686_15_gram701_left_eq box27686_15_gram701_right_eq box27686_15_gram702_checked box27686_15_gram703_checked

private def box27686_15_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram700_right.bind (run row27686Orientation.signs 3 0x403143719731))).map Grid.toRows)
private def box27686_15_gram704_run0 : Option (Grid 12) := box27686_15_gram704_run0Rows.map Grid.ofRows
private theorem box27686_15_gram704_run0_eq : (box27686_15_gram700_right.bind (run row27686Orientation.signs 3 0x403143719731)) = box27686_15_gram704_run0 := by decide +kernel

private theorem box27686_15_gram704_run : box27686_15_gram700_right.bind (run row27686Orientation.signs 3 0x403143719731) = box27686_15_gram704_run0 :=
  box27686_15_gram704_run0_eq

private def box27686_15_gram704_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram704_run0 0 0 1 7 (-79518198899638) false).map Grid.toRows)
private def box27686_15_gram704_left : Option (Grid 12) := box27686_15_gram704_leftRows.map Grid.ofRows
private theorem box27686_15_gram704_left_eq : splitChild? row27686Orientation.signs box27686_15_gram704_run0 0 0 1 7 (-79518198899638) false = box27686_15_gram704_left := by decide +kernel

private def box27686_15_gram704_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram704_run0 0 0 1 7 (-79518198899638) true).map Grid.toRows)
private def box27686_15_gram704_right : Option (Grid 12) := box27686_15_gram704_rightRows.map Grid.ofRows
private theorem box27686_15_gram704_right_eq : splitChild? row27686Orientation.signs box27686_15_gram704_run0 0 0 1 7 (-79518198899638) true = box27686_15_gram704_right := by decide +kernel

private def box27686_15_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram704_left.bind (run row27686Orientation.signs 15 0xa0848493807387a1984084a787a38493a0738073a471a371437187317031))).map Grid.toRows)
private def box27686_15_gram705_run0 : Option (Grid 12) := box27686_15_gram705_run0Rows.map Grid.ofRows
private theorem box27686_15_gram705_run0_eq : (box27686_15_gram704_left.bind (run row27686Orientation.signs 15 0xa0848493807387a1984084a787a38493a0738073a471a371437187317031)) = box27686_15_gram705_run0 := by decide +kernel

private theorem box27686_15_gram705_run : box27686_15_gram704_left.bind (run row27686Orientation.signs 15 0xa0848493807387a1984084a787a38493a0738073a471a371437187317031) = box27686_15_gram705_run0 :=
  box27686_15_gram705_run0_eq

def box27686_15_gram705 : Tree 12 := .close 15 0xa0848493807387a1984084a787a38493a0738073a471a371437187317031
private theorem box27686_15_gram705_checked : box27686_15_gram705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram704_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram705_run (by decide +kernel)

private def box27686_15_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram704_right.bind (run row27686Orientation.signs 20 0xa910a08491748493a9839783807387a1987184a0974084a787a380a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_15_gram706_run0 : Option (Grid 12) := box27686_15_gram706_run0Rows.map Grid.ofRows
private theorem box27686_15_gram706_run0_eq : (box27686_15_gram704_right.bind (run row27686Orientation.signs 20 0xa910a08491748493a9839783807387a1987184a0974084a787a380a3a0739143a471a37143717031)) = box27686_15_gram706_run0 := by decide +kernel

private theorem box27686_15_gram706_run : box27686_15_gram704_right.bind (run row27686Orientation.signs 20 0xa910a08491748493a9839783807387a1987184a0974084a787a380a3a0739143a471a37143717031) = box27686_15_gram706_run0 :=
  box27686_15_gram706_run0_eq

def box27686_15_gram706 : Tree 12 := .close 20 0xa910a08491748493a9839783807387a1987184a0974084a787a380a3a0739143a471a37143717031
private theorem box27686_15_gram706_checked : box27686_15_gram706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram704_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram706_run (by decide +kernel)

def box27686_15_gram704 : Tree 12 := .split 3 0x403143719731 1 7 (-79518198899638) box27686_15_gram705 box27686_15_gram706
private theorem box27686_15_gram704_checked : box27686_15_gram704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram700_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram704_run box27686_15_gram704_left_eq box27686_15_gram704_right_eq box27686_15_gram705_checked box27686_15_gram706_checked

def box27686_15_gram700 : Tree 12 := .split 7 0x4351a051507375a154a1a471a941 3 7 (75275052380290) box27686_15_gram701 box27686_15_gram704
private theorem box27686_15_gram700_checked : box27686_15_gram700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram696_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram700_run box27686_15_gram700_left_eq box27686_15_gram700_right_eq box27686_15_gram701_checked box27686_15_gram704_checked

def box27686_15_gram696 : Tree 12 := .split 2 0xa4717031 1 10 (91084123580941) box27686_15_gram697 box27686_15_gram700
private theorem box27686_15_gram696_checked : box27686_15_gram696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram688_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram696_run box27686_15_gram696_left_eq box27686_15_gram696_right_eq box27686_15_gram697_checked box27686_15_gram700_checked

def box27686_15_gram688 : Tree 12 := .split 0 0x0 1 7 (-91084123580941) box27686_15_gram689 box27686_15_gram696
private theorem box27686_15_gram688_checked : box27686_15_gram688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram687_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram688_run box27686_15_gram688_left_eq box27686_15_gram688_right_eq box27686_15_gram689_checked box27686_15_gram696_checked

private def box27686_15_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram687_right.bind (run row27686Orientation.signs 8 0x21303210a27321303210823021303271))).map Grid.toRows)
private def box27686_15_gram707_run0 : Option (Grid 12) := box27686_15_gram707_run0Rows.map Grid.ofRows
private theorem box27686_15_gram707_run0_eq : (box27686_15_gram687_right.bind (run row27686Orientation.signs 8 0x21303210a27321303210823021303271)) = box27686_15_gram707_run0 := by decide +kernel

private theorem box27686_15_gram707_run : box27686_15_gram687_right.bind (run row27686Orientation.signs 8 0x21303210a27321303210823021303271) = box27686_15_gram707_run0 :=
  box27686_15_gram707_run0_eq

private def box27686_15_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram707_run0 0 0 1 7 (-91084123580941) false).map Grid.toRows)
private def box27686_15_gram707_left : Option (Grid 12) := box27686_15_gram707_leftRows.map Grid.ofRows
private theorem box27686_15_gram707_left_eq : splitChild? row27686Orientation.signs box27686_15_gram707_run0 0 0 1 7 (-91084123580941) false = box27686_15_gram707_left := by decide +kernel

private def box27686_15_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram707_run0 0 0 1 7 (-91084123580941) true).map Grid.toRows)
private def box27686_15_gram707_right : Option (Grid 12) := box27686_15_gram707_rightRows.map Grid.ofRows
private theorem box27686_15_gram707_right_eq : splitChild? row27686Orientation.signs box27686_15_gram707_run0 0 0 1 7 (-91084123580941) true = box27686_15_gram707_right := by decide +kernel

private def box27686_15_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram707_left.bind (run row27686Orientation.signs 32 0x91749783918387a281a282a1a281a271984187318231732184a02130321084a7807381a27132a0327032a27187a0213032108273a05182302130321091732173a0738073507375a1a4718471a371327187317031))).map Grid.toRows)
private def box27686_15_gram708_run0 : Option (Grid 12) := box27686_15_gram708_run0Rows.map Grid.ofRows
private theorem box27686_15_gram708_run0_eq : (box27686_15_gram707_left.bind (run row27686Orientation.signs 32 0x91749783918387a281a282a1a281a271984187318231732184a02130321084a7807381a27132a0327032a27187a0213032108273a05182302130321091732173a0738073507375a1a4718471a371327187317031)) = box27686_15_gram708_run0 := by decide +kernel

private def box27686_15_gram708_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram708_run0.bind (run row27686Orientation.signs 10 0x91749783918387a281a282a1a281a27198418731))).map Grid.toRows)
private def box27686_15_gram708_run32 : Option (Grid 12) := box27686_15_gram708_run32Rows.map Grid.ofRows
private theorem box27686_15_gram708_run32_eq : (box27686_15_gram708_run0.bind (run row27686Orientation.signs 10 0x91749783918387a281a282a1a281a27198418731)) = box27686_15_gram708_run32 := by decide +kernel

private theorem box27686_15_gram708_run : box27686_15_gram707_left.bind (run row27686Orientation.signs 42 0x91749783918387a281a282a1a281a271984187318231732184a02130321084a7807381a27132a0327032a27187a0213032108273a05182302130321091732173a0738073507375a1a4718471a371327187317031) = box27686_15_gram708_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x91749783918387a281a282a1a281a271984187318231732184a02130321084a7807381a27132a0327032a27187a0213032108273a05182302130321091732173a0738073507375a1a4718471a371327187317031 box27686_15_gram708_run0_eq (box27686_15_gram708_run32_eq)

def box27686_15_gram708 : Tree 12 := .close 42 0x91749783918387a281a282a1a281a271984187318231732184a02130321084a7807381a27132a0327032a27187a0213032108273a05182302130321091732173a0738073507375a1a4718471a371327187317031
private theorem box27686_15_gram708_checked : box27686_15_gram708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram707_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram708_run (by decide +kernel)

private def box27686_15_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram707_right.bind (run row27686Orientation.signs 4 0x8073437187317031))).map Grid.toRows)
private def box27686_15_gram709_run0 : Option (Grid 12) := box27686_15_gram709_run0Rows.map Grid.ofRows
private theorem box27686_15_gram709_run0_eq : (box27686_15_gram707_right.bind (run row27686Orientation.signs 4 0x8073437187317031)) = box27686_15_gram709_run0 := by decide +kernel

private theorem box27686_15_gram709_run : box27686_15_gram707_right.bind (run row27686Orientation.signs 4 0x8073437187317031) = box27686_15_gram709_run0 :=
  box27686_15_gram709_run0_eq

private def box27686_15_gram709_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram709_run0 0 0 1 10 (91084123580941) false).map Grid.toRows)
private def box27686_15_gram709_left : Option (Grid 12) := box27686_15_gram709_leftRows.map Grid.ofRows
private theorem box27686_15_gram709_left_eq : splitChild? row27686Orientation.signs box27686_15_gram709_run0 0 0 1 10 (91084123580941) false = box27686_15_gram709_left := by decide +kernel

private def box27686_15_gram709_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram709_run0 0 0 1 10 (91084123580941) true).map Grid.toRows)
private def box27686_15_gram709_right : Option (Grid 12) := box27686_15_gram709_rightRows.map Grid.ofRows
private theorem box27686_15_gram709_right_eq : splitChild? row27686Orientation.signs box27686_15_gram709_run0 0 0 1 10 (91084123580941) true = box27686_15_gram709_right := by decide +kernel

private def box27686_15_gram710_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram709_left.bind (run row27686Orientation.signs 10 0x9840849340314351a05184a7504354a1a471a271))).map Grid.toRows)
private def box27686_15_gram710_run0 : Option (Grid 12) := box27686_15_gram710_run0Rows.map Grid.ofRows
private theorem box27686_15_gram710_run0_eq : (box27686_15_gram709_left.bind (run row27686Orientation.signs 10 0x9840849340314351a05184a7504354a1a471a271)) = box27686_15_gram710_run0 := by decide +kernel

private theorem box27686_15_gram710_run : box27686_15_gram709_left.bind (run row27686Orientation.signs 10 0x9840849340314351a05184a7504354a1a471a271) = box27686_15_gram710_run0 :=
  box27686_15_gram710_run0_eq

private def box27686_15_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram710_run0 0 0 3 7 (99178382928233) false).map Grid.toRows)
private def box27686_15_gram710_left : Option (Grid 12) := box27686_15_gram710_leftRows.map Grid.ofRows
private theorem box27686_15_gram710_left_eq : splitChild? row27686Orientation.signs box27686_15_gram710_run0 0 0 3 7 (99178382928233) false = box27686_15_gram710_left := by decide +kernel

private def box27686_15_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram710_run0 0 0 3 7 (99178382928233) true).map Grid.toRows)
private def box27686_15_gram710_right : Option (Grid 12) := box27686_15_gram710_rightRows.map Grid.ofRows
private theorem box27686_15_gram710_right_eq : splitChild? row27686Orientation.signs box27686_15_gram710_run0 0 0 3 7 (99178382928233) true = box27686_15_gram710_right := by decide +kernel

private def box27686_15_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram710_left.bind (run row27686Orientation.signs 17 0x8174817387a184a08490984084a7807387a282a1403184938273a073a37143717031))).map Grid.toRows)
private def box27686_15_gram711_run0 : Option (Grid 12) := box27686_15_gram711_run0Rows.map Grid.ofRows
private theorem box27686_15_gram711_run0_eq : (box27686_15_gram710_left.bind (run row27686Orientation.signs 17 0x8174817387a184a08490984084a7807387a282a1403184938273a073a37143717031)) = box27686_15_gram711_run0 := by decide +kernel

private theorem box27686_15_gram711_run : box27686_15_gram710_left.bind (run row27686Orientation.signs 17 0x8174817387a184a08490984084a7807387a282a1403184938273a073a37143717031) = box27686_15_gram711_run0 :=
  box27686_15_gram711_run0_eq

def box27686_15_gram711 : Tree 12 := .close 17 0x8174817387a184a08490984084a7807387a282a1403184938273a073a37143717031
private theorem box27686_15_gram711_checked : box27686_15_gram711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram710_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram711_run (by decide +kernel)

private def box27686_15_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram710_right.bind (run row27686Orientation.signs 12 0x8174817387a187a084a0849098408493a0738073a3717031))).map Grid.toRows)
private def box27686_15_gram712_run0 : Option (Grid 12) := box27686_15_gram712_run0Rows.map Grid.ofRows
private theorem box27686_15_gram712_run0_eq : (box27686_15_gram710_right.bind (run row27686Orientation.signs 12 0x8174817387a187a084a0849098408493a0738073a3717031)) = box27686_15_gram712_run0 := by decide +kernel

private theorem box27686_15_gram712_run : box27686_15_gram710_right.bind (run row27686Orientation.signs 12 0x8174817387a187a084a0849098408493a0738073a3717031) = box27686_15_gram712_run0 :=
  box27686_15_gram712_run0_eq

def box27686_15_gram712 : Tree 12 := .close 12 0x8174817387a187a084a0849098408493a0738073a3717031
private theorem box27686_15_gram712_checked : box27686_15_gram712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram710_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram712_run (by decide +kernel)

def box27686_15_gram710 : Tree 12 := .split 10 0x9840849340314351a05184a7504354a1a471a271 3 7 (99178382928233) box27686_15_gram711 box27686_15_gram712
private theorem box27686_15_gram710_checked : box27686_15_gram710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram709_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram710_run box27686_15_gram710_left_eq box27686_15_gram710_right_eq box27686_15_gram711_checked box27686_15_gram712_checked

private def box27686_15_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram709_right.bind (run row27686Orientation.signs 7 0x4351a051a94184a7504354a1a471))).map Grid.toRows)
private def box27686_15_gram713_run0 : Option (Grid 12) := box27686_15_gram713_run0Rows.map Grid.ofRows
private theorem box27686_15_gram713_run0_eq : (box27686_15_gram709_right.bind (run row27686Orientation.signs 7 0x4351a051a94184a7504354a1a471)) = box27686_15_gram713_run0 := by decide +kernel

private theorem box27686_15_gram713_run : box27686_15_gram709_right.bind (run row27686Orientation.signs 7 0x4351a051a94184a7504354a1a471) = box27686_15_gram713_run0 :=
  box27686_15_gram713_run0_eq

private def box27686_15_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram713_run0 0 0 3 7 (99178382928233) false).map Grid.toRows)
private def box27686_15_gram713_left : Option (Grid 12) := box27686_15_gram713_leftRows.map Grid.ofRows
private theorem box27686_15_gram713_left_eq : splitChild? row27686Orientation.signs box27686_15_gram713_run0 0 0 3 7 (99178382928233) false = box27686_15_gram713_left := by decide +kernel

private def box27686_15_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram713_run0 0 0 3 7 (99178382928233) true).map Grid.toRows)
private def box27686_15_gram713_right : Option (Grid 12) := box27686_15_gram713_rightRows.map Grid.ofRows
private theorem box27686_15_gram713_right_eq : splitChild? row27686Orientation.signs box27686_15_gram713_run0 0 0 3 7 (99178382928233) true = box27686_15_gram713_right := by decide +kernel

private def box27686_15_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram713_left.bind (run row27686Orientation.signs 8 0x984084a084934031a0738073a3717031))).map Grid.toRows)
private def box27686_15_gram714_run0 : Option (Grid 12) := box27686_15_gram714_run0Rows.map Grid.ofRows
private theorem box27686_15_gram714_run0_eq : (box27686_15_gram713_left.bind (run row27686Orientation.signs 8 0x984084a084934031a0738073a3717031)) = box27686_15_gram714_run0 := by decide +kernel

private theorem box27686_15_gram714_run : box27686_15_gram713_left.bind (run row27686Orientation.signs 8 0x984084a084934031a0738073a3717031) = box27686_15_gram714_run0 :=
  box27686_15_gram714_run0_eq

private def box27686_15_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram714_run0 0 0 1 7 (-79518198899638) false).map Grid.toRows)
private def box27686_15_gram714_left : Option (Grid 12) := box27686_15_gram714_leftRows.map Grid.ofRows
private theorem box27686_15_gram714_left_eq : splitChild? row27686Orientation.signs box27686_15_gram714_run0 0 0 1 7 (-79518198899638) false = box27686_15_gram714_left := by decide +kernel

private def box27686_15_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_15_gram714_run0 0 0 1 7 (-79518198899638) true).map Grid.toRows)
private def box27686_15_gram714_right : Option (Grid 12) := box27686_15_gram714_rightRows.map Grid.ofRows
private theorem box27686_15_gram714_right_eq : splitChild? row27686Orientation.signs box27686_15_gram714_run0 0 0 1 7 (-79518198899638) true = box27686_15_gram714_right := by decide +kernel

private def box27686_15_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram714_left.bind (run row27686Orientation.signs 9 0x87a187a0873080a484938043a47143717031))).map Grid.toRows)
private def box27686_15_gram715_run0 : Option (Grid 12) := box27686_15_gram715_run0Rows.map Grid.ofRows
private theorem box27686_15_gram715_run0_eq : (box27686_15_gram714_left.bind (run row27686Orientation.signs 9 0x87a187a0873080a484938043a47143717031)) = box27686_15_gram715_run0 := by decide +kernel

private theorem box27686_15_gram715_run : box27686_15_gram714_left.bind (run row27686Orientation.signs 9 0x87a187a0873080a484938043a47143717031) = box27686_15_gram715_run0 :=
  box27686_15_gram715_run0_eq

def box27686_15_gram715 : Tree 12 := .close 9 0x87a187a0873080a484938043a47143717031
private theorem box27686_15_gram715_checked : box27686_15_gram715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram714_left = true :=
  Tree.checkToFrom_close_eq box27686_15_gram715_run (by decide +kernel)

private def box27686_15_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram714_right.bind (run row27686Orientation.signs 19 0x9174978391838173984387a184a184a0a490a08487a384938193a983a0739143a471a3714371))).map Grid.toRows)
private def box27686_15_gram716_run0 : Option (Grid 12) := box27686_15_gram716_run0Rows.map Grid.ofRows
private theorem box27686_15_gram716_run0_eq : (box27686_15_gram714_right.bind (run row27686Orientation.signs 19 0x9174978391838173984387a184a184a0a490a08487a384938193a983a0739143a471a3714371)) = box27686_15_gram716_run0 := by decide +kernel

private theorem box27686_15_gram716_run : box27686_15_gram714_right.bind (run row27686Orientation.signs 19 0x9174978391838173984387a184a184a0a490a08487a384938193a983a0739143a471a3714371) = box27686_15_gram716_run0 :=
  box27686_15_gram716_run0_eq

def box27686_15_gram716 : Tree 12 := .close 19 0x9174978391838173984387a184a184a0a490a08487a384938193a983a0739143a471a3714371
private theorem box27686_15_gram716_checked : box27686_15_gram716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram714_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram716_run (by decide +kernel)

def box27686_15_gram714 : Tree 12 := .split 8 0x984084a084934031a0738073a3717031 1 7 (-79518198899638) box27686_15_gram715 box27686_15_gram716
private theorem box27686_15_gram714_checked : box27686_15_gram714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram713_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram714_run box27686_15_gram714_left_eq box27686_15_gram714_right_eq box27686_15_gram715_checked box27686_15_gram716_checked

private def box27686_15_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_15_gram713_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a94098309173a0738073a3717031))).map Grid.toRows)
private def box27686_15_gram717_run0 : Option (Grid 12) := box27686_15_gram717_run0Rows.map Grid.ofRows
private theorem box27686_15_gram717_run0_eq : (box27686_15_gram713_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a94098309173a0738073a3717031)) = box27686_15_gram717_run0 := by decide +kernel

private theorem box27686_15_gram717_run : box27686_15_gram713_right.bind (run row27686Orientation.signs 14 0x917497839183817387a198a087a0a94098309173a0738073a3717031) = box27686_15_gram717_run0 :=
  box27686_15_gram717_run0_eq

def box27686_15_gram717 : Tree 12 := .close 14 0x917497839183817387a198a087a0a94098309173a0738073a3717031
private theorem box27686_15_gram717_checked : box27686_15_gram717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram713_right = true :=
  Tree.checkToFrom_close_eq box27686_15_gram717_run (by decide +kernel)

def box27686_15_gram713 : Tree 12 := .split 7 0x4351a051a94184a7504354a1a471 3 7 (99178382928233) box27686_15_gram714 box27686_15_gram717
private theorem box27686_15_gram713_checked : box27686_15_gram713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram709_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram713_run box27686_15_gram713_left_eq box27686_15_gram713_right_eq box27686_15_gram714_checked box27686_15_gram717_checked

def box27686_15_gram709 : Tree 12 := .split 4 0x8073437187317031 1 10 (91084123580941) box27686_15_gram710 box27686_15_gram713
private theorem box27686_15_gram709_checked : box27686_15_gram709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram707_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram709_run box27686_15_gram709_left_eq box27686_15_gram709_right_eq box27686_15_gram710_checked box27686_15_gram713_checked

def box27686_15_gram707 : Tree 12 := .split 8 0x21303210a27321303210823021303271 1 7 (-91084123580941) box27686_15_gram708 box27686_15_gram709
private theorem box27686_15_gram707_checked : box27686_15_gram707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram687_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram707_run box27686_15_gram707_left_eq box27686_15_gram707_right_eq box27686_15_gram708_checked box27686_15_gram709_checked

def box27686_15_gram687 : Tree 12 := .split 0 0x0 3 7 (87226717654262) box27686_15_gram688 box27686_15_gram707
private theorem box27686_15_gram687_checked : box27686_15_gram687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram671_right = true :=
  Tree.checkToFrom_split_eq box27686_15_gram687_run box27686_15_gram687_left_eq box27686_15_gram687_right_eq box27686_15_gram688_checked box27686_15_gram707_checked

def box27686_15_gram671 : Tree 12 := .split 0 0x0 1 10 (67952274218334) box27686_15_gram672 box27686_15_gram687
theorem box27686_15_gram671_checked : box27686_15_gram671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_15_gram670_left = true :=
  Tree.checkToFrom_split_eq box27686_15_gram671_run box27686_15_gram671_left_eq box27686_15_gram671_right_eq box27686_15_gram672_checked box27686_15_gram687_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
