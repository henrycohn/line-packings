module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_19_gram658_run : box27686_19_gram657_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram657_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram657_left

private def box27686_19_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram657_left 0 0 1 10 (69766550867536) false).map Grid.toRows)
private def box27686_19_gram658_left : Option (Grid 12) := box27686_19_gram658_leftRows.map Grid.ofRows
private theorem box27686_19_gram658_left_eq : splitChild? row27686Orientation.signs box27686_19_gram657_left 0 0 1 10 (69766550867536) false = box27686_19_gram658_left := by decide +kernel

private def box27686_19_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram657_left 0 0 1 10 (69766550867536) true).map Grid.toRows)
private def box27686_19_gram658_right : Option (Grid 12) := box27686_19_gram658_rightRows.map Grid.ofRows
private theorem box27686_19_gram658_right_eq : splitChild? row27686Orientation.signs box27686_19_gram657_left 0 0 1 10 (69766550867536) true = box27686_19_gram658_right := by decide +kernel

private theorem box27686_19_gram659_run : box27686_19_gram658_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram658_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram658_left

private def box27686_19_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram658_left 0 0 3 7 (40959856402035) false).map Grid.toRows)
private def box27686_19_gram659_left : Option (Grid 12) := box27686_19_gram659_leftRows.map Grid.ofRows
private theorem box27686_19_gram659_left_eq : splitChild? row27686Orientation.signs box27686_19_gram658_left 0 0 3 7 (40959856402035) false = box27686_19_gram659_left := by decide +kernel

private def box27686_19_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram658_left 0 0 3 7 (40959856402035) true).map Grid.toRows)
private def box27686_19_gram659_right : Option (Grid 12) := box27686_19_gram659_rightRows.map Grid.ofRows
private theorem box27686_19_gram659_right_eq : splitChild? row27686Orientation.signs box27686_19_gram658_left 0 0 3 7 (40959856402035) true = box27686_19_gram659_right := by decide +kernel

private theorem box27686_19_gram660_run : box27686_19_gram659_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram659_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram659_left

private def box27686_19_gram660_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram659_left 0 0 1 7 (-92719166090921) false).map Grid.toRows)
private def box27686_19_gram660_left : Option (Grid 12) := box27686_19_gram660_leftRows.map Grid.ofRows
private theorem box27686_19_gram660_left_eq : splitChild? row27686Orientation.signs box27686_19_gram659_left 0 0 1 7 (-92719166090921) false = box27686_19_gram660_left := by decide +kernel

private def box27686_19_gram660_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram659_left 0 0 1 7 (-92719166090921) true).map Grid.toRows)
private def box27686_19_gram660_right : Option (Grid 12) := box27686_19_gram660_rightRows.map Grid.ofRows
private theorem box27686_19_gram660_right_eq : splitChild? row27686Orientation.signs box27686_19_gram659_left 0 0 1 7 (-92719166090921) true = box27686_19_gram660_right := by decide +kernel

private def box27686_19_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram660_left.bind (run row27686Orientation.signs 1 0x8471))).map Grid.toRows)
private def box27686_19_gram661_run0 : Option (Grid 12) := box27686_19_gram661_run0Rows.map Grid.ofRows
private theorem box27686_19_gram661_run0_eq : (box27686_19_gram660_left.bind (run row27686Orientation.signs 1 0x8471)) = box27686_19_gram661_run0 := by decide +kernel

private theorem box27686_19_gram661_run : box27686_19_gram660_left.bind (run row27686Orientation.signs 1 0x8471) = box27686_19_gram661_run0 :=
  box27686_19_gram661_run0_eq

private def box27686_19_gram661_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram661_run0 0 0 1 10 (46813935644152) false).map Grid.toRows)
private def box27686_19_gram661_left : Option (Grid 12) := box27686_19_gram661_leftRows.map Grid.ofRows
private theorem box27686_19_gram661_left_eq : splitChild? row27686Orientation.signs box27686_19_gram661_run0 0 0 1 10 (46813935644152) false = box27686_19_gram661_left := by decide +kernel

private def box27686_19_gram661_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram661_run0 0 0 1 10 (46813935644152) true).map Grid.toRows)
private def box27686_19_gram661_right : Option (Grid 12) := box27686_19_gram661_rightRows.map Grid.ofRows
private theorem box27686_19_gram661_right_eq : splitChild? row27686Orientation.signs box27686_19_gram661_run0 0 0 1 10 (46813935644152) true = box27686_19_gram661_right := by decide +kernel

private def box27686_19_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram661_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_19_gram662_run0 : Option (Grid 12) := box27686_19_gram662_run0Rows.map Grid.ofRows
private theorem box27686_19_gram662_run0_eq : (box27686_19_gram661_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_19_gram662_run0 := by decide +kernel

private theorem box27686_19_gram662_run : box27686_19_gram661_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_19_gram662_run0 :=
  box27686_19_gram662_run0_eq

private def box27686_19_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram662_run0 0 0 3 7 (29065400273049) false).map Grid.toRows)
private def box27686_19_gram662_left : Option (Grid 12) := box27686_19_gram662_leftRows.map Grid.ofRows
private theorem box27686_19_gram662_left_eq : splitChild? row27686Orientation.signs box27686_19_gram662_run0 0 0 3 7 (29065400273049) false = box27686_19_gram662_left := by decide +kernel

private def box27686_19_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram662_run0 0 0 3 7 (29065400273049) true).map Grid.toRows)
private def box27686_19_gram662_right : Option (Grid 12) := box27686_19_gram662_rightRows.map Grid.ofRows
private theorem box27686_19_gram662_right_eq : splitChild? row27686Orientation.signs box27686_19_gram662_run0 0 0 3 7 (29065400273049) true = box27686_19_gram662_right := by decide +kernel

private def box27686_19_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram662_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_19_gram663_run0 : Option (Grid 12) := box27686_19_gram663_run0Rows.map Grid.ofRows
private theorem box27686_19_gram663_run0_eq : (box27686_19_gram662_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031)) = box27686_19_gram663_run0 := by decide +kernel

private theorem box27686_19_gram663_run : box27686_19_gram662_left.bind (run row27686Orientation.signs 10 0x874184909840983084a7807387a187a3a3717031) = box27686_19_gram663_run0 :=
  box27686_19_gram663_run0_eq

def box27686_19_gram663 : Tree 12 := .close 10 0x874184909840983084a7807387a187a3a3717031
private theorem box27686_19_gram663_checked : box27686_19_gram663.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram662_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram663_run (by decide +kernel)

private def box27686_19_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram662_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_19_gram664_run0 : Option (Grid 12) := box27686_19_gram664_run0Rows.map Grid.ofRows
private theorem box27686_19_gram664_run0_eq : (box27686_19_gram662_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_19_gram664_run0 := by decide +kernel

private theorem box27686_19_gram664_run : box27686_19_gram662_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_19_gram664_run0 :=
  box27686_19_gram664_run0_eq

def box27686_19_gram664 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_19_gram664_checked : box27686_19_gram664.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram662_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram664_run (by decide +kernel)

def box27686_19_gram662 : Tree 12 := .split 1 0xa471 3 7 (29065400273049) box27686_19_gram663 box27686_19_gram664
private theorem box27686_19_gram662_checked : box27686_19_gram662.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram661_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram662_run box27686_19_gram662_left_eq box27686_19_gram662_right_eq box27686_19_gram663_checked box27686_19_gram664_checked

private def box27686_19_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram661_right.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_19_gram665_run0 : Option (Grid 12) := box27686_19_gram665_run0Rows.map Grid.ofRows
private theorem box27686_19_gram665_run0_eq : (box27686_19_gram661_right.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_19_gram665_run0 := by decide +kernel

private theorem box27686_19_gram665_run : box27686_19_gram661_right.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_19_gram665_run0 :=
  box27686_19_gram665_run0_eq

private def box27686_19_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram665_run0 0 0 3 7 (29065400273049) false).map Grid.toRows)
private def box27686_19_gram665_left : Option (Grid 12) := box27686_19_gram665_leftRows.map Grid.ofRows
private theorem box27686_19_gram665_left_eq : splitChild? row27686Orientation.signs box27686_19_gram665_run0 0 0 3 7 (29065400273049) false = box27686_19_gram665_left := by decide +kernel

private def box27686_19_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram665_run0 0 0 3 7 (29065400273049) true).map Grid.toRows)
private def box27686_19_gram665_right : Option (Grid 12) := box27686_19_gram665_rightRows.map Grid.ofRows
private theorem box27686_19_gram665_right_eq : splitChild? row27686Orientation.signs box27686_19_gram665_run0 0 0 3 7 (29065400273049) true = box27686_19_gram665_right := by decide +kernel

private def box27686_19_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram665_left.bind (run row27686Orientation.signs 12 0x87418490984084a78493807387a14371437587a3a3717031))).map Grid.toRows)
private def box27686_19_gram666_run0 : Option (Grid 12) := box27686_19_gram666_run0Rows.map Grid.ofRows
private theorem box27686_19_gram666_run0_eq : (box27686_19_gram665_left.bind (run row27686Orientation.signs 12 0x87418490984084a78493807387a14371437587a3a3717031)) = box27686_19_gram666_run0 := by decide +kernel

private theorem box27686_19_gram666_run : box27686_19_gram665_left.bind (run row27686Orientation.signs 12 0x87418490984084a78493807387a14371437587a3a3717031) = box27686_19_gram666_run0 :=
  box27686_19_gram666_run0_eq

def box27686_19_gram666 : Tree 12 := .close 12 0x87418490984084a78493807387a14371437587a3a3717031
private theorem box27686_19_gram666_checked : box27686_19_gram666.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram665_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram666_run (by decide +kernel)

private def box27686_19_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram665_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_19_gram667_run0 : Option (Grid 12) := box27686_19_gram667_run0Rows.map Grid.ofRows
private theorem box27686_19_gram667_run0_eq : (box27686_19_gram665_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_19_gram667_run0 := by decide +kernel

private theorem box27686_19_gram667_run : box27686_19_gram665_right.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_19_gram667_run0 :=
  box27686_19_gram667_run0_eq

def box27686_19_gram667 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_19_gram667_checked : box27686_19_gram667.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram665_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram667_run (by decide +kernel)

def box27686_19_gram665 : Tree 12 := .split 3 0x75a154a1a471 3 7 (29065400273049) box27686_19_gram666 box27686_19_gram667
private theorem box27686_19_gram665_checked : box27686_19_gram665.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram661_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram665_run box27686_19_gram665_left_eq box27686_19_gram665_right_eq box27686_19_gram666_checked box27686_19_gram667_checked

def box27686_19_gram661 : Tree 12 := .split 1 0x8471 1 10 (46813935644152) box27686_19_gram662 box27686_19_gram665
private theorem box27686_19_gram661_checked : box27686_19_gram661.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram660_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram661_run box27686_19_gram661_left_eq box27686_19_gram661_right_eq box27686_19_gram662_checked box27686_19_gram665_checked

private def box27686_19_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram660_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_19_gram668_run0 : Option (Grid 12) := box27686_19_gram668_run0Rows.map Grid.ofRows
private theorem box27686_19_gram668_run0_eq : (box27686_19_gram660_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_19_gram668_run0 := by decide +kernel

private theorem box27686_19_gram668_run : box27686_19_gram660_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_19_gram668_run0 :=
  box27686_19_gram668_run0_eq

private def box27686_19_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram668_run0 0 0 1 10 (46813935644152) false).map Grid.toRows)
private def box27686_19_gram668_left : Option (Grid 12) := box27686_19_gram668_leftRows.map Grid.ofRows
private theorem box27686_19_gram668_left_eq : splitChild? row27686Orientation.signs box27686_19_gram668_run0 0 0 1 10 (46813935644152) false = box27686_19_gram668_left := by decide +kernel

private def box27686_19_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram668_run0 0 0 1 10 (46813935644152) true).map Grid.toRows)
private def box27686_19_gram668_right : Option (Grid 12) := box27686_19_gram668_rightRows.map Grid.ofRows
private theorem box27686_19_gram668_right_eq : splitChild? row27686Orientation.signs box27686_19_gram668_run0 0 0 1 10 (46813935644152) true = box27686_19_gram668_right := by decide +kernel

private def box27686_19_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram668_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471))).map Grid.toRows)
private def box27686_19_gram669_run0 : Option (Grid 12) := box27686_19_gram669_run0Rows.map Grid.ofRows
private theorem box27686_19_gram669_run0_eq : (box27686_19_gram668_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471)) = box27686_19_gram669_run0 := by decide +kernel

private theorem box27686_19_gram669_run : box27686_19_gram668_left.bind (run row27686Orientation.signs 7 0x81748490984084a7807387a1a471) = box27686_19_gram669_run0 :=
  box27686_19_gram669_run0_eq

def box27686_19_gram669 : Tree 12 := .close 7 0x81748490984084a7807387a1a471
private theorem box27686_19_gram669_checked : box27686_19_gram669.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram668_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram669_run (by decide +kernel)

private def box27686_19_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram668_right.bind (run row27686Orientation.signs 11 0x9810917497838173984084a7807387a187a3a471a371))).map Grid.toRows)
private def box27686_19_gram670_run0 : Option (Grid 12) := box27686_19_gram670_run0Rows.map Grid.ofRows
private theorem box27686_19_gram670_run0_eq : (box27686_19_gram668_right.bind (run row27686Orientation.signs 11 0x9810917497838173984084a7807387a187a3a471a371)) = box27686_19_gram670_run0 := by decide +kernel

private theorem box27686_19_gram670_run : box27686_19_gram668_right.bind (run row27686Orientation.signs 11 0x9810917497838173984084a7807387a187a3a471a371) = box27686_19_gram670_run0 :=
  box27686_19_gram670_run0_eq

def box27686_19_gram670 : Tree 12 := .close 11 0x9810917497838173984084a7807387a187a3a471a371
private theorem box27686_19_gram670_checked : box27686_19_gram670.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram668_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram670_run (by decide +kernel)

def box27686_19_gram668 : Tree 12 := .split 2 0x84717031 1 10 (46813935644152) box27686_19_gram669 box27686_19_gram670
private theorem box27686_19_gram668_checked : box27686_19_gram668.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram660_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram668_run box27686_19_gram668_left_eq box27686_19_gram668_right_eq box27686_19_gram669_checked box27686_19_gram670_checked

def box27686_19_gram660 : Tree 12 := .split 0 0x0 1 7 (-92719166090921) box27686_19_gram661 box27686_19_gram668
private theorem box27686_19_gram660_checked : box27686_19_gram660.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram659_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram660_run box27686_19_gram660_left_eq box27686_19_gram660_right_eq box27686_19_gram661_checked box27686_19_gram668_checked

private theorem box27686_19_gram671_run : box27686_19_gram659_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram659_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram659_right

private def box27686_19_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram659_right 0 0 1 7 (-92719166090921) false).map Grid.toRows)
private def box27686_19_gram671_left : Option (Grid 12) := box27686_19_gram671_leftRows.map Grid.ofRows
private theorem box27686_19_gram671_left_eq : splitChild? row27686Orientation.signs box27686_19_gram659_right 0 0 1 7 (-92719166090921) false = box27686_19_gram671_left := by decide +kernel

private def box27686_19_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram659_right 0 0 1 7 (-92719166090921) true).map Grid.toRows)
private def box27686_19_gram671_right : Option (Grid 12) := box27686_19_gram671_rightRows.map Grid.ofRows
private theorem box27686_19_gram671_right_eq : splitChild? row27686Orientation.signs box27686_19_gram659_right 0 0 1 7 (-92719166090921) true = box27686_19_gram671_right := by decide +kernel

private def box27686_19_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram671_left.bind (run row27686Orientation.signs 2 0xa4714371))).map Grid.toRows)
private def box27686_19_gram672_run0 : Option (Grid 12) := box27686_19_gram672_run0Rows.map Grid.ofRows
private theorem box27686_19_gram672_run0_eq : (box27686_19_gram671_left.bind (run row27686Orientation.signs 2 0xa4714371)) = box27686_19_gram672_run0 := by decide +kernel

private theorem box27686_19_gram672_run : box27686_19_gram671_left.bind (run row27686Orientation.signs 2 0xa4714371) = box27686_19_gram672_run0 :=
  box27686_19_gram672_run0_eq

private def box27686_19_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram672_run0 0 0 1 10 (46813935644152) false).map Grid.toRows)
private def box27686_19_gram672_left : Option (Grid 12) := box27686_19_gram672_leftRows.map Grid.ofRows
private theorem box27686_19_gram672_left_eq : splitChild? row27686Orientation.signs box27686_19_gram672_run0 0 0 1 10 (46813935644152) false = box27686_19_gram672_left := by decide +kernel

private def box27686_19_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram672_run0 0 0 1 10 (46813935644152) true).map Grid.toRows)
private def box27686_19_gram672_right : Option (Grid 12) := box27686_19_gram672_rightRows.map Grid.ofRows
private theorem box27686_19_gram672_right_eq : splitChild? row27686Orientation.signs box27686_19_gram672_run0 0 0 1 10 (46813935644152) true = box27686_19_gram672_right := by decide +kernel

private def box27686_19_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram672_left.bind (run row27686Orientation.signs 1 0xa341))).map Grid.toRows)
private def box27686_19_gram673_run0 : Option (Grid 12) := box27686_19_gram673_run0Rows.map Grid.ofRows
private theorem box27686_19_gram673_run0_eq : (box27686_19_gram672_left.bind (run row27686Orientation.signs 1 0xa341)) = box27686_19_gram673_run0 := by decide +kernel

private theorem box27686_19_gram673_run : box27686_19_gram672_left.bind (run row27686Orientation.signs 1 0xa341) = box27686_19_gram673_run0 :=
  box27686_19_gram673_run0_eq

private def box27686_19_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram673_run0 0 0 3 7 (52854312531021) false).map Grid.toRows)
private def box27686_19_gram673_left : Option (Grid 12) := box27686_19_gram673_leftRows.map Grid.ofRows
private theorem box27686_19_gram673_left_eq : splitChild? row27686Orientation.signs box27686_19_gram673_run0 0 0 3 7 (52854312531021) false = box27686_19_gram673_left := by decide +kernel

private def box27686_19_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram673_run0 0 0 3 7 (52854312531021) true).map Grid.toRows)
private def box27686_19_gram673_right : Option (Grid 12) := box27686_19_gram673_rightRows.map Grid.ofRows
private theorem box27686_19_gram673_right_eq : splitChild? row27686Orientation.signs box27686_19_gram673_run0 0 0 3 7 (52854312531021) true = box27686_19_gram673_right := by decide +kernel

private theorem box27686_19_gram674_run : box27686_19_gram673_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram673_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram673_left

private def box27686_19_gram674_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram673_left 0 0 1 7 (-104195473702613) false).map Grid.toRows)
private def box27686_19_gram674_left : Option (Grid 12) := box27686_19_gram674_leftRows.map Grid.ofRows
private theorem box27686_19_gram674_left_eq : splitChild? row27686Orientation.signs box27686_19_gram673_left 0 0 1 7 (-104195473702613) false = box27686_19_gram674_left := by decide +kernel

private def box27686_19_gram674_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram673_left 0 0 1 7 (-104195473702613) true).map Grid.toRows)
private def box27686_19_gram674_right : Option (Grid 12) := box27686_19_gram674_rightRows.map Grid.ofRows
private theorem box27686_19_gram674_right_eq : splitChild? row27686Orientation.signs box27686_19_gram673_left 0 0 1 7 (-104195473702613) true = box27686_19_gram674_right := by decide +kernel

private def box27686_19_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram674_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371))).map Grid.toRows)
private def box27686_19_gram675_run0 : Option (Grid 12) := box27686_19_gram675_run0Rows.map Grid.ofRows
private theorem box27686_19_gram675_run0_eq : (box27686_19_gram674_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371)) = box27686_19_gram675_run0 := by decide +kernel

private theorem box27686_19_gram675_run : box27686_19_gram674_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371) = box27686_19_gram675_run0 :=
  box27686_19_gram675_run0_eq

def box27686_19_gram675 : Tree 12 := .close 9 0x987387a19871974187a391739143a3714371
private theorem box27686_19_gram675_checked : box27686_19_gram675.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram674_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram675_run (by decide +kernel)

private def box27686_19_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram674_right.bind (run row27686Orientation.signs 9 0x8490981084a78073914387a1a47143717031))).map Grid.toRows)
private def box27686_19_gram676_run0 : Option (Grid 12) := box27686_19_gram676_run0Rows.map Grid.ofRows
private theorem box27686_19_gram676_run0_eq : (box27686_19_gram674_right.bind (run row27686Orientation.signs 9 0x8490981084a78073914387a1a47143717031)) = box27686_19_gram676_run0 := by decide +kernel

private theorem box27686_19_gram676_run : box27686_19_gram674_right.bind (run row27686Orientation.signs 9 0x8490981084a78073914387a1a47143717031) = box27686_19_gram676_run0 :=
  box27686_19_gram676_run0_eq

def box27686_19_gram676 : Tree 12 := .close 9 0x8490981084a78073914387a1a47143717031
private theorem box27686_19_gram676_checked : box27686_19_gram676.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram674_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram676_run (by decide +kernel)

def box27686_19_gram674 : Tree 12 := .split 0 0x0 1 7 (-104195473702613) box27686_19_gram675 box27686_19_gram676
private theorem box27686_19_gram674_checked : box27686_19_gram674.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram673_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram674_run box27686_19_gram674_left_eq box27686_19_gram674_right_eq box27686_19_gram675_checked box27686_19_gram676_checked

private theorem box27686_19_gram677_run : box27686_19_gram673_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram673_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram673_right

private def box27686_19_gram677_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram673_right 0 0 1 7 (-104195473702613) false).map Grid.toRows)
private def box27686_19_gram677_left : Option (Grid 12) := box27686_19_gram677_leftRows.map Grid.ofRows
private theorem box27686_19_gram677_left_eq : splitChild? row27686Orientation.signs box27686_19_gram673_right 0 0 1 7 (-104195473702613) false = box27686_19_gram677_left := by decide +kernel

private def box27686_19_gram677_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram673_right 0 0 1 7 (-104195473702613) true).map Grid.toRows)
private def box27686_19_gram677_right : Option (Grid 12) := box27686_19_gram677_rightRows.map Grid.ofRows
private theorem box27686_19_gram677_right_eq : splitChild? row27686Orientation.signs box27686_19_gram673_right 0 0 1 7 (-104195473702613) true = box27686_19_gram677_right := by decide +kernel

private def box27686_19_gram678_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram677_left.bind (run row27686Orientation.signs 17 0x987387a19841974184a0984084a787a38493a0839173a0738073a471a37143717031))).map Grid.toRows)
private def box27686_19_gram678_run0 : Option (Grid 12) := box27686_19_gram678_run0Rows.map Grid.ofRows
private theorem box27686_19_gram678_run0_eq : (box27686_19_gram677_left.bind (run row27686Orientation.signs 17 0x987387a19841974184a0984084a787a38493a0839173a0738073a471a37143717031)) = box27686_19_gram678_run0 := by decide +kernel

private theorem box27686_19_gram678_run : box27686_19_gram677_left.bind (run row27686Orientation.signs 17 0x987387a19841974184a0984084a787a38493a0839173a0738073a471a37143717031) = box27686_19_gram678_run0 :=
  box27686_19_gram678_run0_eq

def box27686_19_gram678 : Tree 12 := .close 17 0x987387a19841974184a0984084a787a38493a0839173a0738073a471a37143717031
private theorem box27686_19_gram678_checked : box27686_19_gram678.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram677_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram678_run (by decide +kernel)

private def box27686_19_gram679_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram677_right.bind (run row27686Orientation.signs 8 0x8490984084a78493807387a1a4717031))).map Grid.toRows)
private def box27686_19_gram679_run0 : Option (Grid 12) := box27686_19_gram679_run0Rows.map Grid.ofRows
private theorem box27686_19_gram679_run0_eq : (box27686_19_gram677_right.bind (run row27686Orientation.signs 8 0x8490984084a78493807387a1a4717031)) = box27686_19_gram679_run0 := by decide +kernel

private theorem box27686_19_gram679_run : box27686_19_gram677_right.bind (run row27686Orientation.signs 8 0x8490984084a78493807387a1a4717031) = box27686_19_gram679_run0 :=
  box27686_19_gram679_run0_eq

def box27686_19_gram679 : Tree 12 := .close 8 0x8490984084a78493807387a1a4717031
private theorem box27686_19_gram679_checked : box27686_19_gram679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram677_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram679_run (by decide +kernel)

def box27686_19_gram677 : Tree 12 := .split 0 0x0 1 7 (-104195473702613) box27686_19_gram678 box27686_19_gram679
private theorem box27686_19_gram677_checked : box27686_19_gram677.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram673_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram677_run box27686_19_gram677_left_eq box27686_19_gram677_right_eq box27686_19_gram678_checked box27686_19_gram679_checked

def box27686_19_gram673 : Tree 12 := .split 1 0xa341 3 7 (52854312531021) box27686_19_gram674 box27686_19_gram677
private theorem box27686_19_gram673_checked : box27686_19_gram673.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram672_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram673_run box27686_19_gram673_left_eq box27686_19_gram673_right_eq box27686_19_gram674_checked box27686_19_gram677_checked

private def box27686_19_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram672_right.bind (run row27686Orientation.signs 2 0xa3418493))).map Grid.toRows)
private def box27686_19_gram680_run0 : Option (Grid 12) := box27686_19_gram680_run0Rows.map Grid.ofRows
private theorem box27686_19_gram680_run0_eq : (box27686_19_gram672_right.bind (run row27686Orientation.signs 2 0xa3418493)) = box27686_19_gram680_run0 := by decide +kernel

private theorem box27686_19_gram680_run : box27686_19_gram672_right.bind (run row27686Orientation.signs 2 0xa3418493) = box27686_19_gram680_run0 :=
  box27686_19_gram680_run0_eq

private def box27686_19_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram680_run0 0 0 3 7 (52854312531021) false).map Grid.toRows)
private def box27686_19_gram680_left : Option (Grid 12) := box27686_19_gram680_leftRows.map Grid.ofRows
private theorem box27686_19_gram680_left_eq : splitChild? row27686Orientation.signs box27686_19_gram680_run0 0 0 3 7 (52854312531021) false = box27686_19_gram680_left := by decide +kernel

private def box27686_19_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram680_run0 0 0 3 7 (52854312531021) true).map Grid.toRows)
private def box27686_19_gram680_right : Option (Grid 12) := box27686_19_gram680_rightRows.map Grid.ofRows
private theorem box27686_19_gram680_right_eq : splitChild? row27686Orientation.signs box27686_19_gram680_run0 0 0 3 7 (52854312531021) true = box27686_19_gram680_right := by decide +kernel

private def box27686_19_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram680_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_19_gram681_run0 : Option (Grid 12) := box27686_19_gram681_run0Rows.map Grid.ofRows
private theorem box27686_19_gram681_run0_eq : (box27686_19_gram680_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_19_gram681_run0 := by decide +kernel

private theorem box27686_19_gram681_run : box27686_19_gram680_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_19_gram681_run0 :=
  box27686_19_gram681_run0_eq

def box27686_19_gram681 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_19_gram681_checked : box27686_19_gram681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram680_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram681_run (by decide +kernel)

private def box27686_19_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram680_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_19_gram682_run0 : Option (Grid 12) := box27686_19_gram682_run0Rows.map Grid.ofRows
private theorem box27686_19_gram682_run0_eq : (box27686_19_gram680_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_19_gram682_run0 := by decide +kernel

private theorem box27686_19_gram682_run : box27686_19_gram680_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_19_gram682_run0 :=
  box27686_19_gram682_run0_eq

private def box27686_19_gram682_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram682_run0 0 0 1 7 (-104195473702613) false).map Grid.toRows)
private def box27686_19_gram682_left : Option (Grid 12) := box27686_19_gram682_leftRows.map Grid.ofRows
private theorem box27686_19_gram682_left_eq : splitChild? row27686Orientation.signs box27686_19_gram682_run0 0 0 1 7 (-104195473702613) false = box27686_19_gram682_left := by decide +kernel

private def box27686_19_gram682_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram682_run0 0 0 1 7 (-104195473702613) true).map Grid.toRows)
private def box27686_19_gram682_right : Option (Grid 12) := box27686_19_gram682_rightRows.map Grid.ofRows
private theorem box27686_19_gram682_right_eq : splitChild? row27686Orientation.signs box27686_19_gram682_run0 0 0 1 7 (-104195473702613) true = box27686_19_gram682_right := by decide +kernel

private def box27686_19_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram682_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371))).map Grid.toRows)
private def box27686_19_gram683_run0 : Option (Grid 12) := box27686_19_gram683_run0Rows.map Grid.ofRows
private theorem box27686_19_gram683_run0_eq : (box27686_19_gram682_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371)) = box27686_19_gram683_run0 := by decide +kernel

private theorem box27686_19_gram683_run : box27686_19_gram682_left.bind (run row27686Orientation.signs 9 0x987387a19871974187a391739143a3714371) = box27686_19_gram683_run0 :=
  box27686_19_gram683_run0_eq

def box27686_19_gram683 : Tree 12 := .close 9 0x987387a19871974187a391739143a3714371
private theorem box27686_19_gram683_checked : box27686_19_gram683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram682_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram683_run (by decide +kernel)

private def box27686_19_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram682_right.bind (run row27686Orientation.signs 10 0xa9839871a9419741a34187a39143a471a3714371))).map Grid.toRows)
private def box27686_19_gram684_run0 : Option (Grid 12) := box27686_19_gram684_run0Rows.map Grid.ofRows
private theorem box27686_19_gram684_run0_eq : (box27686_19_gram682_right.bind (run row27686Orientation.signs 10 0xa9839871a9419741a34187a39143a471a3714371)) = box27686_19_gram684_run0 := by decide +kernel

private theorem box27686_19_gram684_run : box27686_19_gram682_right.bind (run row27686Orientation.signs 10 0xa9839871a9419741a34187a39143a471a3714371) = box27686_19_gram684_run0 :=
  box27686_19_gram684_run0_eq

def box27686_19_gram684 : Tree 12 := .close 10 0xa9839871a9419741a34187a39143a471a3714371
private theorem box27686_19_gram684_checked : box27686_19_gram684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram682_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram684_run (by decide +kernel)

def box27686_19_gram682 : Tree 12 := .split 1 0x9173 1 7 (-104195473702613) box27686_19_gram683 box27686_19_gram684
private theorem box27686_19_gram682_checked : box27686_19_gram682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram680_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram682_run box27686_19_gram682_left_eq box27686_19_gram682_right_eq box27686_19_gram683_checked box27686_19_gram684_checked

def box27686_19_gram680 : Tree 12 := .split 2 0xa3418493 3 7 (52854312531021) box27686_19_gram681 box27686_19_gram682
private theorem box27686_19_gram680_checked : box27686_19_gram680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram672_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram680_run box27686_19_gram680_left_eq box27686_19_gram680_right_eq box27686_19_gram681_checked box27686_19_gram682_checked

def box27686_19_gram672 : Tree 12 := .split 2 0xa4714371 1 10 (46813935644152) box27686_19_gram673 box27686_19_gram680
private theorem box27686_19_gram672_checked : box27686_19_gram672.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram671_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram672_run box27686_19_gram672_left_eq box27686_19_gram672_right_eq box27686_19_gram673_checked box27686_19_gram680_checked

private def box27686_19_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram671_right.bind (run row27686Orientation.signs 2 0x84717031))).map Grid.toRows)
private def box27686_19_gram685_run0 : Option (Grid 12) := box27686_19_gram685_run0Rows.map Grid.ofRows
private theorem box27686_19_gram685_run0_eq : (box27686_19_gram671_right.bind (run row27686Orientation.signs 2 0x84717031)) = box27686_19_gram685_run0 := by decide +kernel

private theorem box27686_19_gram685_run : box27686_19_gram671_right.bind (run row27686Orientation.signs 2 0x84717031) = box27686_19_gram685_run0 :=
  box27686_19_gram685_run0_eq

private def box27686_19_gram685_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram685_run0 0 0 1 10 (46813935644152) false).map Grid.toRows)
private def box27686_19_gram685_left : Option (Grid 12) := box27686_19_gram685_leftRows.map Grid.ofRows
private theorem box27686_19_gram685_left_eq : splitChild? row27686Orientation.signs box27686_19_gram685_run0 0 0 1 10 (46813935644152) false = box27686_19_gram685_left := by decide +kernel

private def box27686_19_gram685_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram685_run0 0 0 1 10 (46813935644152) true).map Grid.toRows)
private def box27686_19_gram685_right : Option (Grid 12) := box27686_19_gram685_rightRows.map Grid.ofRows
private theorem box27686_19_gram685_right_eq : splitChild? row27686Orientation.signs box27686_19_gram685_run0 0 0 1 10 (46813935644152) true = box27686_19_gram685_right := by decide +kernel

private def box27686_19_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram685_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_19_gram686_run0 : Option (Grid 12) := box27686_19_gram686_run0Rows.map Grid.ofRows
private theorem box27686_19_gram686_run0_eq : (box27686_19_gram685_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_19_gram686_run0 := by decide +kernel

private theorem box27686_19_gram686_run : box27686_19_gram685_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_19_gram686_run0 :=
  box27686_19_gram686_run0_eq

def box27686_19_gram686 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_19_gram686_checked : box27686_19_gram686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram685_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram686_run (by decide +kernel)

private def box27686_19_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram685_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a187a3a471a371))).map Grid.toRows)
private def box27686_19_gram687_run0 : Option (Grid 12) := box27686_19_gram687_run0Rows.map Grid.ofRows
private theorem box27686_19_gram687_run0_eq : (box27686_19_gram685_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a187a3a471a371)) = box27686_19_gram687_run0 := by decide +kernel

private theorem box27686_19_gram687_run : box27686_19_gram685_right.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a187a3a471a371) = box27686_19_gram687_run0 :=
  box27686_19_gram687_run0_eq

def box27686_19_gram687 : Tree 12 := .close 9 0x81748490984084a7807387a187a3a471a371
private theorem box27686_19_gram687_checked : box27686_19_gram687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram685_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram687_run (by decide +kernel)

def box27686_19_gram685 : Tree 12 := .split 2 0x84717031 1 10 (46813935644152) box27686_19_gram686 box27686_19_gram687
private theorem box27686_19_gram685_checked : box27686_19_gram685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram671_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram685_run box27686_19_gram685_left_eq box27686_19_gram685_right_eq box27686_19_gram686_checked box27686_19_gram687_checked

def box27686_19_gram671 : Tree 12 := .split 0 0x0 1 7 (-92719166090921) box27686_19_gram672 box27686_19_gram685
private theorem box27686_19_gram671_checked : box27686_19_gram671.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram659_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram671_run box27686_19_gram671_left_eq box27686_19_gram671_right_eq box27686_19_gram672_checked box27686_19_gram685_checked

def box27686_19_gram659 : Tree 12 := .split 0 0x0 3 7 (40959856402035) box27686_19_gram660 box27686_19_gram671
private theorem box27686_19_gram659_checked : box27686_19_gram659.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram658_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram659_run box27686_19_gram659_left_eq box27686_19_gram659_right_eq box27686_19_gram660_checked box27686_19_gram671_checked

private theorem box27686_19_gram688_run : box27686_19_gram658_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram658_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram658_right

private def box27686_19_gram688_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram658_right 0 0 3 7 (40959856402035) false).map Grid.toRows)
private def box27686_19_gram688_left : Option (Grid 12) := box27686_19_gram688_leftRows.map Grid.ofRows
private theorem box27686_19_gram688_left_eq : splitChild? row27686Orientation.signs box27686_19_gram658_right 0 0 3 7 (40959856402035) false = box27686_19_gram688_left := by decide +kernel

private def box27686_19_gram688_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram658_right 0 0 3 7 (40959856402035) true).map Grid.toRows)
private def box27686_19_gram688_right : Option (Grid 12) := box27686_19_gram688_rightRows.map Grid.ofRows
private theorem box27686_19_gram688_right_eq : splitChild? row27686Orientation.signs box27686_19_gram658_right 0 0 3 7 (40959856402035) true = box27686_19_gram688_right := by decide +kernel

private theorem box27686_19_gram689_run : box27686_19_gram688_left.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram688_left :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram688_left

private def box27686_19_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram688_left 0 0 1 7 (-92719166090921) false).map Grid.toRows)
private def box27686_19_gram689_left : Option (Grid 12) := box27686_19_gram689_leftRows.map Grid.ofRows
private theorem box27686_19_gram689_left_eq : splitChild? row27686Orientation.signs box27686_19_gram688_left 0 0 1 7 (-92719166090921) false = box27686_19_gram689_left := by decide +kernel

private def box27686_19_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram688_left 0 0 1 7 (-92719166090921) true).map Grid.toRows)
private def box27686_19_gram689_right : Option (Grid 12) := box27686_19_gram689_rightRows.map Grid.ofRows
private theorem box27686_19_gram689_right_eq : splitChild? row27686Orientation.signs box27686_19_gram688_left 0 0 1 7 (-92719166090921) true = box27686_19_gram689_right := by decide +kernel

private def box27686_19_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram689_left.bind (run row27686Orientation.signs 3 0xa941a4717031))).map Grid.toRows)
private def box27686_19_gram690_run0 : Option (Grid 12) := box27686_19_gram690_run0Rows.map Grid.ofRows
private theorem box27686_19_gram690_run0_eq : (box27686_19_gram689_left.bind (run row27686Orientation.signs 3 0xa941a4717031)) = box27686_19_gram690_run0 := by decide +kernel

private theorem box27686_19_gram690_run : box27686_19_gram689_left.bind (run row27686Orientation.signs 3 0xa941a4717031) = box27686_19_gram690_run0 :=
  box27686_19_gram690_run0_eq

private def box27686_19_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram690_run0 0 0 1 10 (92719166090920) false).map Grid.toRows)
private def box27686_19_gram690_left : Option (Grid 12) := box27686_19_gram690_leftRows.map Grid.ofRows
private theorem box27686_19_gram690_left_eq : splitChild? row27686Orientation.signs box27686_19_gram690_run0 0 0 1 10 (92719166090920) false = box27686_19_gram690_left := by decide +kernel

private def box27686_19_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram690_run0 0 0 1 10 (92719166090920) true).map Grid.toRows)
private def box27686_19_gram690_right : Option (Grid 12) := box27686_19_gram690_rightRows.map Grid.ofRows
private theorem box27686_19_gram690_right_eq : splitChild? row27686Orientation.signs box27686_19_gram690_run0 0 0 1 10 (92719166090920) true = box27686_19_gram690_right := by decide +kernel

private def box27686_19_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram690_left.bind (run row27686Orientation.signs 15 0x81748490984084a7807387a187a3a341403184934371437575a154a1a471))).map Grid.toRows)
private def box27686_19_gram691_run0 : Option (Grid 12) := box27686_19_gram691_run0Rows.map Grid.ofRows
private theorem box27686_19_gram691_run0_eq : (box27686_19_gram690_left.bind (run row27686Orientation.signs 15 0x81748490984084a7807387a187a3a341403184934371437575a154a1a471)) = box27686_19_gram691_run0 := by decide +kernel

private theorem box27686_19_gram691_run : box27686_19_gram690_left.bind (run row27686Orientation.signs 15 0x81748490984084a7807387a187a3a341403184934371437575a154a1a471) = box27686_19_gram691_run0 :=
  box27686_19_gram691_run0_eq

def box27686_19_gram691 : Tree 12 := .close 15 0x81748490984084a7807387a187a3a341403184934371437575a154a1a471
private theorem box27686_19_gram691_checked : box27686_19_gram691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram690_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram691_run (by decide +kernel)

private def box27686_19_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram690_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471))).map Grid.toRows)
private def box27686_19_gram692_run0 : Option (Grid 12) := box27686_19_gram692_run0Rows.map Grid.ofRows
private theorem box27686_19_gram692_run0_eq : (box27686_19_gram690_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471)) = box27686_19_gram692_run0 := by decide +kernel

private theorem box27686_19_gram692_run : box27686_19_gram690_right.bind (run row27686Orientation.signs 6 0xa3414371437575a154a1a471) = box27686_19_gram692_run0 :=
  box27686_19_gram692_run0_eq

private def box27686_19_gram692_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram692_run0 0 0 3 7 (29065400273049) false).map Grid.toRows)
private def box27686_19_gram692_left : Option (Grid 12) := box27686_19_gram692_leftRows.map Grid.ofRows
private theorem box27686_19_gram692_left_eq : splitChild? row27686Orientation.signs box27686_19_gram692_run0 0 0 3 7 (29065400273049) false = box27686_19_gram692_left := by decide +kernel

private def box27686_19_gram692_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram692_run0 0 0 3 7 (29065400273049) true).map Grid.toRows)
private def box27686_19_gram692_right : Option (Grid 12) := box27686_19_gram692_rightRows.map Grid.ofRows
private theorem box27686_19_gram692_right_eq : splitChild? row27686Orientation.signs box27686_19_gram692_run0 0 0 3 7 (29065400273049) true = box27686_19_gram692_right := by decide +kernel

private def box27686_19_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram692_left.bind (run row27686Orientation.signs 21 0x807387a1809181909174978398a09180a9409810807387a1a051403187a3a983a0735073914343717031))).map Grid.toRows)
private def box27686_19_gram693_run0 : Option (Grid 12) := box27686_19_gram693_run0Rows.map Grid.ofRows
private theorem box27686_19_gram693_run0_eq : (box27686_19_gram692_left.bind (run row27686Orientation.signs 21 0x807387a1809181909174978398a09180a9409810807387a1a051403187a3a983a0735073914343717031)) = box27686_19_gram693_run0 := by decide +kernel

private theorem box27686_19_gram693_run : box27686_19_gram692_left.bind (run row27686Orientation.signs 21 0x807387a1809181909174978398a09180a9409810807387a1a051403187a3a983a0735073914343717031) = box27686_19_gram693_run0 :=
  box27686_19_gram693_run0_eq

def box27686_19_gram693 : Tree 12 := .close 21 0x807387a1809181909174978398a09180a9409810807387a1a051403187a3a983a0735073914343717031
private theorem box27686_19_gram693_checked : box27686_19_gram693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram692_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram693_run (by decide +kernel)

private def box27686_19_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram692_right.bind (run row27686Orientation.signs 24 0x981081a77194917481749783874184a084909180987097408430a073807387a19741403187a384939173a37143717031))).map Grid.toRows)
private def box27686_19_gram694_run0 : Option (Grid 12) := box27686_19_gram694_run0Rows.map Grid.ofRows
private theorem box27686_19_gram694_run0_eq : (box27686_19_gram692_right.bind (run row27686Orientation.signs 24 0x981081a77194917481749783874184a084909180987097408430a073807387a19741403187a384939173a37143717031)) = box27686_19_gram694_run0 := by decide +kernel

private theorem box27686_19_gram694_run : box27686_19_gram692_right.bind (run row27686Orientation.signs 24 0x981081a77194917481749783874184a084909180987097408430a073807387a19741403187a384939173a37143717031) = box27686_19_gram694_run0 :=
  box27686_19_gram694_run0_eq

def box27686_19_gram694 : Tree 12 := .close 24 0x981081a77194917481749783874184a084909180987097408430a073807387a19741403187a384939173a37143717031
private theorem box27686_19_gram694_checked : box27686_19_gram694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram692_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram694_run (by decide +kernel)

def box27686_19_gram692 : Tree 12 := .split 6 0xa3414371437575a154a1a471 3 7 (29065400273049) box27686_19_gram693 box27686_19_gram694
private theorem box27686_19_gram692_checked : box27686_19_gram692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram690_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram692_run box27686_19_gram692_left_eq box27686_19_gram692_right_eq box27686_19_gram693_checked box27686_19_gram694_checked

def box27686_19_gram690 : Tree 12 := .split 3 0xa941a4717031 1 10 (92719166090920) box27686_19_gram691 box27686_19_gram692
private theorem box27686_19_gram690_checked : box27686_19_gram690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram689_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram690_run box27686_19_gram690_left_eq box27686_19_gram690_right_eq box27686_19_gram691_checked box27686_19_gram692_checked

private def box27686_19_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram689_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_19_gram695_run0 : Option (Grid 12) := box27686_19_gram695_run0Rows.map Grid.ofRows
private theorem box27686_19_gram695_run0_eq : (box27686_19_gram689_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_19_gram695_run0 := by decide +kernel

private theorem box27686_19_gram695_run : box27686_19_gram689_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_19_gram695_run0 :=
  box27686_19_gram695_run0_eq

private def box27686_19_gram695_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram695_run0 0 0 1 10 (92719166090920) false).map Grid.toRows)
private def box27686_19_gram695_left : Option (Grid 12) := box27686_19_gram695_leftRows.map Grid.ofRows
private theorem box27686_19_gram695_left_eq : splitChild? row27686Orientation.signs box27686_19_gram695_run0 0 0 1 10 (92719166090920) false = box27686_19_gram695_left := by decide +kernel

private def box27686_19_gram695_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram695_run0 0 0 1 10 (92719166090920) true).map Grid.toRows)
private def box27686_19_gram695_right : Option (Grid 12) := box27686_19_gram695_rightRows.map Grid.ofRows
private theorem box27686_19_gram695_right_eq : splitChild? row27686Orientation.signs box27686_19_gram695_run0 0 0 1 10 (92719166090920) true = box27686_19_gram695_right := by decide +kernel

private def box27686_19_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram695_left.bind (run row27686Orientation.signs 32 0x91749783917397a187a1a98181909810a974917497839173807387a18091981091749783817387a1984084a784938173807387a14371437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_19_gram696_run0 : Option (Grid 12) := box27686_19_gram696_run0Rows.map Grid.ofRows
private theorem box27686_19_gram696_run0_eq : (box27686_19_gram695_left.bind (run row27686Orientation.signs 32 0x91749783917397a187a1a98181909810a974917497839173807387a18091981091749783817387a1984084a784938173807387a14371437587a375a154a1a471a371)) = box27686_19_gram696_run0 := by decide +kernel

private def box27686_19_gram696_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram696_run0.bind (run row27686Orientation.signs 1 0x9174))).map Grid.toRows)
private def box27686_19_gram696_run32 : Option (Grid 12) := box27686_19_gram696_run32Rows.map Grid.ofRows
private theorem box27686_19_gram696_run32_eq : (box27686_19_gram696_run0.bind (run row27686Orientation.signs 1 0x9174)) = box27686_19_gram696_run32 := by decide +kernel

private theorem box27686_19_gram696_run : box27686_19_gram695_left.bind (run row27686Orientation.signs 33 0x91749783917397a187a1a98181909810a974917497839173807387a18091981091749783817387a1984084a784938173807387a14371437587a375a154a1a471a371) = box27686_19_gram696_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x91749783917397a187a1a98181909810a974917497839173807387a18091981091749783817387a1984084a784938173807387a14371437587a375a154a1a471a371 box27686_19_gram696_run0_eq (box27686_19_gram696_run32_eq)

def box27686_19_gram696 : Tree 12 := .close 33 0x91749783917397a187a1a98181909810a974917497839173807387a18091981091749783817387a1984084a784938173807387a14371437587a375a154a1a471a371
private theorem box27686_19_gram696_checked : box27686_19_gram696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram695_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram696_run (by decide +kernel)

private def box27686_19_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram695_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_19_gram697_run0 : Option (Grid 12) := box27686_19_gram697_run0Rows.map Grid.ofRows
private theorem box27686_19_gram697_run0_eq : (box27686_19_gram695_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_19_gram697_run0 := by decide +kernel

private theorem box27686_19_gram697_run : box27686_19_gram695_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_19_gram697_run0 :=
  box27686_19_gram697_run0_eq

private def box27686_19_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram697_run0 0 0 3 7 (29065400273049) false).map Grid.toRows)
private def box27686_19_gram697_left : Option (Grid 12) := box27686_19_gram697_leftRows.map Grid.ofRows
private theorem box27686_19_gram697_left_eq : splitChild? row27686Orientation.signs box27686_19_gram697_run0 0 0 3 7 (29065400273049) false = box27686_19_gram697_left := by decide +kernel

private def box27686_19_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram697_run0 0 0 3 7 (29065400273049) true).map Grid.toRows)
private def box27686_19_gram697_right : Option (Grid 12) := box27686_19_gram697_rightRows.map Grid.ofRows
private theorem box27686_19_gram697_right_eq : splitChild? row27686Orientation.signs box27686_19_gram697_run0 0 0 3 7 (29065400273049) true = box27686_19_gram697_right := by decide +kernel

private def box27686_19_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram697_left.bind (run row27686Orientation.signs 30 0x9174978387a1981091749783817387a19810917497839810917497838173807387a198408493847381739810807387a1403187a39143a37143717031))).map Grid.toRows)
private def box27686_19_gram698_run0 : Option (Grid 12) := box27686_19_gram698_run0Rows.map Grid.ofRows
private theorem box27686_19_gram698_run0_eq : (box27686_19_gram697_left.bind (run row27686Orientation.signs 30 0x9174978387a1981091749783817387a19810917497839810917497838173807387a198408493847381739810807387a1403187a39143a37143717031)) = box27686_19_gram698_run0 := by decide +kernel

private theorem box27686_19_gram698_run : box27686_19_gram697_left.bind (run row27686Orientation.signs 30 0x9174978387a1981091749783817387a19810917497839810917497838173807387a198408493847381739810807387a1403187a39143a37143717031) = box27686_19_gram698_run0 :=
  box27686_19_gram698_run0_eq

private def box27686_19_gram698_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram698_run0 0 0 1 7 (-81242858479229) false).map Grid.toRows)
private def box27686_19_gram698_left : Option (Grid 12) := box27686_19_gram698_leftRows.map Grid.ofRows
private theorem box27686_19_gram698_left_eq : splitChild? row27686Orientation.signs box27686_19_gram698_run0 0 0 1 7 (-81242858479229) false = box27686_19_gram698_left := by decide +kernel

private def box27686_19_gram698_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram698_run0 0 0 1 7 (-81242858479229) true).map Grid.toRows)
private def box27686_19_gram698_right : Option (Grid 12) := box27686_19_gram698_rightRows.map Grid.ofRows
private theorem box27686_19_gram698_right_eq : splitChild? row27686Orientation.signs box27686_19_gram698_run0 0 0 1 7 (-81242858479229) true = box27686_19_gram698_right := by decide +kernel

private def box27686_19_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram698_left.bind (run row27686Orientation.signs 23 0xa084a073807387a180918471a3414031a094917484938193a983978398739173a07387a1a471a371437197317031))).map Grid.toRows)
private def box27686_19_gram699_run0 : Option (Grid 12) := box27686_19_gram699_run0Rows.map Grid.ofRows
private theorem box27686_19_gram699_run0_eq : (box27686_19_gram698_left.bind (run row27686Orientation.signs 23 0xa084a073807387a180918471a3414031a094917484938193a983978398739173a07387a1a471a371437197317031)) = box27686_19_gram699_run0 := by decide +kernel

private theorem box27686_19_gram699_run : box27686_19_gram698_left.bind (run row27686Orientation.signs 23 0xa084a073807387a180918471a3414031a094917484938193a983978398739173a07387a1a471a371437197317031) = box27686_19_gram699_run0 :=
  box27686_19_gram699_run0_eq

def box27686_19_gram699 : Tree 12 := .close 23 0xa084a073807387a180918471a3414031a094917484938193a983978398739173a07387a1a471a371437197317031
private theorem box27686_19_gram699_checked : box27686_19_gram699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram698_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram699_run (by decide +kernel)

private def box27686_19_gram700_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram698_right.bind (run row27686Orientation.signs 32 0x52b6b284b573b27382735273b781b48142818471874142313270b398b19884a7a487b7947094b1849174b193978398738273817387a184a1874197319031b398917498a3978391738173217387a184715371874140313270a9408493a98398738173a07387a175a1a471a371437197317031))).map Grid.toRows)
private def box27686_19_gram700_run0 : Option (Grid 12) := box27686_19_gram700_run0Rows.map Grid.ofRows
private theorem box27686_19_gram700_run0_eq : (box27686_19_gram698_right.bind (run row27686Orientation.signs 32 0x52b6b284b573b27382735273b781b48142818471874142313270b398b19884a7a487b7947094b1849174b193978398738273817387a184a1874197319031b398917498a3978391738173217387a184715371874140313270a9408493a98398738173a07387a175a1a471a371437197317031)) = box27686_19_gram700_run0 := by decide +kernel

private def box27686_19_gram700_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram700_run0.bind (run row27686Orientation.signs 25 0x52b6b284b573b27382735273b781b48142818471874142313270b398b19884a7a487b7947094b1849174b193978398738273))).map Grid.toRows)
private def box27686_19_gram700_run32 : Option (Grid 12) := box27686_19_gram700_run32Rows.map Grid.ofRows
private theorem box27686_19_gram700_run32_eq : (box27686_19_gram700_run0.bind (run row27686Orientation.signs 25 0x52b6b284b573b27382735273b781b48142818471874142313270b398b19884a7a487b7947094b1849174b193978398738273)) = box27686_19_gram700_run32 := by decide +kernel

private theorem box27686_19_gram700_run : box27686_19_gram698_right.bind (run row27686Orientation.signs 57 0x52b6b284b573b27382735273b781b48142818471874142313270b398b19884a7a487b7947094b1849174b193978398738273817387a184a1874197319031b398917498a3978391738173217387a184715371874140313270a9408493a98398738173a07387a175a1a471a371437197317031) = box27686_19_gram700_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x52b6b284b573b27382735273b781b48142818471874142313270b398b19884a7a487b7947094b1849174b193978398738273817387a184a1874197319031b398917498a3978391738173217387a184715371874140313270a9408493a98398738173a07387a175a1a471a371437197317031 box27686_19_gram700_run0_eq (box27686_19_gram700_run32_eq)

def box27686_19_gram700 : Tree 12 := .close 57 0x52b6b284b573b27382735273b781b48142818471874142313270b398b19884a7a487b7947094b1849174b193978398738273817387a184a1874197319031b398917498a3978391738173217387a184715371874140313270a9408493a98398738173a07387a175a1a471a371437197317031
private theorem box27686_19_gram700_checked : box27686_19_gram700.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram698_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram700_run (by decide +kernel)

def box27686_19_gram698 : Tree 12 := .split 30 0x9174978387a1981091749783817387a19810917497839810917497838173807387a198408493847381739810807387a1403187a39143a37143717031 1 7 (-81242858479229) box27686_19_gram699 box27686_19_gram700
private theorem box27686_19_gram698_checked : box27686_19_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram697_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram698_run box27686_19_gram698_left_eq box27686_19_gram698_right_eq box27686_19_gram699_checked box27686_19_gram700_checked

private def box27686_19_gram701_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram697_right.bind (run row27686Orientation.signs 32 0x87a187919731819098107194917497839173807387a1819397839873917387a197319031917481939783987387a181939873917397319810917497839810917497839840849398108473807387a1403187a39143a37143717031))).map Grid.toRows)
private def box27686_19_gram701_run0 : Option (Grid 12) := box27686_19_gram701_run0Rows.map Grid.ofRows
private theorem box27686_19_gram701_run0_eq : (box27686_19_gram697_right.bind (run row27686Orientation.signs 32 0x87a187919731819098107194917497839173807387a1819397839873917387a197319031917481939783987387a181939873917397319810917497839810917497839840849398108473807387a1403187a39143a37143717031)) = box27686_19_gram701_run0 := by decide +kernel

private def box27686_19_gram701_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram701_run0.bind (run row27686Orientation.signs 13 0x87a187919731819098107194917497839173807387a181939783))).map Grid.toRows)
private def box27686_19_gram701_run32 : Option (Grid 12) := box27686_19_gram701_run32Rows.map Grid.ofRows
private theorem box27686_19_gram701_run32_eq : (box27686_19_gram701_run0.bind (run row27686Orientation.signs 13 0x87a187919731819098107194917497839173807387a181939783)) = box27686_19_gram701_run32 := by decide +kernel

private theorem box27686_19_gram701_run : box27686_19_gram697_right.bind (run row27686Orientation.signs 45 0x87a187919731819098107194917497839173807387a1819397839873917387a197319031917481939783987387a181939873917397319810917497839810917497839840849398108473807387a1403187a39143a37143717031) = box27686_19_gram701_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x87a187919731819098107194917497839173807387a1819397839873917387a197319031917481939783987387a181939873917397319810917497839810917497839840849398108473807387a1403187a39143a37143717031 box27686_19_gram701_run0_eq (box27686_19_gram701_run32_eq)

def box27686_19_gram701 : Tree 12 := .close 45 0x87a187919731819098107194917497839173807387a1819397839873917387a197319031917481939783987387a181939873917397319810917497839810917497839840849398108473807387a1403187a39143a37143717031
private theorem box27686_19_gram701_checked : box27686_19_gram701.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram697_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram701_run (by decide +kernel)

def box27686_19_gram697 : Tree 12 := .split 4 0x437575a154a1a471 3 7 (29065400273049) box27686_19_gram698 box27686_19_gram701
private theorem box27686_19_gram697_checked : box27686_19_gram697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram695_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram697_run box27686_19_gram697_left_eq box27686_19_gram697_right_eq box27686_19_gram698_checked box27686_19_gram701_checked

def box27686_19_gram695 : Tree 12 := .split 1 0x7031 1 10 (92719166090920) box27686_19_gram696 box27686_19_gram697
private theorem box27686_19_gram695_checked : box27686_19_gram695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram689_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram695_run box27686_19_gram695_left_eq box27686_19_gram695_right_eq box27686_19_gram696_checked box27686_19_gram697_checked

def box27686_19_gram689 : Tree 12 := .split 0 0x0 1 7 (-92719166090921) box27686_19_gram690 box27686_19_gram695
private theorem box27686_19_gram689_checked : box27686_19_gram689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram688_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram689_run box27686_19_gram689_left_eq box27686_19_gram689_right_eq box27686_19_gram690_checked box27686_19_gram695_checked

private theorem box27686_19_gram702_run : box27686_19_gram688_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram688_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram688_right

private def box27686_19_gram702_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram688_right 0 0 1 7 (-92719166090921) false).map Grid.toRows)
private def box27686_19_gram702_left : Option (Grid 12) := box27686_19_gram702_leftRows.map Grid.ofRows
private theorem box27686_19_gram702_left_eq : splitChild? row27686Orientation.signs box27686_19_gram688_right 0 0 1 7 (-92719166090921) false = box27686_19_gram702_left := by decide +kernel

private def box27686_19_gram702_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram688_right 0 0 1 7 (-92719166090921) true).map Grid.toRows)
private def box27686_19_gram702_right : Option (Grid 12) := box27686_19_gram702_rightRows.map Grid.ofRows
private theorem box27686_19_gram702_right_eq : splitChild? row27686Orientation.signs box27686_19_gram688_right 0 0 1 7 (-92719166090921) true = box27686_19_gram702_right := by decide +kernel

private def box27686_19_gram703_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram702_left.bind (run row27686Orientation.signs 3 0x974191737031))).map Grid.toRows)
private def box27686_19_gram703_run0 : Option (Grid 12) := box27686_19_gram703_run0Rows.map Grid.ofRows
private theorem box27686_19_gram703_run0_eq : (box27686_19_gram702_left.bind (run row27686Orientation.signs 3 0x974191737031)) = box27686_19_gram703_run0 := by decide +kernel

private theorem box27686_19_gram703_run : box27686_19_gram702_left.bind (run row27686Orientation.signs 3 0x974191737031) = box27686_19_gram703_run0 :=
  box27686_19_gram703_run0_eq

private def box27686_19_gram703_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram703_run0 0 0 1 10 (92719166090920) false).map Grid.toRows)
private def box27686_19_gram703_left : Option (Grid 12) := box27686_19_gram703_leftRows.map Grid.ofRows
private theorem box27686_19_gram703_left_eq : splitChild? row27686Orientation.signs box27686_19_gram703_run0 0 0 1 10 (92719166090920) false = box27686_19_gram703_left := by decide +kernel

private def box27686_19_gram703_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram703_run0 0 0 1 10 (92719166090920) true).map Grid.toRows)
private def box27686_19_gram703_right : Option (Grid 12) := box27686_19_gram703_rightRows.map Grid.ofRows
private theorem box27686_19_gram703_right_eq : splitChild? row27686Orientation.signs box27686_19_gram703_run0 0 0 1 10 (92719166090920) true = box27686_19_gram703_right := by decide +kernel

private def box27686_19_gram704_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram703_left.bind (run row27686Orientation.signs 17 0x874184a084909830807387a187a3a073a051a3415041403184934371435154a1a471))).map Grid.toRows)
private def box27686_19_gram704_run0 : Option (Grid 12) := box27686_19_gram704_run0Rows.map Grid.ofRows
private theorem box27686_19_gram704_run0_eq : (box27686_19_gram703_left.bind (run row27686Orientation.signs 17 0x874184a084909830807387a187a3a073a051a3415041403184934371435154a1a471)) = box27686_19_gram704_run0 := by decide +kernel

private theorem box27686_19_gram704_run : box27686_19_gram703_left.bind (run row27686Orientation.signs 17 0x874184a084909830807387a187a3a073a051a3415041403184934371435154a1a471) = box27686_19_gram704_run0 :=
  box27686_19_gram704_run0_eq

def box27686_19_gram704 : Tree 12 := .close 17 0x874184a084909830807387a187a3a073a051a3415041403184934371435154a1a471
private theorem box27686_19_gram704_checked : box27686_19_gram704.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram703_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram704_run (by decide +kernel)

private def box27686_19_gram705_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram703_right.bind (run row27686Orientation.signs 10 0xa341403143714351a051507375a154a1a471a941))).map Grid.toRows)
private def box27686_19_gram705_run0 : Option (Grid 12) := box27686_19_gram705_run0Rows.map Grid.ofRows
private theorem box27686_19_gram705_run0_eq : (box27686_19_gram703_right.bind (run row27686Orientation.signs 10 0xa341403143714351a051507375a154a1a471a941)) = box27686_19_gram705_run0 := by decide +kernel

private theorem box27686_19_gram705_run : box27686_19_gram703_right.bind (run row27686Orientation.signs 10 0xa341403143714351a051507375a154a1a471a941) = box27686_19_gram705_run0 :=
  box27686_19_gram705_run0_eq

private def box27686_19_gram705_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram705_run0 0 0 3 7 (52854312531021) false).map Grid.toRows)
private def box27686_19_gram705_left : Option (Grid 12) := box27686_19_gram705_leftRows.map Grid.ofRows
private theorem box27686_19_gram705_left_eq : splitChild? row27686Orientation.signs box27686_19_gram705_run0 0 0 3 7 (52854312531021) false = box27686_19_gram705_left := by decide +kernel

private def box27686_19_gram705_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram705_run0 0 0 3 7 (52854312531021) true).map Grid.toRows)
private def box27686_19_gram705_right : Option (Grid 12) := box27686_19_gram705_rightRows.map Grid.ofRows
private theorem box27686_19_gram705_right_eq : splitChild? row27686Orientation.signs box27686_19_gram705_run0 0 0 3 7 (52854312531021) true = box27686_19_gram705_right := by decide +kernel

private def box27686_19_gram706_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram705_left.bind (run row27686Orientation.signs 19 0xa84184a084908190981091749783807387a19871974087a39173a073a3414031974043717031))).map Grid.toRows)
private def box27686_19_gram706_run0 : Option (Grid 12) := box27686_19_gram706_run0Rows.map Grid.ofRows
private theorem box27686_19_gram706_run0_eq : (box27686_19_gram705_left.bind (run row27686Orientation.signs 19 0xa84184a084908190981091749783807387a19871974087a39173a073a3414031974043717031)) = box27686_19_gram706_run0 := by decide +kernel

private theorem box27686_19_gram706_run : box27686_19_gram705_left.bind (run row27686Orientation.signs 19 0xa84184a084908190981091749783807387a19871974087a39173a073a3414031974043717031) = box27686_19_gram706_run0 :=
  box27686_19_gram706_run0_eq

def box27686_19_gram706 : Tree 12 := .close 19 0xa84184a084908190981091749783807387a19871974087a39173a073a3414031974043717031
private theorem box27686_19_gram706_checked : box27686_19_gram706.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram705_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram706_run (by decide +kernel)

private def box27686_19_gram707_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram705_right.bind (run row27686Orientation.signs 3 0x403187a34371))).map Grid.toRows)
private def box27686_19_gram707_run0 : Option (Grid 12) := box27686_19_gram707_run0Rows.map Grid.ofRows
private theorem box27686_19_gram707_run0_eq : (box27686_19_gram705_right.bind (run row27686Orientation.signs 3 0x403187a34371)) = box27686_19_gram707_run0 := by decide +kernel

private theorem box27686_19_gram707_run : box27686_19_gram705_right.bind (run row27686Orientation.signs 3 0x403187a34371) = box27686_19_gram707_run0 :=
  box27686_19_gram707_run0_eq

private def box27686_19_gram707_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram707_run0 0 0 1 7 (-104195473702613) false).map Grid.toRows)
private def box27686_19_gram707_left : Option (Grid 12) := box27686_19_gram707_leftRows.map Grid.ofRows
private theorem box27686_19_gram707_left_eq : splitChild? row27686Orientation.signs box27686_19_gram707_run0 0 0 1 7 (-104195473702613) false = box27686_19_gram707_left := by decide +kernel

private def box27686_19_gram707_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram707_run0 0 0 1 7 (-104195473702613) true).map Grid.toRows)
private def box27686_19_gram707_right : Option (Grid 12) := box27686_19_gram707_rightRows.map Grid.ofRows
private theorem box27686_19_gram707_right_eq : splitChild? row27686Orientation.signs box27686_19_gram707_run0 0 0 1 7 (-104195473702613) true = box27686_19_gram707_right := by decide +kernel

private def box27686_19_gram708_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram707_left.bind (run row27686Orientation.signs 16 0xa983a34198a0a940984084a787a38493a983a0738073a471a371437187317031))).map Grid.toRows)
private def box27686_19_gram708_run0 : Option (Grid 12) := box27686_19_gram708_run0Rows.map Grid.ofRows
private theorem box27686_19_gram708_run0_eq : (box27686_19_gram707_left.bind (run row27686Orientation.signs 16 0xa983a34198a0a940984084a787a38493a983a0738073a471a371437187317031)) = box27686_19_gram708_run0 := by decide +kernel

private theorem box27686_19_gram708_run : box27686_19_gram707_left.bind (run row27686Orientation.signs 16 0xa983a34198a0a940984084a787a38493a983a0738073a471a371437187317031) = box27686_19_gram708_run0 :=
  box27686_19_gram708_run0_eq

def box27686_19_gram708 : Tree 12 := .close 16 0xa983a34198a0a940984084a787a38493a983a0738073a471a371437187317031
private theorem box27686_19_gram708_checked : box27686_19_gram708.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram707_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram708_run (by decide +kernel)

private def box27686_19_gram709_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram707_right.bind (run row27686Orientation.signs 11 0x81748493987387a19871974087a39143a37143717031))).map Grid.toRows)
private def box27686_19_gram709_run0 : Option (Grid 12) := box27686_19_gram709_run0Rows.map Grid.ofRows
private theorem box27686_19_gram709_run0_eq : (box27686_19_gram707_right.bind (run row27686Orientation.signs 11 0x81748493987387a19871974087a39143a37143717031)) = box27686_19_gram709_run0 := by decide +kernel

private theorem box27686_19_gram709_run : box27686_19_gram707_right.bind (run row27686Orientation.signs 11 0x81748493987387a19871974087a39143a37143717031) = box27686_19_gram709_run0 :=
  box27686_19_gram709_run0_eq

def box27686_19_gram709 : Tree 12 := .close 11 0x81748493987387a19871974087a39143a37143717031
private theorem box27686_19_gram709_checked : box27686_19_gram709.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram707_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram709_run (by decide +kernel)

def box27686_19_gram707 : Tree 12 := .split 3 0x403187a34371 1 7 (-104195473702613) box27686_19_gram708 box27686_19_gram709
private theorem box27686_19_gram707_checked : box27686_19_gram707.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram705_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram707_run box27686_19_gram707_left_eq box27686_19_gram707_right_eq box27686_19_gram708_checked box27686_19_gram709_checked

def box27686_19_gram705 : Tree 12 := .split 10 0xa341403143714351a051507375a154a1a471a941 3 7 (52854312531021) box27686_19_gram706 box27686_19_gram707
private theorem box27686_19_gram705_checked : box27686_19_gram705.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram703_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram705_run box27686_19_gram705_left_eq box27686_19_gram705_right_eq box27686_19_gram706_checked box27686_19_gram707_checked

def box27686_19_gram703 : Tree 12 := .split 3 0x974191737031 1 10 (92719166090920) box27686_19_gram704 box27686_19_gram705
private theorem box27686_19_gram703_checked : box27686_19_gram703.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram702_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram703_run box27686_19_gram703_left_eq box27686_19_gram703_right_eq box27686_19_gram704_checked box27686_19_gram705_checked

private theorem box27686_19_gram710_run : box27686_19_gram702_right.bind (run row27686Orientation.signs 0 0x0) = box27686_19_gram702_right :=
  run_from_zero row27686Orientation.signs 0 box27686_19_gram702_right

private def box27686_19_gram710_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram702_right 0 0 1 10 (92719166090920) false).map Grid.toRows)
private def box27686_19_gram710_left : Option (Grid 12) := box27686_19_gram710_leftRows.map Grid.ofRows
private theorem box27686_19_gram710_left_eq : splitChild? row27686Orientation.signs box27686_19_gram702_right 0 0 1 10 (92719166090920) false = box27686_19_gram710_left := by decide +kernel

private def box27686_19_gram710_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram702_right 0 0 1 10 (92719166090920) true).map Grid.toRows)
private def box27686_19_gram710_right : Option (Grid 12) := box27686_19_gram710_rightRows.map Grid.ofRows
private theorem box27686_19_gram710_right_eq : splitChild? row27686Orientation.signs box27686_19_gram702_right 0 0 1 10 (92719166090920) true = box27686_19_gram710_right := by decide +kernel

private def box27686_19_gram711_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram710_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_19_gram711_run0 : Option (Grid 12) := box27686_19_gram711_run0Rows.map Grid.ofRows
private theorem box27686_19_gram711_run0_eq : (box27686_19_gram710_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_19_gram711_run0 := by decide +kernel

private theorem box27686_19_gram711_run : box27686_19_gram710_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_19_gram711_run0 :=
  box27686_19_gram711_run0_eq

private def box27686_19_gram711_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram711_run0 0 0 3 7 (52854312531021) false).map Grid.toRows)
private def box27686_19_gram711_left : Option (Grid 12) := box27686_19_gram711_leftRows.map Grid.ofRows
private theorem box27686_19_gram711_left_eq : splitChild? row27686Orientation.signs box27686_19_gram711_run0 0 0 3 7 (52854312531021) false = box27686_19_gram711_left := by decide +kernel

private def box27686_19_gram711_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram711_run0 0 0 3 7 (52854312531021) true).map Grid.toRows)
private def box27686_19_gram711_right : Option (Grid 12) := box27686_19_gram711_rightRows.map Grid.ofRows
private theorem box27686_19_gram711_right_eq : splitChild? row27686Orientation.signs box27686_19_gram711_run0 0 0 3 7 (52854312531021) true = box27686_19_gram711_right := by decide +kernel

private def box27686_19_gram712_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram711_left.bind (run row27686Orientation.signs 15 0xa1848174a48184718490984084a7807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_19_gram712_run0 : Option (Grid 12) := box27686_19_gram712_run0Rows.map Grid.ofRows
private theorem box27686_19_gram712_run0_eq : (box27686_19_gram711_left.bind (run row27686Orientation.signs 15 0xa1848174a48184718490984084a7807387a1403187a38493a37143717031)) = box27686_19_gram712_run0 := by decide +kernel

private theorem box27686_19_gram712_run : box27686_19_gram711_left.bind (run row27686Orientation.signs 15 0xa1848174a48184718490984084a7807387a1403187a38493a37143717031) = box27686_19_gram712_run0 :=
  box27686_19_gram712_run0_eq

def box27686_19_gram712 : Tree 12 := .close 15 0xa1848174a48184718490984084a7807387a1403187a38493a37143717031
private theorem box27686_19_gram712_checked : box27686_19_gram712.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram711_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram712_run (by decide +kernel)

private def box27686_19_gram713_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram711_right.bind (run row27686Orientation.signs 13 0x81748471849098408473807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_19_gram713_run0 : Option (Grid 12) := box27686_19_gram713_run0Rows.map Grid.ofRows
private theorem box27686_19_gram713_run0_eq : (box27686_19_gram711_right.bind (run row27686Orientation.signs 13 0x81748471849098408473807387a1403187a38493a37143717031)) = box27686_19_gram713_run0 := by decide +kernel

private theorem box27686_19_gram713_run : box27686_19_gram711_right.bind (run row27686Orientation.signs 13 0x81748471849098408473807387a1403187a38493a37143717031) = box27686_19_gram713_run0 :=
  box27686_19_gram713_run0_eq

def box27686_19_gram713 : Tree 12 := .close 13 0x81748471849098408473807387a1403187a38493a37143717031
private theorem box27686_19_gram713_checked : box27686_19_gram713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram711_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram713_run (by decide +kernel)

def box27686_19_gram711 : Tree 12 := .split 3 0x435154a1a471 3 7 (52854312531021) box27686_19_gram712 box27686_19_gram713
private theorem box27686_19_gram711_checked : box27686_19_gram711.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram710_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram711_run box27686_19_gram711_left_eq box27686_19_gram711_right_eq box27686_19_gram712_checked box27686_19_gram713_checked

private def box27686_19_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram710_right.bind (run row27686Orientation.signs 5 0xa3414371435154a1a471))).map Grid.toRows)
private def box27686_19_gram714_run0 : Option (Grid 12) := box27686_19_gram714_run0Rows.map Grid.ofRows
private theorem box27686_19_gram714_run0_eq : (box27686_19_gram710_right.bind (run row27686Orientation.signs 5 0xa3414371435154a1a471)) = box27686_19_gram714_run0 := by decide +kernel

private theorem box27686_19_gram714_run : box27686_19_gram710_right.bind (run row27686Orientation.signs 5 0xa3414371435154a1a471) = box27686_19_gram714_run0 :=
  box27686_19_gram714_run0_eq

private def box27686_19_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram714_run0 0 0 3 7 (52854312531021) false).map Grid.toRows)
private def box27686_19_gram714_left : Option (Grid 12) := box27686_19_gram714_leftRows.map Grid.ofRows
private theorem box27686_19_gram714_left_eq : splitChild? row27686Orientation.signs box27686_19_gram714_run0 0 0 3 7 (52854312531021) false = box27686_19_gram714_left := by decide +kernel

private def box27686_19_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram714_run0 0 0 3 7 (52854312531021) true).map Grid.toRows)
private def box27686_19_gram714_right : Option (Grid 12) := box27686_19_gram714_rightRows.map Grid.ofRows
private theorem box27686_19_gram714_right_eq : splitChild? row27686Orientation.signs box27686_19_gram714_run0 0 0 3 7 (52854312531021) true = box27686_19_gram714_right := by decide +kernel

private def box27686_19_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram714_left.bind (run row27686Orientation.signs 24 0x973171949174978387a181939873917397319810917497839840849384a098308430a073807387a1403187a3a3717031))).map Grid.toRows)
private def box27686_19_gram715_run0 : Option (Grid 12) := box27686_19_gram715_run0Rows.map Grid.ofRows
private theorem box27686_19_gram715_run0_eq : (box27686_19_gram714_left.bind (run row27686Orientation.signs 24 0x973171949174978387a181939873917397319810917497839840849384a098308430a073807387a1403187a3a3717031)) = box27686_19_gram715_run0 := by decide +kernel

private theorem box27686_19_gram715_run : box27686_19_gram714_left.bind (run row27686Orientation.signs 24 0x973171949174978387a181939873917397319810917497839840849384a098308430a073807387a1403187a3a3717031) = box27686_19_gram715_run0 :=
  box27686_19_gram715_run0_eq

def box27686_19_gram715 : Tree 12 := .close 24 0x973171949174978387a181939873917397319810917497839840849384a098308430a073807387a1403187a3a3717031
private theorem box27686_19_gram715_checked : box27686_19_gram715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram714_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram715_run (by decide +kernel)

private def box27686_19_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram714_right.bind (run row27686Orientation.signs 3 0x403187a3a371))).map Grid.toRows)
private def box27686_19_gram716_run0 : Option (Grid 12) := box27686_19_gram716_run0Rows.map Grid.ofRows
private theorem box27686_19_gram716_run0_eq : (box27686_19_gram714_right.bind (run row27686Orientation.signs 3 0x403187a3a371)) = box27686_19_gram716_run0 := by decide +kernel

private theorem box27686_19_gram716_run : box27686_19_gram714_right.bind (run row27686Orientation.signs 3 0x403187a3a371) = box27686_19_gram716_run0 :=
  box27686_19_gram716_run0_eq

private def box27686_19_gram716_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram716_run0 0 0 1 7 (-81242858479229) false).map Grid.toRows)
private def box27686_19_gram716_left : Option (Grid 12) := box27686_19_gram716_leftRows.map Grid.ofRows
private theorem box27686_19_gram716_left_eq : splitChild? row27686Orientation.signs box27686_19_gram716_run0 0 0 1 7 (-81242858479229) false = box27686_19_gram716_left := by decide +kernel

private def box27686_19_gram716_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram716_run0 0 0 1 7 (-81242858479229) true).map Grid.toRows)
private def box27686_19_gram716_right : Option (Grid 12) := box27686_19_gram716_rightRows.map Grid.ofRows
private theorem box27686_19_gram716_right_eq : splitChild? row27686Orientation.signs box27686_19_gram716_run0 0 0 1 7 (-81242858479229) true = box27686_19_gram716_right := by decide +kernel

private def box27686_19_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram716_left.bind (run row27686Orientation.signs 17 0xa0949074a9839783a07387a19871a3414031974087a39143a471a371437197317031))).map Grid.toRows)
private def box27686_19_gram717_run0 : Option (Grid 12) := box27686_19_gram717_run0Rows.map Grid.ofRows
private theorem box27686_19_gram717_run0_eq : (box27686_19_gram716_left.bind (run row27686Orientation.signs 17 0xa0949074a9839783a07387a19871a3414031974087a39143a471a371437197317031)) = box27686_19_gram717_run0 := by decide +kernel

private theorem box27686_19_gram717_run : box27686_19_gram716_left.bind (run row27686Orientation.signs 17 0xa0949074a9839783a07387a19871a3414031974087a39143a471a371437197317031) = box27686_19_gram717_run0 :=
  box27686_19_gram717_run0_eq

def box27686_19_gram717 : Tree 12 := .close 17 0xa0949074a9839783a07387a19871a3414031974087a39143a471a371437197317031
private theorem box27686_19_gram717_checked : box27686_19_gram717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram716_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram717_run (by decide +kernel)

private def box27686_19_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram716_right.bind (run row27686Orientation.signs 19 0x81a7817487a1874184938193984384718741849091809810849384738073914387a143717031))).map Grid.toRows)
private def box27686_19_gram718_run0 : Option (Grid 12) := box27686_19_gram718_run0Rows.map Grid.ofRows
private theorem box27686_19_gram718_run0_eq : (box27686_19_gram716_right.bind (run row27686Orientation.signs 19 0x81a7817487a1874184938193984384718741849091809810849384738073914387a143717031)) = box27686_19_gram718_run0 := by decide +kernel

private theorem box27686_19_gram718_run : box27686_19_gram716_right.bind (run row27686Orientation.signs 19 0x81a7817487a1874184938193984384718741849091809810849384738073914387a143717031) = box27686_19_gram718_run0 :=
  box27686_19_gram718_run0_eq

def box27686_19_gram718 : Tree 12 := .close 19 0x81a7817487a1874184938193984384718741849091809810849384738073914387a143717031
private theorem box27686_19_gram718_checked : box27686_19_gram718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram716_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram718_run (by decide +kernel)

def box27686_19_gram716 : Tree 12 := .split 3 0x403187a3a371 1 7 (-81242858479229) box27686_19_gram717 box27686_19_gram718
private theorem box27686_19_gram716_checked : box27686_19_gram716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram714_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram716_run box27686_19_gram716_left_eq box27686_19_gram716_right_eq box27686_19_gram717_checked box27686_19_gram718_checked

def box27686_19_gram714 : Tree 12 := .split 5 0xa3414371435154a1a471 3 7 (52854312531021) box27686_19_gram715 box27686_19_gram716
private theorem box27686_19_gram714_checked : box27686_19_gram714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram710_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram714_run box27686_19_gram714_left_eq box27686_19_gram714_right_eq box27686_19_gram715_checked box27686_19_gram716_checked

def box27686_19_gram710 : Tree 12 := .split 0 0x0 1 10 (92719166090920) box27686_19_gram711 box27686_19_gram714
private theorem box27686_19_gram710_checked : box27686_19_gram710.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram702_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram710_run box27686_19_gram710_left_eq box27686_19_gram710_right_eq box27686_19_gram711_checked box27686_19_gram714_checked

def box27686_19_gram702 : Tree 12 := .split 0 0x0 1 7 (-92719166090921) box27686_19_gram703 box27686_19_gram710
private theorem box27686_19_gram702_checked : box27686_19_gram702.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram688_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram702_run box27686_19_gram702_left_eq box27686_19_gram702_right_eq box27686_19_gram703_checked box27686_19_gram710_checked

def box27686_19_gram688 : Tree 12 := .split 0 0x0 3 7 (40959856402035) box27686_19_gram689 box27686_19_gram702
private theorem box27686_19_gram688_checked : box27686_19_gram688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram658_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram688_run box27686_19_gram688_left_eq box27686_19_gram688_right_eq box27686_19_gram689_checked box27686_19_gram702_checked

def box27686_19_gram658 : Tree 12 := .split 0 0x0 1 10 (69766550867536) box27686_19_gram659 box27686_19_gram688
theorem box27686_19_gram658_checked : box27686_19_gram658.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram657_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram658_run box27686_19_gram658_left_eq box27686_19_gram658_right_eq box27686_19_gram659_checked box27686_19_gram688_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
