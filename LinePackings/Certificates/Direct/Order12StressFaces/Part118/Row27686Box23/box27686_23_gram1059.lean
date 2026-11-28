module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram1059_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1058_left.bind (run row27686Orientation.signs 2 0x32102130))).map Grid.toRows)
private def box27686_23_gram1059_run0 : Option (Grid 12) := box27686_23_gram1059_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1059_run0_eq : (box27686_23_gram1058_left.bind (run row27686Orientation.signs 2 0x32102130)) = box27686_23_gram1059_run0 := by decide +kernel

private theorem box27686_23_gram1059_run : box27686_23_gram1058_left.bind (run row27686Orientation.signs 2 0x32102130) = box27686_23_gram1059_run0 :=
  box27686_23_gram1059_run0_eq

private def box27686_23_gram1059_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1059_run0 0 0 1 10 (71586646132273) false).map Grid.toRows)
private def box27686_23_gram1059_left : Option (Grid 12) := box27686_23_gram1059_leftRows.map Grid.ofRows
private theorem box27686_23_gram1059_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1059_run0 0 0 1 10 (71586646132273) false = box27686_23_gram1059_left := by decide +kernel

private def box27686_23_gram1059_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1059_run0 0 0 1 10 (71586646132273) true).map Grid.toRows)
private def box27686_23_gram1059_right : Option (Grid 12) := box27686_23_gram1059_rightRows.map Grid.ofRows
private theorem box27686_23_gram1059_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1059_run0 0 0 1 10 (71586646132273) true = box27686_23_gram1059_right := by decide +kernel

private theorem box27686_23_gram1060_run : box27686_23_gram1059_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1059_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1059_left

private def box27686_23_gram1060_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1059_left 0 0 3 7 (89859350602758) false).map Grid.toRows)
private def box27686_23_gram1060_left : Option (Grid 12) := box27686_23_gram1060_leftRows.map Grid.ofRows
private theorem box27686_23_gram1060_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1059_left 0 0 3 7 (89859350602758) false = box27686_23_gram1060_left := by decide +kernel

private def box27686_23_gram1060_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1059_left 0 0 3 7 (89859350602758) true).map Grid.toRows)
private def box27686_23_gram1060_right : Option (Grid 12) := box27686_23_gram1060_rightRows.map Grid.ofRows
private theorem box27686_23_gram1060_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1059_left 0 0 3 7 (89859350602758) true = box27686_23_gram1060_right := by decide +kernel

private theorem box27686_23_gram1061_run : box27686_23_gram1060_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1060_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1060_left

private def box27686_23_gram1061_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1060_left 0 0 1 7 (-94359057447180) false).map Grid.toRows)
private def box27686_23_gram1061_left : Option (Grid 12) := box27686_23_gram1061_leftRows.map Grid.ofRows
private theorem box27686_23_gram1061_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1060_left 0 0 1 7 (-94359057447180) false = box27686_23_gram1061_left := by decide +kernel

private def box27686_23_gram1061_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1060_left 0 0 1 7 (-94359057447180) true).map Grid.toRows)
private def box27686_23_gram1061_right : Option (Grid 12) := box27686_23_gram1061_rightRows.map Grid.ofRows
private theorem box27686_23_gram1061_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1060_left 0 0 1 7 (-94359057447180) true = box27686_23_gram1061_right := by decide +kernel

private def box27686_23_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1061_left.bind (run row27686Orientation.signs 15 0x213032108273923121303210923021303210917321734371327187317031))).map Grid.toRows)
private def box27686_23_gram1062_run0 : Option (Grid 12) := box27686_23_gram1062_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1062_run0_eq : (box27686_23_gram1061_left.bind (run row27686Orientation.signs 15 0x213032108273923121303210923021303210917321734371327187317031)) = box27686_23_gram1062_run0 := by decide +kernel

private theorem box27686_23_gram1062_run : box27686_23_gram1061_left.bind (run row27686Orientation.signs 15 0x213032108273923121303210923021303210917321734371327187317031) = box27686_23_gram1062_run0 :=
  box27686_23_gram1062_run0_eq

private def box27686_23_gram1062_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1062_run0 0 0 1 10 (48814234817367) false).map Grid.toRows)
private def box27686_23_gram1062_left : Option (Grid 12) := box27686_23_gram1062_leftRows.map Grid.ofRows
private theorem box27686_23_gram1062_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1062_run0 0 0 1 10 (48814234817367) false = box27686_23_gram1062_left := by decide +kernel

private def box27686_23_gram1062_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1062_run0 0 0 1 10 (48814234817367) true).map Grid.toRows)
private def box27686_23_gram1062_right : Option (Grid 12) := box27686_23_gram1062_rightRows.map Grid.ofRows
private theorem box27686_23_gram1062_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1062_run0 0 0 1 10 (48814234817367) true = box27686_23_gram1062_right := by decide +kernel

private def box27686_23_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1062_left.bind (run row27686Orientation.signs 13 0x8174847287a142a184909830849380739832873282a1a471a271))).map Grid.toRows)
private def box27686_23_gram1063_run0 : Option (Grid 12) := box27686_23_gram1063_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1063_run0_eq : (box27686_23_gram1062_left.bind (run row27686Orientation.signs 13 0x8174847287a142a184909830849380739832873282a1a471a271)) = box27686_23_gram1063_run0 := by decide +kernel

private theorem box27686_23_gram1063_run : box27686_23_gram1062_left.bind (run row27686Orientation.signs 13 0x8174847287a142a184909830849380739832873282a1a471a271) = box27686_23_gram1063_run0 :=
  box27686_23_gram1063_run0_eq

def box27686_23_gram1063 : Tree 12 := .close 13 0x8174847287a142a184909830849380739832873282a1a471a271
private theorem box27686_23_gram1063_checked : box27686_23_gram1063.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1062_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1063_run (by decide +kernel)

private def box27686_23_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1062_right.bind (run row27686Orientation.signs 4 0xa083a321a471a271))).map Grid.toRows)
private def box27686_23_gram1064_run0 : Option (Grid 12) := box27686_23_gram1064_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1064_run0_eq : (box27686_23_gram1062_right.bind (run row27686Orientation.signs 4 0xa083a321a471a271)) = box27686_23_gram1064_run0 := by decide +kernel

private theorem box27686_23_gram1064_run : box27686_23_gram1062_right.bind (run row27686Orientation.signs 4 0xa083a321a471a271) = box27686_23_gram1064_run0 :=
  box27686_23_gram1064_run0_eq

private def box27686_23_gram1064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1064_run0 0 0 3 7 (78023174260863) false).map Grid.toRows)
private def box27686_23_gram1064_left : Option (Grid 12) := box27686_23_gram1064_leftRows.map Grid.ofRows
private theorem box27686_23_gram1064_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1064_run0 0 0 3 7 (78023174260863) false = box27686_23_gram1064_left := by decide +kernel

private def box27686_23_gram1064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1064_run0 0 0 3 7 (78023174260863) true).map Grid.toRows)
private def box27686_23_gram1064_right : Option (Grid 12) := box27686_23_gram1064_rightRows.map Grid.ofRows
private theorem box27686_23_gram1064_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1064_run0 0 0 3 7 (78023174260863) true = box27686_23_gram1064_right := by decide +kernel

private def box27686_23_gram1065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1064_left.bind (run row27686Orientation.signs 18 0x9074978387a14081984184a08490983084a7849380739832873282a18273a073a3717031))).map Grid.toRows)
private def box27686_23_gram1065_run0 : Option (Grid 12) := box27686_23_gram1065_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1065_run0_eq : (box27686_23_gram1064_left.bind (run row27686Orientation.signs 18 0x9074978387a14081984184a08490983084a7849380739832873282a18273a073a3717031)) = box27686_23_gram1065_run0 := by decide +kernel

private theorem box27686_23_gram1065_run : box27686_23_gram1064_left.bind (run row27686Orientation.signs 18 0x9074978387a14081984184a08490983084a7849380739832873282a18273a073a3717031) = box27686_23_gram1065_run0 :=
  box27686_23_gram1065_run0_eq

def box27686_23_gram1065 : Tree 12 := .close 18 0x9074978387a14081984184a08490983084a7849380739832873282a18273a073a3717031
private theorem box27686_23_gram1065_checked : box27686_23_gram1065.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1064_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1065_run (by decide +kernel)

private def box27686_23_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1064_right.bind (run row27686Orientation.signs 8 0x87a187a081a7a0738073a37187317031))).map Grid.toRows)
private def box27686_23_gram1066_run0 : Option (Grid 12) := box27686_23_gram1066_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1066_run0_eq : (box27686_23_gram1064_right.bind (run row27686Orientation.signs 8 0x87a187a081a7a0738073a37187317031)) = box27686_23_gram1066_run0 := by decide +kernel

private theorem box27686_23_gram1066_run : box27686_23_gram1064_right.bind (run row27686Orientation.signs 8 0x87a187a081a7a0738073a37187317031) = box27686_23_gram1066_run0 :=
  box27686_23_gram1066_run0_eq

def box27686_23_gram1066 : Tree 12 := .close 8 0x87a187a081a7a0738073a37187317031
private theorem box27686_23_gram1066_checked : box27686_23_gram1066.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1064_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1066_run (by decide +kernel)

def box27686_23_gram1064 : Tree 12 := .split 4 0xa083a321a471a271 3 7 (78023174260863) box27686_23_gram1065 box27686_23_gram1066
private theorem box27686_23_gram1064_checked : box27686_23_gram1064.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1062_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1064_run box27686_23_gram1064_left_eq box27686_23_gram1064_right_eq box27686_23_gram1065_checked box27686_23_gram1066_checked

def box27686_23_gram1062 : Tree 12 := .split 15 0x213032108273923121303210923021303210917321734371327187317031 1 10 (48814234817367) box27686_23_gram1063 box27686_23_gram1064
private theorem box27686_23_gram1062_checked : box27686_23_gram1062.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1061_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1062_run box27686_23_gram1062_left_eq box27686_23_gram1062_right_eq box27686_23_gram1063_checked box27686_23_gram1064_checked

private def box27686_23_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1061_right.bind (run row27686Orientation.signs 3 0x847143717031))).map Grid.toRows)
private def box27686_23_gram1067_run0 : Option (Grid 12) := box27686_23_gram1067_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1067_run0_eq : (box27686_23_gram1061_right.bind (run row27686Orientation.signs 3 0x847143717031)) = box27686_23_gram1067_run0 := by decide +kernel

private theorem box27686_23_gram1067_run : box27686_23_gram1061_right.bind (run row27686Orientation.signs 3 0x847143717031) = box27686_23_gram1067_run0 :=
  box27686_23_gram1067_run0_eq

private def box27686_23_gram1067_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1067_run0 0 0 1 10 (48814234817367) false).map Grid.toRows)
private def box27686_23_gram1067_left : Option (Grid 12) := box27686_23_gram1067_leftRows.map Grid.ofRows
private theorem box27686_23_gram1067_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1067_run0 0 0 1 10 (48814234817367) false = box27686_23_gram1067_left := by decide +kernel

private def box27686_23_gram1067_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1067_run0 0 0 1 10 (48814234817367) true).map Grid.toRows)
private def box27686_23_gram1067_right : Option (Grid 12) := box27686_23_gram1067_rightRows.map Grid.ofRows
private theorem box27686_23_gram1067_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1067_run0 0 0 1 10 (48814234817367) true = box27686_23_gram1067_right := by decide +kernel

private def box27686_23_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1067_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471))).map Grid.toRows)
private def box27686_23_gram1068_run0 : Option (Grid 12) := box27686_23_gram1068_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1068_run0_eq : (box27686_23_gram1067_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471)) = box27686_23_gram1068_run0 := by decide +kernel

private theorem box27686_23_gram1068_run : box27686_23_gram1067_left.bind (run row27686Orientation.signs 7 0x87418490984084a7807387a1a471) = box27686_23_gram1068_run0 :=
  box27686_23_gram1068_run0_eq

def box27686_23_gram1068 : Tree 12 := .close 7 0x87418490984084a7807387a1a471
private theorem box27686_23_gram1068_checked : box27686_23_gram1068.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1067_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1068_run (by decide +kernel)

private def box27686_23_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1067_right.bind (run row27686Orientation.signs 2 0xa341a471))).map Grid.toRows)
private def box27686_23_gram1069_run0 : Option (Grid 12) := box27686_23_gram1069_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1069_run0_eq : (box27686_23_gram1067_right.bind (run row27686Orientation.signs 2 0xa341a471)) = box27686_23_gram1069_run0 := by decide +kernel

private theorem box27686_23_gram1069_run : box27686_23_gram1067_right.bind (run row27686Orientation.signs 2 0xa341a471) = box27686_23_gram1069_run0 :=
  box27686_23_gram1069_run0_eq

private def box27686_23_gram1069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1069_run0 0 0 3 7 (78023174260863) false).map Grid.toRows)
private def box27686_23_gram1069_left : Option (Grid 12) := box27686_23_gram1069_leftRows.map Grid.ofRows
private theorem box27686_23_gram1069_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1069_run0 0 0 3 7 (78023174260863) false = box27686_23_gram1069_left := by decide +kernel

private def box27686_23_gram1069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1069_run0 0 0 3 7 (78023174260863) true).map Grid.toRows)
private def box27686_23_gram1069_right : Option (Grid 12) := box27686_23_gram1069_rightRows.map Grid.ofRows
private theorem box27686_23_gram1069_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1069_run0 0 0 3 7 (78023174260863) true = box27686_23_gram1069_right := by decide +kernel

private def box27686_23_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1069_left.bind (run row27686Orientation.signs 10 0x87418490983084a78173807387a187a3a3717031))).map Grid.toRows)
private def box27686_23_gram1070_run0 : Option (Grid 12) := box27686_23_gram1070_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1070_run0_eq : (box27686_23_gram1069_left.bind (run row27686Orientation.signs 10 0x87418490983084a78173807387a187a3a3717031)) = box27686_23_gram1070_run0 := by decide +kernel

private theorem box27686_23_gram1070_run : box27686_23_gram1069_left.bind (run row27686Orientation.signs 10 0x87418490983084a78173807387a187a3a3717031) = box27686_23_gram1070_run0 :=
  box27686_23_gram1070_run0_eq

def box27686_23_gram1070 : Tree 12 := .close 10 0x87418490983084a78173807387a187a3a3717031
private theorem box27686_23_gram1070_checked : box27686_23_gram1070.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1069_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1070_run (by decide +kernel)

private def box27686_23_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1069_right.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371))).map Grid.toRows)
private def box27686_23_gram1071_run0 : Option (Grid 12) := box27686_23_gram1071_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1071_run0_eq : (box27686_23_gram1069_right.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371)) = box27686_23_gram1071_run0 := by decide +kernel

private theorem box27686_23_gram1071_run : box27686_23_gram1069_right.bind (run row27686Orientation.signs 9 0x87418490983084a78173807387a187a3a371) = box27686_23_gram1071_run0 :=
  box27686_23_gram1071_run0_eq

def box27686_23_gram1071 : Tree 12 := .close 9 0x87418490983084a78173807387a187a3a371
private theorem box27686_23_gram1071_checked : box27686_23_gram1071.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1069_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1071_run (by decide +kernel)

def box27686_23_gram1069 : Tree 12 := .split 2 0xa341a471 3 7 (78023174260863) box27686_23_gram1070 box27686_23_gram1071
private theorem box27686_23_gram1069_checked : box27686_23_gram1069.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1067_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1069_run box27686_23_gram1069_left_eq box27686_23_gram1069_right_eq box27686_23_gram1070_checked box27686_23_gram1071_checked

def box27686_23_gram1067 : Tree 12 := .split 3 0x847143717031 1 10 (48814234817367) box27686_23_gram1068 box27686_23_gram1069
private theorem box27686_23_gram1067_checked : box27686_23_gram1067.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1061_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1067_run box27686_23_gram1067_left_eq box27686_23_gram1067_right_eq box27686_23_gram1068_checked box27686_23_gram1069_checked

def box27686_23_gram1061 : Tree 12 := .split 0 0x0 1 7 (-94359057447180) box27686_23_gram1062 box27686_23_gram1067
private theorem box27686_23_gram1061_checked : box27686_23_gram1061.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1060_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1061_run box27686_23_gram1061_left_eq box27686_23_gram1061_right_eq box27686_23_gram1062_checked box27686_23_gram1067_checked

private def box27686_23_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1060_right.bind (run row27686Orientation.signs 12 0x82a1a27121303210827321303210a2512130321021733271))).map Grid.toRows)
private def box27686_23_gram1072_run0 : Option (Grid 12) := box27686_23_gram1072_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1072_run0_eq : (box27686_23_gram1060_right.bind (run row27686Orientation.signs 12 0x82a1a27121303210827321303210a2512130321021733271)) = box27686_23_gram1072_run0 := by decide +kernel

private theorem box27686_23_gram1072_run : box27686_23_gram1060_right.bind (run row27686Orientation.signs 12 0x82a1a27121303210827321303210a2512130321021733271) = box27686_23_gram1072_run0 :=
  box27686_23_gram1072_run0_eq

private def box27686_23_gram1072_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1072_run0 0 0 1 7 (-94359057447180) false).map Grid.toRows)
private def box27686_23_gram1072_left : Option (Grid 12) := box27686_23_gram1072_leftRows.map Grid.ofRows
private theorem box27686_23_gram1072_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1072_run0 0 0 1 7 (-94359057447180) false = box27686_23_gram1072_left := by decide +kernel

private def box27686_23_gram1072_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1072_run0 0 0 1 7 (-94359057447180) true).map Grid.toRows)
private def box27686_23_gram1072_right : Option (Grid 12) := box27686_23_gram1072_rightRows.map Grid.ofRows
private theorem box27686_23_gram1072_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1072_run0 0 0 1 7 (-94359057447180) true = box27686_23_gram1072_right := by decide +kernel

private def box27686_23_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1072_left.bind (run row27686Orientation.signs 3 0x87a187318721))).map Grid.toRows)
private def box27686_23_gram1073_run0 : Option (Grid 12) := box27686_23_gram1073_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1073_run0_eq : (box27686_23_gram1072_left.bind (run row27686Orientation.signs 3 0x87a187318721)) = box27686_23_gram1073_run0 := by decide +kernel

private theorem box27686_23_gram1073_run : box27686_23_gram1072_left.bind (run row27686Orientation.signs 3 0x87a187318721) = box27686_23_gram1073_run0 :=
  box27686_23_gram1073_run0_eq

def box27686_23_gram1073 : Tree 12 := .close 3 0x87a187318721
private theorem box27686_23_gram1073_checked : box27686_23_gram1073.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1072_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1073_run (by decide +kernel)

private def box27686_23_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1072_right.bind (run row27686Orientation.signs 4 0x71a887a187318721))).map Grid.toRows)
private def box27686_23_gram1074_run0 : Option (Grid 12) := box27686_23_gram1074_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1074_run0_eq : (box27686_23_gram1072_right.bind (run row27686Orientation.signs 4 0x71a887a187318721)) = box27686_23_gram1074_run0 := by decide +kernel

private theorem box27686_23_gram1074_run : box27686_23_gram1072_right.bind (run row27686Orientation.signs 4 0x71a887a187318721) = box27686_23_gram1074_run0 :=
  box27686_23_gram1074_run0_eq

def box27686_23_gram1074 : Tree 12 := .close 4 0x71a887a187318721
private theorem box27686_23_gram1074_checked : box27686_23_gram1074.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1072_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1074_run (by decide +kernel)

def box27686_23_gram1072 : Tree 12 := .split 12 0x82a1a27121303210827321303210a2512130321021733271 1 7 (-94359057447180) box27686_23_gram1073 box27686_23_gram1074
private theorem box27686_23_gram1072_checked : box27686_23_gram1072.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1060_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1072_run box27686_23_gram1072_left_eq box27686_23_gram1072_right_eq box27686_23_gram1073_checked box27686_23_gram1074_checked

def box27686_23_gram1060 : Tree 12 := .split 0 0x0 3 7 (89859350602758) box27686_23_gram1061 box27686_23_gram1072
private theorem box27686_23_gram1060_checked : box27686_23_gram1060.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1059_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1060_run box27686_23_gram1060_left_eq box27686_23_gram1060_right_eq box27686_23_gram1061_checked box27686_23_gram1072_checked

private theorem box27686_23_gram1075_run : box27686_23_gram1059_right.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1059_right :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1059_right

private def box27686_23_gram1075_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1059_right 0 0 3 7 (89859350602758) false).map Grid.toRows)
private def box27686_23_gram1075_left : Option (Grid 12) := box27686_23_gram1075_leftRows.map Grid.ofRows
private theorem box27686_23_gram1075_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1059_right 0 0 3 7 (89859350602758) false = box27686_23_gram1075_left := by decide +kernel

private def box27686_23_gram1075_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1059_right 0 0 3 7 (89859350602758) true).map Grid.toRows)
private def box27686_23_gram1075_right : Option (Grid 12) := box27686_23_gram1075_rightRows.map Grid.ofRows
private theorem box27686_23_gram1075_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1059_right 0 0 3 7 (89859350602758) true = box27686_23_gram1075_right := by decide +kernel

private theorem box27686_23_gram1076_run : box27686_23_gram1075_left.bind (run row27686Orientation.signs 0 0x0) = box27686_23_gram1075_left :=
  run_from_zero row27686Orientation.signs 0 box27686_23_gram1075_left

private def box27686_23_gram1076_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1075_left 0 0 1 7 (-94359057447180) false).map Grid.toRows)
private def box27686_23_gram1076_left : Option (Grid 12) := box27686_23_gram1076_leftRows.map Grid.ofRows
private theorem box27686_23_gram1076_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1075_left 0 0 1 7 (-94359057447180) false = box27686_23_gram1076_left := by decide +kernel

private def box27686_23_gram1076_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1075_left 0 0 1 7 (-94359057447180) true).map Grid.toRows)
private def box27686_23_gram1076_right : Option (Grid 12) := box27686_23_gram1076_rightRows.map Grid.ofRows
private theorem box27686_23_gram1076_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1075_left 0 0 1 7 (-94359057447180) true = box27686_23_gram1076_right := by decide +kernel

private def box27686_23_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1076_left.bind (run row27686Orientation.signs 3 0x917343717031))).map Grid.toRows)
private def box27686_23_gram1077_run0 : Option (Grid 12) := box27686_23_gram1077_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1077_run0_eq : (box27686_23_gram1076_left.bind (run row27686Orientation.signs 3 0x917343717031)) = box27686_23_gram1077_run0 := by decide +kernel

private theorem box27686_23_gram1077_run : box27686_23_gram1076_left.bind (run row27686Orientation.signs 3 0x917343717031) = box27686_23_gram1077_run0 :=
  box27686_23_gram1077_run0_eq

private def box27686_23_gram1077_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1077_run0 0 0 1 10 (94359057447178) false).map Grid.toRows)
private def box27686_23_gram1077_left : Option (Grid 12) := box27686_23_gram1077_leftRows.map Grid.ofRows
private theorem box27686_23_gram1077_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1077_run0 0 0 1 10 (94359057447178) false = box27686_23_gram1077_left := by decide +kernel

private def box27686_23_gram1077_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1077_run0 0 0 1 10 (94359057447178) true).map Grid.toRows)
private def box27686_23_gram1077_right : Option (Grid 12) := box27686_23_gram1077_rightRows.map Grid.ofRows
private theorem box27686_23_gram1077_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1077_run0 0 0 1 10 (94359057447178) true = box27686_23_gram1077_right := by decide +kernel

private def box27686_23_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1077_left.bind (run row27686Orientation.signs 8 0xa34140314351a051507375a154a1a471))).map Grid.toRows)
private def box27686_23_gram1078_run0 : Option (Grid 12) := box27686_23_gram1078_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1078_run0_eq : (box27686_23_gram1077_left.bind (run row27686Orientation.signs 8 0xa34140314351a051507375a154a1a471)) = box27686_23_gram1078_run0 := by decide +kernel

private theorem box27686_23_gram1078_run : box27686_23_gram1077_left.bind (run row27686Orientation.signs 8 0xa34140314351a051507375a154a1a471) = box27686_23_gram1078_run0 :=
  box27686_23_gram1078_run0_eq

private def box27686_23_gram1078_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1078_run0 0 0 3 7 (78023174260863) false).map Grid.toRows)
private def box27686_23_gram1078_left : Option (Grid 12) := box27686_23_gram1078_leftRows.map Grid.ofRows
private theorem box27686_23_gram1078_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1078_run0 0 0 3 7 (78023174260863) false = box27686_23_gram1078_left := by decide +kernel

private def box27686_23_gram1078_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1078_run0 0 0 3 7 (78023174260863) true).map Grid.toRows)
private def box27686_23_gram1078_right : Option (Grid 12) := box27686_23_gram1078_rightRows.map Grid.ofRows
private theorem box27686_23_gram1078_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1078_run0 0 0 3 7 (78023174260863) true = box27686_23_gram1078_right := by decide +kernel

private def box27686_23_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1078_left.bind (run row27686Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27686_23_gram1079_run0 : Option (Grid 12) := box27686_23_gram1079_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1079_run0_eq : (box27686_23_gram1078_left.bind (run row27686Orientation.signs 2 0x40314371)) = box27686_23_gram1079_run0 := by decide +kernel

private theorem box27686_23_gram1079_run : box27686_23_gram1078_left.bind (run row27686Orientation.signs 2 0x40314371) = box27686_23_gram1079_run0 :=
  box27686_23_gram1079_run0_eq

private def box27686_23_gram1079_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1079_run0 0 0 1 7 (-105745263104633) false).map Grid.toRows)
private def box27686_23_gram1079_left : Option (Grid 12) := box27686_23_gram1079_leftRows.map Grid.ofRows
private theorem box27686_23_gram1079_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1079_run0 0 0 1 7 (-105745263104633) false = box27686_23_gram1079_left := by decide +kernel

private def box27686_23_gram1079_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1079_run0 0 0 1 7 (-105745263104633) true).map Grid.toRows)
private def box27686_23_gram1079_right : Option (Grid 12) := box27686_23_gram1079_rightRows.map Grid.ofRows
private theorem box27686_23_gram1079_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1079_run0 0 0 1 7 (-105745263104633) true = box27686_23_gram1079_right := by decide +kernel

private def box27686_23_gram1080_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1079_left.bind (run row27686Orientation.signs 14 0x987387a1984187a084a09740983084a78493a0738073a47187317031))).map Grid.toRows)
private def box27686_23_gram1080_run0 : Option (Grid 12) := box27686_23_gram1080_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1080_run0_eq : (box27686_23_gram1079_left.bind (run row27686Orientation.signs 14 0x987387a1984187a084a09740983084a78493a0738073a47187317031)) = box27686_23_gram1080_run0 := by decide +kernel

private theorem box27686_23_gram1080_run : box27686_23_gram1079_left.bind (run row27686Orientation.signs 14 0x987387a1984187a084a09740983084a78493a0738073a47187317031) = box27686_23_gram1080_run0 :=
  box27686_23_gram1080_run0_eq

def box27686_23_gram1080 : Tree 12 := .close 14 0x987387a1984187a084a09740983084a78493a0738073a47187317031
private theorem box27686_23_gram1080_checked : box27686_23_gram1080.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1079_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1080_run (by decide +kernel)

private def box27686_23_gram1081_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1079_right.bind (run row27686Orientation.signs 16 0x8074849387a19841403184a084a787a38493a07380739143a471a37143717031))).map Grid.toRows)
private def box27686_23_gram1081_run0 : Option (Grid 12) := box27686_23_gram1081_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1081_run0_eq : (box27686_23_gram1079_right.bind (run row27686Orientation.signs 16 0x8074849387a19841403184a084a787a38493a07380739143a471a37143717031)) = box27686_23_gram1081_run0 := by decide +kernel

private theorem box27686_23_gram1081_run : box27686_23_gram1079_right.bind (run row27686Orientation.signs 16 0x8074849387a19841403184a084a787a38493a07380739143a471a37143717031) = box27686_23_gram1081_run0 :=
  box27686_23_gram1081_run0_eq

def box27686_23_gram1081 : Tree 12 := .close 16 0x8074849387a19841403184a084a787a38493a07380739143a471a37143717031
private theorem box27686_23_gram1081_checked : box27686_23_gram1081.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1079_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1081_run (by decide +kernel)

def box27686_23_gram1079 : Tree 12 := .split 2 0x40314371 1 7 (-105745263104633) box27686_23_gram1080 box27686_23_gram1081
private theorem box27686_23_gram1079_checked : box27686_23_gram1079.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1078_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1079_run box27686_23_gram1079_left_eq box27686_23_gram1079_right_eq box27686_23_gram1080_checked box27686_23_gram1081_checked

private def box27686_23_gram1082_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1078_right.bind (run row27686Orientation.signs 14 0x9074978387a198418431403187a084a084a7a0738073437187317031))).map Grid.toRows)
private def box27686_23_gram1082_run0 : Option (Grid 12) := box27686_23_gram1082_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1082_run0_eq : (box27686_23_gram1078_right.bind (run row27686Orientation.signs 14 0x9074978387a198418431403187a084a084a7a0738073437187317031)) = box27686_23_gram1082_run0 := by decide +kernel

private theorem box27686_23_gram1082_run : box27686_23_gram1078_right.bind (run row27686Orientation.signs 14 0x9074978387a198418431403187a084a084a7a0738073437187317031) = box27686_23_gram1082_run0 :=
  box27686_23_gram1082_run0_eq

def box27686_23_gram1082 : Tree 12 := .close 14 0x9074978387a198418431403187a084a084a7a0738073437187317031
private theorem box27686_23_gram1082_checked : box27686_23_gram1082.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1078_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1082_run (by decide +kernel)

def box27686_23_gram1078 : Tree 12 := .split 8 0xa34140314351a051507375a154a1a471 3 7 (78023174260863) box27686_23_gram1079 box27686_23_gram1082
private theorem box27686_23_gram1078_checked : box27686_23_gram1078.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1077_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1078_run box27686_23_gram1078_left_eq box27686_23_gram1078_right_eq box27686_23_gram1079_checked box27686_23_gram1082_checked

private def box27686_23_gram1083_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1077_right.bind (run row27686Orientation.signs 9 0xa34140314351a051507375a154a1a471a941))).map Grid.toRows)
private def box27686_23_gram1083_run0 : Option (Grid 12) := box27686_23_gram1083_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1083_run0_eq : (box27686_23_gram1077_right.bind (run row27686Orientation.signs 9 0xa34140314351a051507375a154a1a471a941)) = box27686_23_gram1083_run0 := by decide +kernel

private theorem box27686_23_gram1083_run : box27686_23_gram1077_right.bind (run row27686Orientation.signs 9 0xa34140314351a051507375a154a1a471a941) = box27686_23_gram1083_run0 :=
  box27686_23_gram1083_run0_eq

private def box27686_23_gram1083_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1083_run0 0 0 3 7 (78023174260863) false).map Grid.toRows)
private def box27686_23_gram1083_left : Option (Grid 12) := box27686_23_gram1083_leftRows.map Grid.ofRows
private theorem box27686_23_gram1083_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1083_run0 0 0 3 7 (78023174260863) false = box27686_23_gram1083_left := by decide +kernel

private def box27686_23_gram1083_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1083_run0 0 0 3 7 (78023174260863) true).map Grid.toRows)
private def box27686_23_gram1083_right : Option (Grid 12) := box27686_23_gram1083_rightRows.map Grid.ofRows
private theorem box27686_23_gram1083_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1083_run0 0 0 3 7 (78023174260863) true = box27686_23_gram1083_right := by decide +kernel

private def box27686_23_gram1084_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1083_left.bind (run row27686Orientation.signs 24 0x91749783917387a1874187a084a09783807398a087a084908493a983807387a0983084a7807387a0a940a07380737031))).map Grid.toRows)
private def box27686_23_gram1084_run0 : Option (Grid 12) := box27686_23_gram1084_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1084_run0_eq : (box27686_23_gram1083_left.bind (run row27686Orientation.signs 24 0x91749783917387a1874187a084a09783807398a087a084908493a983807387a0983084a7807387a0a940a07380737031)) = box27686_23_gram1084_run0 := by decide +kernel

private theorem box27686_23_gram1084_run : box27686_23_gram1083_left.bind (run row27686Orientation.signs 24 0x91749783917387a1874187a084a09783807398a087a084908493a983807387a0983084a7807387a0a940a07380737031) = box27686_23_gram1084_run0 :=
  box27686_23_gram1084_run0_eq

def box27686_23_gram1084 : Tree 12 := .close 24 0x91749783917387a1874187a084a09783807398a087a084908493a983807387a0983084a7807387a0a940a07380737031
private theorem box27686_23_gram1084_checked : box27686_23_gram1084.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1083_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1084_run (by decide +kernel)

private def box27686_23_gram1085_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1083_right.bind (run row27686Orientation.signs 18 0x913090a8a9838073984187a084a0a94084a7a37584939173a07380734371873175317031))).map Grid.toRows)
private def box27686_23_gram1085_run0 : Option (Grid 12) := box27686_23_gram1085_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1085_run0_eq : (box27686_23_gram1083_right.bind (run row27686Orientation.signs 18 0x913090a8a9838073984187a084a0a94084a7a37584939173a07380734371873175317031)) = box27686_23_gram1085_run0 := by decide +kernel

private theorem box27686_23_gram1085_run : box27686_23_gram1083_right.bind (run row27686Orientation.signs 18 0x913090a8a9838073984187a084a0a94084a7a37584939173a07380734371873175317031) = box27686_23_gram1085_run0 :=
  box27686_23_gram1085_run0_eq

def box27686_23_gram1085 : Tree 12 := .close 18 0x913090a8a9838073984187a084a0a94084a7a37584939173a07380734371873175317031
private theorem box27686_23_gram1085_checked : box27686_23_gram1085.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1083_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1085_run (by decide +kernel)

def box27686_23_gram1083 : Tree 12 := .split 9 0xa34140314351a051507375a154a1a471a941 3 7 (78023174260863) box27686_23_gram1084 box27686_23_gram1085
private theorem box27686_23_gram1083_checked : box27686_23_gram1083.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1077_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1083_run box27686_23_gram1083_left_eq box27686_23_gram1083_right_eq box27686_23_gram1084_checked box27686_23_gram1085_checked

def box27686_23_gram1077 : Tree 12 := .split 3 0x917343717031 1 10 (94359057447178) box27686_23_gram1078 box27686_23_gram1083
private theorem box27686_23_gram1077_checked : box27686_23_gram1077.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1076_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1077_run box27686_23_gram1077_left_eq box27686_23_gram1077_right_eq box27686_23_gram1078_checked box27686_23_gram1083_checked

private def box27686_23_gram1086_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1076_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_23_gram1086_run0 : Option (Grid 12) := box27686_23_gram1086_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1086_run0_eq : (box27686_23_gram1076_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_23_gram1086_run0 := by decide +kernel

private theorem box27686_23_gram1086_run : box27686_23_gram1076_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_23_gram1086_run0 :=
  box27686_23_gram1086_run0_eq

private def box27686_23_gram1086_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1086_run0 0 0 1 10 (94359057447178) false).map Grid.toRows)
private def box27686_23_gram1086_left : Option (Grid 12) := box27686_23_gram1086_leftRows.map Grid.ofRows
private theorem box27686_23_gram1086_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1086_run0 0 0 1 10 (94359057447178) false = box27686_23_gram1086_left := by decide +kernel

private def box27686_23_gram1086_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1086_run0 0 0 1 10 (94359057447178) true).map Grid.toRows)
private def box27686_23_gram1086_right : Option (Grid 12) := box27686_23_gram1086_rightRows.map Grid.ofRows
private theorem box27686_23_gram1086_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1086_run0 0 0 1 10 (94359057447178) true = box27686_23_gram1086_right := by decide +kernel

private def box27686_23_gram1087_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1086_left.bind (run row27686Orientation.signs 3 0x435154a1a471))).map Grid.toRows)
private def box27686_23_gram1087_run0 : Option (Grid 12) := box27686_23_gram1087_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1087_run0_eq : (box27686_23_gram1086_left.bind (run row27686Orientation.signs 3 0x435154a1a471)) = box27686_23_gram1087_run0 := by decide +kernel

private theorem box27686_23_gram1087_run : box27686_23_gram1086_left.bind (run row27686Orientation.signs 3 0x435154a1a471) = box27686_23_gram1087_run0 :=
  box27686_23_gram1087_run0_eq

private def box27686_23_gram1087_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1087_run0 0 0 3 7 (78023174260863) false).map Grid.toRows)
private def box27686_23_gram1087_left : Option (Grid 12) := box27686_23_gram1087_leftRows.map Grid.ofRows
private theorem box27686_23_gram1087_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1087_run0 0 0 3 7 (78023174260863) false = box27686_23_gram1087_left := by decide +kernel

private def box27686_23_gram1087_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1087_run0 0 0 3 7 (78023174260863) true).map Grid.toRows)
private def box27686_23_gram1087_right : Option (Grid 12) := box27686_23_gram1087_rightRows.map Grid.ofRows
private theorem box27686_23_gram1087_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1087_run0 0 0 3 7 (78023174260863) true = box27686_23_gram1087_right := by decide +kernel

private def box27686_23_gram1088_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1087_left.bind (run row27686Orientation.signs 15 0x817487a187418490983084a78173807387a1403187a38493a37143717031))).map Grid.toRows)
private def box27686_23_gram1088_run0 : Option (Grid 12) := box27686_23_gram1088_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1088_run0_eq : (box27686_23_gram1087_left.bind (run row27686Orientation.signs 15 0x817487a187418490983084a78173807387a1403187a38493a37143717031)) = box27686_23_gram1088_run0 := by decide +kernel

private theorem box27686_23_gram1088_run : box27686_23_gram1087_left.bind (run row27686Orientation.signs 15 0x817487a187418490983084a78173807387a1403187a38493a37143717031) = box27686_23_gram1088_run0 :=
  box27686_23_gram1088_run0_eq

def box27686_23_gram1088 : Tree 12 := .close 15 0x817487a187418490983084a78173807387a1403187a38493a37143717031
private theorem box27686_23_gram1088_checked : box27686_23_gram1088.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1087_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1088_run (by decide +kernel)

private def box27686_23_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1087_right.bind (run row27686Orientation.signs 5 0x40319830807343717031))).map Grid.toRows)
private def box27686_23_gram1089_run0 : Option (Grid 12) := box27686_23_gram1089_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1089_run0_eq : (box27686_23_gram1087_right.bind (run row27686Orientation.signs 5 0x40319830807343717031)) = box27686_23_gram1089_run0 := by decide +kernel

private theorem box27686_23_gram1089_run : box27686_23_gram1087_right.bind (run row27686Orientation.signs 5 0x40319830807343717031) = box27686_23_gram1089_run0 :=
  box27686_23_gram1089_run0_eq

private def box27686_23_gram1089_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1089_run0 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram1089_left : Option (Grid 12) := box27686_23_gram1089_leftRows.map Grid.ofRows
private theorem box27686_23_gram1089_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1089_run0 0 0 1 7 (-82972851789727) false = box27686_23_gram1089_left := by decide +kernel

private def box27686_23_gram1089_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1089_run0 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram1089_right : Option (Grid 12) := box27686_23_gram1089_rightRows.map Grid.ofRows
private theorem box27686_23_gram1089_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1089_run0 0 0 1 7 (-82972851789727) true = box27686_23_gram1089_right := by decide +kernel

private def box27686_23_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1089_left.bind (run row27686Orientation.signs 13 0x9074978387a14031984084a787a38493a471a371437187317031))).map Grid.toRows)
private def box27686_23_gram1090_run0 : Option (Grid 12) := box27686_23_gram1090_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1090_run0_eq : (box27686_23_gram1089_left.bind (run row27686Orientation.signs 13 0x9074978387a14031984084a787a38493a471a371437187317031)) = box27686_23_gram1090_run0 := by decide +kernel

private theorem box27686_23_gram1090_run : box27686_23_gram1089_left.bind (run row27686Orientation.signs 13 0x9074978387a14031984084a787a38493a471a371437187317031) = box27686_23_gram1090_run0 :=
  box27686_23_gram1090_run0_eq

def box27686_23_gram1090 : Tree 12 := .close 13 0x9074978387a14031984084a787a38493a471a371437187317031
private theorem box27686_23_gram1090_checked : box27686_23_gram1090.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1089_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1090_run (by decide +kernel)

private def box27686_23_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1089_right.bind (run row27686Orientation.signs 16 0x817484938193817387a1984084a787a3849380739143a471a371437187317031))).map Grid.toRows)
private def box27686_23_gram1091_run0 : Option (Grid 12) := box27686_23_gram1091_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1091_run0_eq : (box27686_23_gram1089_right.bind (run row27686Orientation.signs 16 0x817484938193817387a1984084a787a3849380739143a471a371437187317031)) = box27686_23_gram1091_run0 := by decide +kernel

private theorem box27686_23_gram1091_run : box27686_23_gram1089_right.bind (run row27686Orientation.signs 16 0x817484938193817387a1984084a787a3849380739143a471a371437187317031) = box27686_23_gram1091_run0 :=
  box27686_23_gram1091_run0_eq

def box27686_23_gram1091 : Tree 12 := .close 16 0x817484938193817387a1984084a787a3849380739143a471a371437187317031
private theorem box27686_23_gram1091_checked : box27686_23_gram1091.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1089_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1091_run (by decide +kernel)

def box27686_23_gram1089 : Tree 12 := .split 5 0x40319830807343717031 1 7 (-82972851789727) box27686_23_gram1090 box27686_23_gram1091
private theorem box27686_23_gram1089_checked : box27686_23_gram1089.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1087_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1089_run box27686_23_gram1089_left_eq box27686_23_gram1089_right_eq box27686_23_gram1090_checked box27686_23_gram1091_checked

def box27686_23_gram1087 : Tree 12 := .split 3 0x435154a1a471 3 7 (78023174260863) box27686_23_gram1088 box27686_23_gram1089
private theorem box27686_23_gram1087_checked : box27686_23_gram1087.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1086_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1087_run box27686_23_gram1087_left_eq box27686_23_gram1087_right_eq box27686_23_gram1088_checked box27686_23_gram1089_checked

private def box27686_23_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1086_right.bind (run row27686Orientation.signs 6 0x4351a051507375a154a1a471))).map Grid.toRows)
private def box27686_23_gram1092_run0 : Option (Grid 12) := box27686_23_gram1092_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1092_run0_eq : (box27686_23_gram1086_right.bind (run row27686Orientation.signs 6 0x4351a051507375a154a1a471)) = box27686_23_gram1092_run0 := by decide +kernel

private theorem box27686_23_gram1092_run : box27686_23_gram1086_right.bind (run row27686Orientation.signs 6 0x4351a051507375a154a1a471) = box27686_23_gram1092_run0 :=
  box27686_23_gram1092_run0_eq

private def box27686_23_gram1092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1092_run0 0 0 3 7 (78023174260863) false).map Grid.toRows)
private def box27686_23_gram1092_left : Option (Grid 12) := box27686_23_gram1092_leftRows.map Grid.ofRows
private theorem box27686_23_gram1092_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1092_run0 0 0 3 7 (78023174260863) false = box27686_23_gram1092_left := by decide +kernel

private def box27686_23_gram1092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1092_run0 0 0 3 7 (78023174260863) true).map Grid.toRows)
private def box27686_23_gram1092_right : Option (Grid 12) := box27686_23_gram1092_rightRows.map Grid.ofRows
private theorem box27686_23_gram1092_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1092_run0 0 0 3 7 (78023174260863) true = box27686_23_gram1092_right := by decide +kernel

private def box27686_23_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1092_left.bind (run row27686Orientation.signs 4 0x9741403191734371))).map Grid.toRows)
private def box27686_23_gram1093_run0 : Option (Grid 12) := box27686_23_gram1093_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1093_run0_eq : (box27686_23_gram1092_left.bind (run row27686Orientation.signs 4 0x9741403191734371)) = box27686_23_gram1093_run0 := by decide +kernel

private theorem box27686_23_gram1093_run : box27686_23_gram1092_left.bind (run row27686Orientation.signs 4 0x9741403191734371) = box27686_23_gram1093_run0 :=
  box27686_23_gram1093_run0_eq

private def box27686_23_gram1093_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1093_run0 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram1093_left : Option (Grid 12) := box27686_23_gram1093_leftRows.map Grid.ofRows
private theorem box27686_23_gram1093_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1093_run0 0 0 1 7 (-82972851789727) false = box27686_23_gram1093_left := by decide +kernel

private def box27686_23_gram1093_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1093_run0 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram1093_right : Option (Grid 12) := box27686_23_gram1093_rightRows.map Grid.ofRows
private theorem box27686_23_gram1093_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1093_run0 0 0 1 7 (-82972851789727) true = box27686_23_gram1093_right := by decide +kernel

private def box27686_23_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1093_left.bind (run row27686Orientation.signs 23 0x9084903184a0a084917484939783807387a19871403184a0974084a787a380a3a0739143a471a371437187317031))).map Grid.toRows)
private def box27686_23_gram1094_run0 : Option (Grid 12) := box27686_23_gram1094_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1094_run0_eq : (box27686_23_gram1093_left.bind (run row27686Orientation.signs 23 0x9084903184a0a084917484939783807387a19871403184a0974084a787a380a3a0739143a471a371437187317031)) = box27686_23_gram1094_run0 := by decide +kernel

private theorem box27686_23_gram1094_run : box27686_23_gram1093_left.bind (run row27686Orientation.signs 23 0x9084903184a0a084917484939783807387a19871403184a0974084a787a380a3a0739143a471a371437187317031) = box27686_23_gram1094_run0 :=
  box27686_23_gram1094_run0_eq

def box27686_23_gram1094 : Tree 12 := .close 23 0x9084903184a0a084917484939783807387a19871403184a0974084a787a380a3a0739143a471a371437187317031
private theorem box27686_23_gram1094_checked : box27686_23_gram1094.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1093_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1094_run (by decide +kernel)

private def box27686_23_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1093_right.bind (run row27686Orientation.signs 32 0x973171a881a7917481939783917387a18741917484938193978391739843874198a084a0a9408493a9839783807387a198714031974087a3a0739143a471a37143717031))).map Grid.toRows)
private def box27686_23_gram1095_run0 : Option (Grid 12) := box27686_23_gram1095_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1095_run0_eq : (box27686_23_gram1093_right.bind (run row27686Orientation.signs 32 0x973171a881a7917481939783917387a18741917484938193978391739843874198a084a0a9408493a9839783807387a198714031974087a3a0739143a471a37143717031)) = box27686_23_gram1095_run0 := by decide +kernel

private def box27686_23_gram1095_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1095_run0.bind (run row27686Orientation.signs 2 0x973171a8))).map Grid.toRows)
private def box27686_23_gram1095_run32 : Option (Grid 12) := box27686_23_gram1095_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1095_run32_eq : (box27686_23_gram1095_run0.bind (run row27686Orientation.signs 2 0x973171a8)) = box27686_23_gram1095_run32 := by decide +kernel

private theorem box27686_23_gram1095_run : box27686_23_gram1093_right.bind (run row27686Orientation.signs 34 0x973171a881a7917481939783917387a18741917484938193978391739843874198a084a0a9408493a9839783807387a198714031974087a3a0739143a471a37143717031) = box27686_23_gram1095_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x973171a881a7917481939783917387a18741917484938193978391739843874198a084a0a9408493a9839783807387a198714031974087a3a0739143a471a37143717031 box27686_23_gram1095_run0_eq (box27686_23_gram1095_run32_eq)

def box27686_23_gram1095 : Tree 12 := .close 34 0x973171a881a7917481939783917387a18741917484938193978391739843874198a084a0a9408493a9839783807387a198714031974087a3a0739143a471a37143717031
private theorem box27686_23_gram1095_checked : box27686_23_gram1095.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1093_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1095_run (by decide +kernel)

def box27686_23_gram1093 : Tree 12 := .split 4 0x9741403191734371 1 7 (-82972851789727) box27686_23_gram1094 box27686_23_gram1095
private theorem box27686_23_gram1093_checked : box27686_23_gram1093.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1092_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1093_run box27686_23_gram1093_left_eq box27686_23_gram1093_right_eq box27686_23_gram1094_checked box27686_23_gram1095_checked

private def box27686_23_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1092_right.bind (run row27686Orientation.signs 3 0xa94140314371))).map Grid.toRows)
private def box27686_23_gram1096_run0 : Option (Grid 12) := box27686_23_gram1096_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1096_run0_eq : (box27686_23_gram1092_right.bind (run row27686Orientation.signs 3 0xa94140314371)) = box27686_23_gram1096_run0 := by decide +kernel

private theorem box27686_23_gram1096_run : box27686_23_gram1092_right.bind (run row27686Orientation.signs 3 0xa94140314371) = box27686_23_gram1096_run0 :=
  box27686_23_gram1096_run0_eq

private def box27686_23_gram1096_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1096_run0 0 0 1 7 (-82972851789727) false).map Grid.toRows)
private def box27686_23_gram1096_left : Option (Grid 12) := box27686_23_gram1096_leftRows.map Grid.ofRows
private theorem box27686_23_gram1096_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1096_run0 0 0 1 7 (-82972851789727) false = box27686_23_gram1096_left := by decide +kernel

private def box27686_23_gram1096_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1096_run0 0 0 1 7 (-82972851789727) true).map Grid.toRows)
private def box27686_23_gram1096_right : Option (Grid 12) := box27686_23_gram1096_rightRows.map Grid.ofRows
private theorem box27686_23_gram1096_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1096_run0 0 0 1 7 (-82972851789727) true = box27686_23_gram1096_right := by decide +kernel

private def box27686_23_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1096_left.bind (run row27686Orientation.signs 27 0x40a550a4a084807387a187a084a084938193807354715431403198a0a940984084a787a38493a07380739143a471a371437187317031))).map Grid.toRows)
private def box27686_23_gram1097_run0 : Option (Grid 12) := box27686_23_gram1097_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1097_run0_eq : (box27686_23_gram1096_left.bind (run row27686Orientation.signs 27 0x40a550a4a084807387a187a084a084938193807354715431403198a0a940984084a787a38493a07380739143a471a371437187317031)) = box27686_23_gram1097_run0 := by decide +kernel

private theorem box27686_23_gram1097_run : box27686_23_gram1096_left.bind (run row27686Orientation.signs 27 0x40a550a4a084807387a187a084a084938193807354715431403198a0a940984084a787a38493a07380739143a471a371437187317031) = box27686_23_gram1097_run0 :=
  box27686_23_gram1097_run0_eq

def box27686_23_gram1097 : Tree 12 := .close 27 0x40a550a4a084807387a187a084a084938193807354715431403198a0a940984084a787a38493a07380739143a471a371437187317031
private theorem box27686_23_gram1097_checked : box27686_23_gram1097.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1096_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1097_run (by decide +kernel)

private def box27686_23_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1096_right.bind (run row27686Orientation.signs 29 0xa980a91090a8a08491749783807387a18490a940a084819398a084a084908493807387a14031a940983087a3a07380739143a471a37143717031))).map Grid.toRows)
private def box27686_23_gram1098_run0 : Option (Grid 12) := box27686_23_gram1098_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1098_run0_eq : (box27686_23_gram1096_right.bind (run row27686Orientation.signs 29 0xa980a91090a8a08491749783807387a18490a940a084819398a084a084908493807387a14031a940983087a3a07380739143a471a37143717031)) = box27686_23_gram1098_run0 := by decide +kernel

private theorem box27686_23_gram1098_run : box27686_23_gram1096_right.bind (run row27686Orientation.signs 29 0xa980a91090a8a08491749783807387a18490a940a084819398a084a084908493807387a14031a940983087a3a07380739143a471a37143717031) = box27686_23_gram1098_run0 :=
  box27686_23_gram1098_run0_eq

def box27686_23_gram1098 : Tree 12 := .close 29 0xa980a91090a8a08491749783807387a18490a940a084819398a084a084908493807387a14031a940983087a3a07380739143a471a37143717031
private theorem box27686_23_gram1098_checked : box27686_23_gram1098.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1096_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1098_run (by decide +kernel)

def box27686_23_gram1096 : Tree 12 := .split 3 0xa94140314371 1 7 (-82972851789727) box27686_23_gram1097 box27686_23_gram1098
private theorem box27686_23_gram1096_checked : box27686_23_gram1096.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1092_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1096_run box27686_23_gram1096_left_eq box27686_23_gram1096_right_eq box27686_23_gram1097_checked box27686_23_gram1098_checked

def box27686_23_gram1092 : Tree 12 := .split 6 0x4351a051507375a154a1a471 3 7 (78023174260863) box27686_23_gram1093 box27686_23_gram1096
private theorem box27686_23_gram1092_checked : box27686_23_gram1092.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1086_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1092_run box27686_23_gram1092_left_eq box27686_23_gram1092_right_eq box27686_23_gram1093_checked box27686_23_gram1096_checked

def box27686_23_gram1086 : Tree 12 := .split 1 0x7031 1 10 (94359057447178) box27686_23_gram1087 box27686_23_gram1092
private theorem box27686_23_gram1086_checked : box27686_23_gram1086.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1076_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1086_run box27686_23_gram1086_left_eq box27686_23_gram1086_right_eq box27686_23_gram1087_checked box27686_23_gram1092_checked

def box27686_23_gram1076 : Tree 12 := .split 0 0x0 1 7 (-94359057447180) box27686_23_gram1077 box27686_23_gram1086
private theorem box27686_23_gram1076_checked : box27686_23_gram1076.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1075_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1076_run box27686_23_gram1076_left_eq box27686_23_gram1076_right_eq box27686_23_gram1077_checked box27686_23_gram1086_checked

private def box27686_23_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1075_right.bind (run row27686Orientation.signs 14 0x21303210827321303210a27321303210823021303210917321733271))).map Grid.toRows)
private def box27686_23_gram1099_run0 : Option (Grid 12) := box27686_23_gram1099_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1099_run0_eq : (box27686_23_gram1075_right.bind (run row27686Orientation.signs 14 0x21303210827321303210a27321303210823021303210917321733271)) = box27686_23_gram1099_run0 := by decide +kernel

private theorem box27686_23_gram1099_run : box27686_23_gram1075_right.bind (run row27686Orientation.signs 14 0x21303210827321303210a27321303210823021303210917321733271) = box27686_23_gram1099_run0 :=
  box27686_23_gram1099_run0_eq

private def box27686_23_gram1099_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1099_run0 0 0 1 7 (-94359057447180) false).map Grid.toRows)
private def box27686_23_gram1099_left : Option (Grid 12) := box27686_23_gram1099_leftRows.map Grid.ofRows
private theorem box27686_23_gram1099_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1099_run0 0 0 1 7 (-94359057447180) false = box27686_23_gram1099_left := by decide +kernel

private def box27686_23_gram1099_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1099_run0 0 0 1 7 (-94359057447180) true).map Grid.toRows)
private def box27686_23_gram1099_right : Option (Grid 12) := box27686_23_gram1099_rightRows.map Grid.ofRows
private theorem box27686_23_gram1099_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1099_run0 0 0 1 7 (-94359057447180) true = box27686_23_gram1099_right := by decide +kernel

private def box27686_23_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1099_left.bind (run row27686Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27686_23_gram1100_run0 : Option (Grid 12) := box27686_23_gram1100_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1100_run0_eq : (box27686_23_gram1099_left.bind (run row27686Orientation.signs 3 0x321021733271)) = box27686_23_gram1100_run0 := by decide +kernel

private theorem box27686_23_gram1100_run : box27686_23_gram1099_left.bind (run row27686Orientation.signs 3 0x321021733271) = box27686_23_gram1100_run0 :=
  box27686_23_gram1100_run0_eq

def box27686_23_gram1100 : Tree 12 := .close 3 0x321021733271
private theorem box27686_23_gram1100_checked : box27686_23_gram1100.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1099_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1100_run (by decide +kernel)

private def box27686_23_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1099_right.bind (run row27686Orientation.signs 6 0x507375a18471a27187317031))).map Grid.toRows)
private def box27686_23_gram1101_run0 : Option (Grid 12) := box27686_23_gram1101_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1101_run0_eq : (box27686_23_gram1099_right.bind (run row27686Orientation.signs 6 0x507375a18471a27187317031)) = box27686_23_gram1101_run0 := by decide +kernel

private theorem box27686_23_gram1101_run : box27686_23_gram1099_right.bind (run row27686Orientation.signs 6 0x507375a18471a27187317031) = box27686_23_gram1101_run0 :=
  box27686_23_gram1101_run0_eq

private def box27686_23_gram1101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1101_run0 0 0 1 10 (94359057447178) false).map Grid.toRows)
private def box27686_23_gram1101_left : Option (Grid 12) := box27686_23_gram1101_leftRows.map Grid.ofRows
private theorem box27686_23_gram1101_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1101_run0 0 0 1 10 (94359057447178) false = box27686_23_gram1101_left := by decide +kernel

private def box27686_23_gram1101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1101_run0 0 0 1 10 (94359057447178) true).map Grid.toRows)
private def box27686_23_gram1101_right : Option (Grid 12) := box27686_23_gram1101_rightRows.map Grid.ofRows
private theorem box27686_23_gram1101_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1101_run0 0 0 1 10 (94359057447178) true = box27686_23_gram1101_right := by decide +kernel

private def box27686_23_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1101_left.bind (run row27686Orientation.signs 29 0xa84184a0a49084908190a9809810a0879174978370838173807387a1a0814081984184a08490984084a7a073807387a282a1a471a271a051a321))).map Grid.toRows)
private def box27686_23_gram1102_run0 : Option (Grid 12) := box27686_23_gram1102_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1102_run0_eq : (box27686_23_gram1101_left.bind (run row27686Orientation.signs 29 0xa84184a0a49084908190a9809810a0879174978370838173807387a1a0814081984184a08490984084a7a073807387a282a1a471a271a051a321)) = box27686_23_gram1102_run0 := by decide +kernel

private theorem box27686_23_gram1102_run : box27686_23_gram1101_left.bind (run row27686Orientation.signs 29 0xa84184a0a49084908190a9809810a0879174978370838173807387a1a0814081984184a08490984084a7a073807387a282a1a471a271a051a321) = box27686_23_gram1102_run0 :=
  box27686_23_gram1102_run0_eq

def box27686_23_gram1102 : Tree 12 := .close 29 0xa84184a0a49084908190a9809810a0879174978370838173807387a1a0814081984184a08490984084a7a073807387a282a1a471a271a051a321
private theorem box27686_23_gram1102_checked : box27686_23_gram1102.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1101_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1102_run (by decide +kernel)

private def box27686_23_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1101_right.bind (run row27686Orientation.signs 9 0x43515471a051a94184a7507375a1a471a271))).map Grid.toRows)
private def box27686_23_gram1103_run0 : Option (Grid 12) := box27686_23_gram1103_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1103_run0_eq : (box27686_23_gram1101_right.bind (run row27686Orientation.signs 9 0x43515471a051a94184a7507375a1a471a271)) = box27686_23_gram1103_run0 := by decide +kernel

private theorem box27686_23_gram1103_run : box27686_23_gram1101_right.bind (run row27686Orientation.signs 9 0x43515471a051a94184a7507375a1a471a271) = box27686_23_gram1103_run0 :=
  box27686_23_gram1103_run0_eq

private def box27686_23_gram1103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1103_run0 0 0 3 7 (101695526944653) false).map Grid.toRows)
private def box27686_23_gram1103_left : Option (Grid 12) := box27686_23_gram1103_leftRows.map Grid.ofRows
private theorem box27686_23_gram1103_left_eq : splitChild? row27686Orientation.signs box27686_23_gram1103_run0 0 0 3 7 (101695526944653) false = box27686_23_gram1103_left := by decide +kernel

private def box27686_23_gram1103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram1103_run0 0 0 3 7 (101695526944653) true).map Grid.toRows)
private def box27686_23_gram1103_right : Option (Grid 12) := box27686_23_gram1103_rightRows.map Grid.ofRows
private theorem box27686_23_gram1103_right_eq : splitChild? row27686Orientation.signs box27686_23_gram1103_run0 0 0 3 7 (101695526944653) true = box27686_23_gram1103_right := by decide +kernel

private def box27686_23_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1103_left.bind (run row27686Orientation.signs 23 0x87a1873181939174978387a187a0807387a09840807387a084a0807387a0807387a0807387a0a0738073a3717031))).map Grid.toRows)
private def box27686_23_gram1104_run0 : Option (Grid 12) := box27686_23_gram1104_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1104_run0_eq : (box27686_23_gram1103_left.bind (run row27686Orientation.signs 23 0x87a1873181939174978387a187a0807387a09840807387a084a0807387a0807387a0807387a0a0738073a3717031)) = box27686_23_gram1104_run0 := by decide +kernel

private theorem box27686_23_gram1104_run : box27686_23_gram1103_left.bind (run row27686Orientation.signs 23 0x87a1873181939174978387a187a0807387a09840807387a084a0807387a0807387a0807387a0a0738073a3717031) = box27686_23_gram1104_run0 :=
  box27686_23_gram1104_run0_eq

def box27686_23_gram1104 : Tree 12 := .close 23 0x87a1873181939174978387a187a0807387a09840807387a084a0807387a0807387a0807387a0a0738073a3717031
private theorem box27686_23_gram1104_checked : box27686_23_gram1104.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1103_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1104_run (by decide +kernel)

private def box27686_23_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1103_right.bind (run row27686Orientation.signs 32 0x84a0a4908490a980984090a8a0849083807387a14081a471703198a087a084a0a4908490a980a940984071a58493a0738073a471753170314031a32198a087a084a09840213071a5a375a07380737032a37153714371327175317031))).map Grid.toRows)
private def box27686_23_gram1105_run0 : Option (Grid 12) := box27686_23_gram1105_run0Rows.map Grid.ofRows
private theorem box27686_23_gram1105_run0_eq : (box27686_23_gram1103_right.bind (run row27686Orientation.signs 32 0x84a0a4908490a980984090a8a0849083807387a14081a471703198a087a084a0a4908490a980a940984071a58493a0738073a471753170314031a32198a087a084a09840213071a5a375a07380737032a37153714371327175317031)) = box27686_23_gram1105_run0 := by decide +kernel

private def box27686_23_gram1105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram1105_run0.bind (run row27686Orientation.signs 14 0x84a0a4908490a980984090a8a0849083807387a14081a471703198a0))).map Grid.toRows)
private def box27686_23_gram1105_run32 : Option (Grid 12) := box27686_23_gram1105_run32Rows.map Grid.ofRows
private theorem box27686_23_gram1105_run32_eq : (box27686_23_gram1105_run0.bind (run row27686Orientation.signs 14 0x84a0a4908490a980984090a8a0849083807387a14081a471703198a0)) = box27686_23_gram1105_run32 := by decide +kernel

private theorem box27686_23_gram1105_run : box27686_23_gram1103_right.bind (run row27686Orientation.signs 46 0x84a0a4908490a980984090a8a0849083807387a14081a471703198a087a084a0a4908490a980a940984071a58493a0738073a471753170314031a32198a087a084a09840213071a5a375a07380737032a37153714371327175317031) = box27686_23_gram1105_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x84a0a4908490a980984090a8a0849083807387a14081a471703198a087a084a0a4908490a980a940984071a58493a0738073a471753170314031a32198a087a084a09840213071a5a375a07380737032a37153714371327175317031 box27686_23_gram1105_run0_eq (box27686_23_gram1105_run32_eq)

def box27686_23_gram1105 : Tree 12 := .close 46 0x84a0a4908490a980984090a8a0849083807387a14081a471703198a087a084a0a4908490a980a940984071a58493a0738073a471753170314031a32198a087a084a09840213071a5a375a07380737032a37153714371327175317031
private theorem box27686_23_gram1105_checked : box27686_23_gram1105.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1103_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram1105_run (by decide +kernel)

def box27686_23_gram1103 : Tree 12 := .split 9 0x43515471a051a94184a7507375a1a471a271 3 7 (101695526944653) box27686_23_gram1104 box27686_23_gram1105
private theorem box27686_23_gram1103_checked : box27686_23_gram1103.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1101_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1103_run box27686_23_gram1103_left_eq box27686_23_gram1103_right_eq box27686_23_gram1104_checked box27686_23_gram1105_checked

def box27686_23_gram1101 : Tree 12 := .split 6 0x507375a18471a27187317031 1 10 (94359057447178) box27686_23_gram1102 box27686_23_gram1103
private theorem box27686_23_gram1101_checked : box27686_23_gram1101.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1099_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1101_run box27686_23_gram1101_left_eq box27686_23_gram1101_right_eq box27686_23_gram1102_checked box27686_23_gram1103_checked

def box27686_23_gram1099 : Tree 12 := .split 14 0x21303210827321303210a27321303210823021303210917321733271 1 7 (-94359057447180) box27686_23_gram1100 box27686_23_gram1101
private theorem box27686_23_gram1099_checked : box27686_23_gram1099.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1075_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1099_run box27686_23_gram1099_left_eq box27686_23_gram1099_right_eq box27686_23_gram1100_checked box27686_23_gram1101_checked

def box27686_23_gram1075 : Tree 12 := .split 0 0x0 3 7 (89859350602758) box27686_23_gram1076 box27686_23_gram1099
private theorem box27686_23_gram1075_checked : box27686_23_gram1075.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1059_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1075_run box27686_23_gram1075_left_eq box27686_23_gram1075_right_eq box27686_23_gram1076_checked box27686_23_gram1099_checked

def box27686_23_gram1059 : Tree 12 := .split 2 0x32102130 1 10 (71586646132273) box27686_23_gram1060 box27686_23_gram1075
theorem box27686_23_gram1059_checked : box27686_23_gram1059.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram1058_left = true :=
  Tree.checkToFrom_split_eq box27686_23_gram1059_run box27686_23_gram1059_left_eq box27686_23_gram1059_right_eq box27686_23_gram1060_checked box27686_23_gram1075_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
