module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_29_gram1143_run : box27686_29_gram1142_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1142_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1142_left

private def box27686_29_gram1143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1142_left 0 0 3 7 (44875049753697) false).map Grid.toRows)
private def box27686_29_gram1143_left : Option (Grid 12) := box27686_29_gram1143_leftRows.map Grid.ofRows
private theorem box27686_29_gram1143_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1142_left 0 0 3 7 (44875049753697) false = box27686_29_gram1143_left := by decide +kernel

private def box27686_29_gram1143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1142_left 0 0 3 7 (44875049753697) true).map Grid.toRows)
private def box27686_29_gram1143_right : Option (Grid 12) := box27686_29_gram1143_rightRows.map Grid.ofRows
private theorem box27686_29_gram1143_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1142_left 0 0 3 7 (44875049753697) true = box27686_29_gram1143_right := by decide +kernel

private theorem box27686_29_gram1144_run : box27686_29_gram1143_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1143_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1143_left

private def box27686_29_gram1144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1143_left 0 0 1 10 (51827411798673) false).map Grid.toRows)
private def box27686_29_gram1144_left : Option (Grid 12) := box27686_29_gram1144_leftRows.map Grid.ofRows
private theorem box27686_29_gram1144_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1143_left 0 0 1 10 (51827411798673) false = box27686_29_gram1144_left := by decide +kernel

private def box27686_29_gram1144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1143_left 0 0 1 10 (51827411798673) true).map Grid.toRows)
private def box27686_29_gram1144_right : Option (Grid 12) := box27686_29_gram1144_rightRows.map Grid.ofRows
private theorem box27686_29_gram1144_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1143_left 0 0 1 10 (51827411798673) true = box27686_29_gram1144_right := by decide +kernel

private theorem box27686_29_gram1145_run : box27686_29_gram1144_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1144_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1144_left

private def box27686_29_gram1145_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1144_left 0 0 1 7 (-95511602917857) false).map Grid.toRows)
private def box27686_29_gram1145_left : Option (Grid 12) := box27686_29_gram1145_leftRows.map Grid.ofRows
private theorem box27686_29_gram1145_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1144_left 0 0 1 7 (-95511602917857) false = box27686_29_gram1145_left := by decide +kernel

private def box27686_29_gram1145_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1144_left 0 0 1 7 (-95511602917857) true).map Grid.toRows)
private def box27686_29_gram1145_right : Option (Grid 12) := box27686_29_gram1145_rightRows.map Grid.ofRows
private theorem box27686_29_gram1145_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1144_left 0 0 1 7 (-95511602917857) true = box27686_29_gram1145_right := by decide +kernel

private def box27686_29_gram1146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1145_left.bind (run row27686Orientation.signs 2 0xa4718471))).map Grid.toRows)
private def box27686_29_gram1146_run0 : Option (Grid 12) := box27686_29_gram1146_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1146_run0_eq : (box27686_29_gram1145_left.bind (run row27686Orientation.signs 2 0xa4718471)) = box27686_29_gram1146_run0 := by decide +kernel

private theorem box27686_29_gram1146_run : box27686_29_gram1145_left.bind (run row27686Orientation.signs 2 0xa4718471) = box27686_29_gram1146_run0 :=
  box27686_29_gram1146_run0_eq

private def box27686_29_gram1146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1146_run0 0 0 3 7 (33128308897353) false).map Grid.toRows)
private def box27686_29_gram1146_left : Option (Grid 12) := box27686_29_gram1146_leftRows.map Grid.ofRows
private theorem box27686_29_gram1146_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1146_run0 0 0 3 7 (33128308897353) false = box27686_29_gram1146_left := by decide +kernel

private def box27686_29_gram1146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1146_run0 0 0 3 7 (33128308897353) true).map Grid.toRows)
private def box27686_29_gram1146_right : Option (Grid 12) := box27686_29_gram1146_rightRows.map Grid.ofRows
private theorem box27686_29_gram1146_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1146_run0 0 0 3 7 (33128308897353) true = box27686_29_gram1146_right := by decide +kernel

private def box27686_29_gram1147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1146_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_29_gram1147_run0 : Option (Grid 12) := box27686_29_gram1147_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1147_run0_eq : (box27686_29_gram1146_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031)) = box27686_29_gram1147_run0 := by decide +kernel

private theorem box27686_29_gram1147_run : box27686_29_gram1146_left.bind (run row27686Orientation.signs 9 0x87418490984084a7807387a187a3a3717031) = box27686_29_gram1147_run0 :=
  box27686_29_gram1147_run0_eq

def box27686_29_gram1147 : Tree 12 := .close 9 0x87418490984084a7807387a187a3a3717031
private theorem box27686_29_gram1147_checked : box27686_29_gram1147.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1146_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1147_run (by decide +kernel)

private def box27686_29_gram1148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1146_right.bind (run row27686Orientation.signs 3 0x87a3a3717031))).map Grid.toRows)
private def box27686_29_gram1148_run0 : Option (Grid 12) := box27686_29_gram1148_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1148_run0_eq : (box27686_29_gram1146_right.bind (run row27686Orientation.signs 3 0x87a3a3717031)) = box27686_29_gram1148_run0 := by decide +kernel

private theorem box27686_29_gram1148_run : box27686_29_gram1146_right.bind (run row27686Orientation.signs 3 0x87a3a3717031) = box27686_29_gram1148_run0 :=
  box27686_29_gram1148_run0_eq

private def box27686_29_gram1148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1148_run0 0 0 1 10 (40577268231256) false).map Grid.toRows)
private def box27686_29_gram1148_left : Option (Grid 12) := box27686_29_gram1148_leftRows.map Grid.ofRows
private theorem box27686_29_gram1148_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1148_run0 0 0 1 10 (40577268231256) false = box27686_29_gram1148_left := by decide +kernel

private def box27686_29_gram1148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1148_run0 0 0 1 10 (40577268231256) true).map Grid.toRows)
private def box27686_29_gram1148_right : Option (Grid 12) := box27686_29_gram1148_rightRows.map Grid.ofRows
private theorem box27686_29_gram1148_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1148_run0 0 0 1 10 (40577268231256) true = box27686_29_gram1148_right := by decide +kernel

private def box27686_29_gram1149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1148_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1))).map Grid.toRows)
private def box27686_29_gram1149_run0 : Option (Grid 12) := box27686_29_gram1149_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1149_run0_eq : (box27686_29_gram1148_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1)) = box27686_29_gram1149_run0 := by decide +kernel

private theorem box27686_29_gram1149_run : box27686_29_gram1148_left.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1) = box27686_29_gram1149_run0 :=
  box27686_29_gram1149_run0_eq

def box27686_29_gram1149 : Tree 12 := .close 6 0x87418490984084a7807387a1
private theorem box27686_29_gram1149_checked : box27686_29_gram1149.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1148_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1149_run (by decide +kernel)

private def box27686_29_gram1150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1148_right.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1))).map Grid.toRows)
private def box27686_29_gram1150_run0 : Option (Grid 12) := box27686_29_gram1150_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1150_run0_eq : (box27686_29_gram1148_right.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1)) = box27686_29_gram1150_run0 := by decide +kernel

private theorem box27686_29_gram1150_run : box27686_29_gram1148_right.bind (run row27686Orientation.signs 6 0x87418490984084a7807387a1) = box27686_29_gram1150_run0 :=
  box27686_29_gram1150_run0_eq

def box27686_29_gram1150 : Tree 12 := .close 6 0x87418490984084a7807387a1
private theorem box27686_29_gram1150_checked : box27686_29_gram1150.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1148_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1150_run (by decide +kernel)

def box27686_29_gram1148 : Tree 12 := .split 3 0x87a3a3717031 1 10 (40577268231256) box27686_29_gram1149 box27686_29_gram1150
private theorem box27686_29_gram1148_checked : box27686_29_gram1148.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1146_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1148_run box27686_29_gram1148_left_eq box27686_29_gram1148_right_eq box27686_29_gram1149_checked box27686_29_gram1150_checked

def box27686_29_gram1146 : Tree 12 := .split 2 0xa4718471 3 7 (33128308897353) box27686_29_gram1147 box27686_29_gram1148
private theorem box27686_29_gram1146_checked : box27686_29_gram1146.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1145_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1146_run box27686_29_gram1146_left_eq box27686_29_gram1146_right_eq box27686_29_gram1147_checked box27686_29_gram1148_checked

private def box27686_29_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1145_right.bind (run row27686Orientation.signs 14 0x98109174978387a1984084a78173807387a187a3a4718471a3717031))).map Grid.toRows)
private def box27686_29_gram1151_run0 : Option (Grid 12) := box27686_29_gram1151_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1151_run0_eq : (box27686_29_gram1145_right.bind (run row27686Orientation.signs 14 0x98109174978387a1984084a78173807387a187a3a4718471a3717031)) = box27686_29_gram1151_run0 := by decide +kernel

private theorem box27686_29_gram1151_run : box27686_29_gram1145_right.bind (run row27686Orientation.signs 14 0x98109174978387a1984084a78173807387a187a3a4718471a3717031) = box27686_29_gram1151_run0 :=
  box27686_29_gram1151_run0_eq

def box27686_29_gram1151 : Tree 12 := .close 14 0x98109174978387a1984084a78173807387a187a3a4718471a3717031
private theorem box27686_29_gram1151_checked : box27686_29_gram1151.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1145_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1151_run (by decide +kernel)

def box27686_29_gram1145 : Tree 12 := .split 0 0x0 1 7 (-95511602917857) box27686_29_gram1146 box27686_29_gram1151
private theorem box27686_29_gram1145_checked : box27686_29_gram1145.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1144_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1145_run box27686_29_gram1145_left_eq box27686_29_gram1145_right_eq box27686_29_gram1146_checked box27686_29_gram1151_checked

private theorem box27686_29_gram1152_run : box27686_29_gram1144_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1144_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1144_right

private def box27686_29_gram1152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1144_right 0 0 1 7 (-95511602917857) false).map Grid.toRows)
private def box27686_29_gram1152_left : Option (Grid 12) := box27686_29_gram1152_leftRows.map Grid.ofRows
private theorem box27686_29_gram1152_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1144_right 0 0 1 7 (-95511602917857) false = box27686_29_gram1152_left := by decide +kernel

private def box27686_29_gram1152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1144_right 0 0 1 7 (-95511602917857) true).map Grid.toRows)
private def box27686_29_gram1152_right : Option (Grid 12) := box27686_29_gram1152_rightRows.map Grid.ofRows
private theorem box27686_29_gram1152_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1144_right 0 0 1 7 (-95511602917857) true = box27686_29_gram1152_right := by decide +kernel

private theorem box27686_29_gram1153_run : box27686_29_gram1152_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1152_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1152_left

private def box27686_29_gram1153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1152_left 0 0 3 7 (33128308897353) false).map Grid.toRows)
private def box27686_29_gram1153_left : Option (Grid 12) := box27686_29_gram1153_leftRows.map Grid.ofRows
private theorem box27686_29_gram1153_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1152_left 0 0 3 7 (33128308897353) false = box27686_29_gram1153_left := by decide +kernel

private def box27686_29_gram1153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1152_left 0 0 3 7 (33128308897353) true).map Grid.toRows)
private def box27686_29_gram1153_right : Option (Grid 12) := box27686_29_gram1153_rightRows.map Grid.ofRows
private theorem box27686_29_gram1153_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1152_left 0 0 3 7 (33128308897353) true = box27686_29_gram1153_right := by decide +kernel

private def box27686_29_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1153_left.bind (run row27686Orientation.signs 10 0x91749783917397809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_29_gram1154_run0 : Option (Grid 12) := box27686_29_gram1154_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1154_run0_eq : (box27686_29_gram1153_left.bind (run row27686Orientation.signs 10 0x91749783917397809830807387a187a3a3717031)) = box27686_29_gram1154_run0 := by decide +kernel

private theorem box27686_29_gram1154_run : box27686_29_gram1153_left.bind (run row27686Orientation.signs 10 0x91749783917397809830807387a187a3a3717031) = box27686_29_gram1154_run0 :=
  box27686_29_gram1154_run0_eq

def box27686_29_gram1154 : Tree 12 := .close 10 0x91749783917397809830807387a187a3a3717031
private theorem box27686_29_gram1154_checked : box27686_29_gram1154.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1153_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1154_run (by decide +kernel)

private def box27686_29_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1153_right.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031))).map Grid.toRows)
private def box27686_29_gram1155_run0 : Option (Grid 12) := box27686_29_gram1155_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1155_run0_eq : (box27686_29_gram1153_right.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031)) = box27686_29_gram1155_run0 := by decide +kernel

private theorem box27686_29_gram1155_run : box27686_29_gram1153_right.bind (run row27686Orientation.signs 9 0x9174978391809830807387a187a3a3717031) = box27686_29_gram1155_run0 :=
  box27686_29_gram1155_run0_eq

def box27686_29_gram1155 : Tree 12 := .close 9 0x9174978391809830807387a187a3a3717031
private theorem box27686_29_gram1155_checked : box27686_29_gram1155.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1153_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1155_run (by decide +kernel)

def box27686_29_gram1153 : Tree 12 := .split 0 0x0 3 7 (33128308897353) box27686_29_gram1154 box27686_29_gram1155
private theorem box27686_29_gram1153_checked : box27686_29_gram1153.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1152_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1153_run box27686_29_gram1153_left_eq box27686_29_gram1153_right_eq box27686_29_gram1154_checked box27686_29_gram1155_checked

private def box27686_29_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1152_right.bind (run row27686Orientation.signs 21 0x91749783917397a187a1a9818190918098109174a9839783984084a7807387a187a3a4718471a3717031))).map Grid.toRows)
private def box27686_29_gram1156_run0 : Option (Grid 12) := box27686_29_gram1156_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1156_run0_eq : (box27686_29_gram1152_right.bind (run row27686Orientation.signs 21 0x91749783917397a187a1a9818190918098109174a9839783984084a7807387a187a3a4718471a3717031)) = box27686_29_gram1156_run0 := by decide +kernel

private theorem box27686_29_gram1156_run : box27686_29_gram1152_right.bind (run row27686Orientation.signs 21 0x91749783917397a187a1a9818190918098109174a9839783984084a7807387a187a3a4718471a3717031) = box27686_29_gram1156_run0 :=
  box27686_29_gram1156_run0_eq

def box27686_29_gram1156 : Tree 12 := .close 21 0x91749783917397a187a1a9818190918098109174a9839783984084a7807387a187a3a4718471a3717031
private theorem box27686_29_gram1156_checked : box27686_29_gram1156.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1152_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1156_run (by decide +kernel)

def box27686_29_gram1152 : Tree 12 := .split 0 0x0 1 7 (-95511602917857) box27686_29_gram1153 box27686_29_gram1156
private theorem box27686_29_gram1152_checked : box27686_29_gram1152.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1144_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1152_run box27686_29_gram1152_left_eq box27686_29_gram1152_right_eq box27686_29_gram1153_checked box27686_29_gram1156_checked

def box27686_29_gram1144 : Tree 12 := .split 0 0x0 1 10 (51827411798673) box27686_29_gram1145 box27686_29_gram1152
private theorem box27686_29_gram1144_checked : box27686_29_gram1144.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1143_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1144_run box27686_29_gram1144_left_eq box27686_29_gram1144_right_eq box27686_29_gram1145_checked box27686_29_gram1152_checked

private theorem box27686_29_gram1157_run : box27686_29_gram1143_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1143_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1143_right

private def box27686_29_gram1157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1143_right 0 0 1 10 (51827411798673) false).map Grid.toRows)
private def box27686_29_gram1157_left : Option (Grid 12) := box27686_29_gram1157_leftRows.map Grid.ofRows
private theorem box27686_29_gram1157_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1143_right 0 0 1 10 (51827411798673) false = box27686_29_gram1157_left := by decide +kernel

private def box27686_29_gram1157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1143_right 0 0 1 10 (51827411798673) true).map Grid.toRows)
private def box27686_29_gram1157_right : Option (Grid 12) := box27686_29_gram1157_rightRows.map Grid.ofRows
private theorem box27686_29_gram1157_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1143_right 0 0 1 10 (51827411798673) true = box27686_29_gram1157_right := by decide +kernel

private def box27686_29_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1157_left.bind (run row27686Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box27686_29_gram1158_run0 : Option (Grid 12) := box27686_29_gram1158_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1158_run0_eq : (box27686_29_gram1157_left.bind (run row27686Orientation.signs 1 0x54a1)) = box27686_29_gram1158_run0 := by decide +kernel

private theorem box27686_29_gram1158_run : box27686_29_gram1157_left.bind (run row27686Orientation.signs 1 0x54a1) = box27686_29_gram1158_run0 :=
  box27686_29_gram1158_run0_eq

private def box27686_29_gram1158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1158_run0 0 0 1 7 (-95511602917857) false).map Grid.toRows)
private def box27686_29_gram1158_left : Option (Grid 12) := box27686_29_gram1158_leftRows.map Grid.ofRows
private theorem box27686_29_gram1158_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1158_run0 0 0 1 7 (-95511602917857) false = box27686_29_gram1158_left := by decide +kernel

private def box27686_29_gram1158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1158_run0 0 0 1 7 (-95511602917857) true).map Grid.toRows)
private def box27686_29_gram1158_right : Option (Grid 12) := box27686_29_gram1158_rightRows.map Grid.ofRows
private theorem box27686_29_gram1158_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1158_run0 0 0 1 7 (-95511602917857) true = box27686_29_gram1158_right := by decide +kernel

private def box27686_29_gram1159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1158_left.bind (run row27686Orientation.signs 13 0xa251923021306320321060722130765375a1a471847132717031))).map Grid.toRows)
private def box27686_29_gram1159_run0 : Option (Grid 12) := box27686_29_gram1159_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1159_run0_eq : (box27686_29_gram1158_left.bind (run row27686Orientation.signs 13 0xa251923021306320321060722130765375a1a471847132717031)) = box27686_29_gram1159_run0 := by decide +kernel

private theorem box27686_29_gram1159_run : box27686_29_gram1158_left.bind (run row27686Orientation.signs 13 0xa251923021306320321060722130765375a1a471847132717031) = box27686_29_gram1159_run0 :=
  box27686_29_gram1159_run0_eq

private def box27686_29_gram1159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1159_run0 0 0 3 7 (56621790610040) false).map Grid.toRows)
private def box27686_29_gram1159_left : Option (Grid 12) := box27686_29_gram1159_leftRows.map Grid.ofRows
private theorem box27686_29_gram1159_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1159_run0 0 0 3 7 (56621790610040) false = box27686_29_gram1159_left := by decide +kernel

private def box27686_29_gram1159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1159_run0 0 0 3 7 (56621790610040) true).map Grid.toRows)
private def box27686_29_gram1159_right : Option (Grid 12) := box27686_29_gram1159_rightRows.map Grid.ofRows
private theorem box27686_29_gram1159_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1159_run0 0 0 3 7 (56621790610040) true = box27686_29_gram1159_right := by decide +kernel

private def box27686_29_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1159_left.bind (run row27686Orientation.signs 19 0x7563637063756073756376536375756363757563637063757563765363706375607276537031))).map Grid.toRows)
private def box27686_29_gram1160_run0 : Option (Grid 12) := box27686_29_gram1160_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1160_run0_eq : (box27686_29_gram1159_left.bind (run row27686Orientation.signs 19 0x7563637063756073756376536375756363757563637063757563765363706375607276537031)) = box27686_29_gram1160_run0 := by decide +kernel

private theorem box27686_29_gram1160_run : box27686_29_gram1159_left.bind (run row27686Orientation.signs 19 0x7563637063756073756376536375756363757563637063757563765363706375607276537031) = box27686_29_gram1160_run0 :=
  box27686_29_gram1160_run0_eq

private def box27686_29_gram1160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1160_run0 0 0 1 10 (40577268231256) false).map Grid.toRows)
private def box27686_29_gram1160_left : Option (Grid 12) := box27686_29_gram1160_leftRows.map Grid.ofRows
private theorem box27686_29_gram1160_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1160_run0 0 0 1 10 (40577268231256) false = box27686_29_gram1160_left := by decide +kernel

private def box27686_29_gram1160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1160_run0 0 0 1 10 (40577268231256) true).map Grid.toRows)
private def box27686_29_gram1160_right : Option (Grid 12) := box27686_29_gram1160_rightRows.map Grid.ofRows
private theorem box27686_29_gram1160_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1160_run0 0 0 1 10 (40577268231256) true = box27686_29_gram1160_right := by decide +kernel

private def box27686_29_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1160_left.bind (run row27686Orientation.signs 23 0x908484938073986387a186a184a14371a651437687a584a564a5a675647563756173765385a175a154a1a4715471))).map Grid.toRows)
private def box27686_29_gram1161_run0 : Option (Grid 12) := box27686_29_gram1161_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1161_run0_eq : (box27686_29_gram1160_left.bind (run row27686Orientation.signs 23 0x908484938073986387a186a184a14371a651437687a584a564a5a675647563756173765385a175a154a1a4715471)) = box27686_29_gram1161_run0 := by decide +kernel

private theorem box27686_29_gram1161_run : box27686_29_gram1160_left.bind (run row27686Orientation.signs 23 0x908484938073986387a186a184a14371a651437687a584a564a5a675647563756173765385a175a154a1a4715471) = box27686_29_gram1161_run0 :=
  box27686_29_gram1161_run0_eq

def box27686_29_gram1161 : Tree 12 := .close 23 0x908484938073986387a186a184a14371a651437687a584a564a5a675647563756173765385a175a154a1a4715471
private theorem box27686_29_gram1161_checked : box27686_29_gram1161.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1160_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1161_run (by decide +kernel)

private def box27686_29_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1160_right.bind (run row27686Orientation.signs 8 0x87418490984084a7807387a187a3a371))).map Grid.toRows)
private def box27686_29_gram1162_run0 : Option (Grid 12) := box27686_29_gram1162_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1162_run0_eq : (box27686_29_gram1160_right.bind (run row27686Orientation.signs 8 0x87418490984084a7807387a187a3a371)) = box27686_29_gram1162_run0 := by decide +kernel

private theorem box27686_29_gram1162_run : box27686_29_gram1160_right.bind (run row27686Orientation.signs 8 0x87418490984084a7807387a187a3a371) = box27686_29_gram1162_run0 :=
  box27686_29_gram1162_run0_eq

def box27686_29_gram1162 : Tree 12 := .close 8 0x87418490984084a7807387a187a3a371
private theorem box27686_29_gram1162_checked : box27686_29_gram1162.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1160_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1162_run (by decide +kernel)

def box27686_29_gram1160 : Tree 12 := .split 19 0x7563637063756073756376536375756363757563637063757563765363706375607276537031 1 10 (40577268231256) box27686_29_gram1161 box27686_29_gram1162
private theorem box27686_29_gram1160_checked : box27686_29_gram1160.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1159_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1160_run box27686_29_gram1160_left_eq box27686_29_gram1160_right_eq box27686_29_gram1161_checked box27686_29_gram1162_checked

private def box27686_29_gram1163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1159_right.bind (run row27686Orientation.signs 32 0x9541a3655471a651923121306320321061a5a675617360737563a27121306320321063758273607375637653213063206375607375636320321063756073756376532130632032106375607375632130632032106375607375637653a3216370823021306320321063759573917376536072437132717031))).map Grid.toRows)
private def box27686_29_gram1163_run0 : Option (Grid 12) := box27686_29_gram1163_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1163_run0_eq : (box27686_29_gram1159_right.bind (run row27686Orientation.signs 32 0x9541a3655471a651923121306320321061a5a675617360737563a27121306320321063758273607375637653213063206375607375636320321063756073756376532130632032106375607375632130632032106375607375637653a3216370823021306320321063759573917376536072437132717031)) = box27686_29_gram1163_run0 := by decide +kernel

private def box27686_29_gram1163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1163_run0.bind (run row27686Orientation.signs 28 0x9541a3655471a651923121306320321061a5a675617360737563a27121306320321063758273607375637653213063206375607375636320))).map Grid.toRows)
private def box27686_29_gram1163_run32 : Option (Grid 12) := box27686_29_gram1163_run32Rows.map Grid.ofRows
private theorem box27686_29_gram1163_run32_eq : (box27686_29_gram1163_run0.bind (run row27686Orientation.signs 28 0x9541a3655471a651923121306320321061a5a675617360737563a27121306320321063758273607375637653213063206375607375636320)) = box27686_29_gram1163_run32 := by decide +kernel

private theorem box27686_29_gram1163_run : box27686_29_gram1159_right.bind (run row27686Orientation.signs 60 0x9541a3655471a651923121306320321061a5a675617360737563a27121306320321063758273607375637653213063206375607375636320321063756073756376532130632032106375607375632130632032106375607375637653a3216370823021306320321063759573917376536072437132717031) = box27686_29_gram1163_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x9541a3655471a651923121306320321061a5a675617360737563a27121306320321063758273607375637653213063206375607375636320321063756073756376532130632032106375607375632130632032106375607375637653a3216370823021306320321063759573917376536072437132717031 box27686_29_gram1163_run0_eq (box27686_29_gram1163_run32_eq)

private def box27686_29_gram1163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1163_run32 0 0 1 10 (40577268231256) false).map Grid.toRows)
private def box27686_29_gram1163_left : Option (Grid 12) := box27686_29_gram1163_leftRows.map Grid.ofRows
private theorem box27686_29_gram1163_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1163_run32 0 0 1 10 (40577268231256) false = box27686_29_gram1163_left := by decide +kernel

private def box27686_29_gram1163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1163_run32 0 0 1 10 (40577268231256) true).map Grid.toRows)
private def box27686_29_gram1163_right : Option (Grid 12) := box27686_29_gram1163_rightRows.map Grid.ofRows
private theorem box27686_29_gram1163_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1163_run32 0 0 1 10 (40577268231256) true = box27686_29_gram1163_right := by decide +kernel

private def box27686_29_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1163_left.bind (run row27686Orientation.signs 20 0x913090a891a4a0949174a9839783a083807387a2a072985285a182a152a1a471a371a271a251a941))).map Grid.toRows)
private def box27686_29_gram1164_run0 : Option (Grid 12) := box27686_29_gram1164_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1164_run0_eq : (box27686_29_gram1163_left.bind (run row27686Orientation.signs 20 0x913090a891a4a0949174a9839783a083807387a2a072985285a182a152a1a471a371a271a251a941)) = box27686_29_gram1164_run0 := by decide +kernel

private theorem box27686_29_gram1164_run : box27686_29_gram1163_left.bind (run row27686Orientation.signs 20 0x913090a891a4a0949174a9839783a083807387a2a072985285a182a152a1a471a371a271a251a941) = box27686_29_gram1164_run0 :=
  box27686_29_gram1164_run0_eq

def box27686_29_gram1164 : Tree 12 := .close 20 0x913090a891a4a0949174a9839783a083807387a2a072985285a182a152a1a471a371a271a251a941
private theorem box27686_29_gram1164_checked : box27686_29_gram1164.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1163_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1164_run (by decide +kernel)

private def box27686_29_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1163_right.bind (run row27686Orientation.signs 19 0x80948493807387a184a184a0983084a5a083a073807385a2873285a182a152a1a471a371a251))).map Grid.toRows)
private def box27686_29_gram1165_run0 : Option (Grid 12) := box27686_29_gram1165_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1165_run0_eq : (box27686_29_gram1163_right.bind (run row27686Orientation.signs 19 0x80948493807387a184a184a0983084a5a083a073807385a2873285a182a152a1a471a371a251)) = box27686_29_gram1165_run0 := by decide +kernel

private theorem box27686_29_gram1165_run : box27686_29_gram1163_right.bind (run row27686Orientation.signs 19 0x80948493807387a184a184a0983084a5a083a073807385a2873285a182a152a1a471a371a251) = box27686_29_gram1165_run0 :=
  box27686_29_gram1165_run0_eq

def box27686_29_gram1165 : Tree 12 := .close 19 0x80948493807387a184a184a0983084a5a083a073807385a2873285a182a152a1a471a371a251
private theorem box27686_29_gram1165_checked : box27686_29_gram1165.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1163_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1165_run (by decide +kernel)

def box27686_29_gram1163 : Tree 12 := .split 60 0x9541a3655471a651923121306320321061a5a675617360737563a27121306320321063758273607375637653213063206375607375636320321063756073756376532130632032106375607375632130632032106375607375637653a3216370823021306320321063759573917376536072437132717031 1 10 (40577268231256) box27686_29_gram1164 box27686_29_gram1165
private theorem box27686_29_gram1163_checked : box27686_29_gram1163.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1159_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1163_run box27686_29_gram1163_left_eq box27686_29_gram1163_right_eq box27686_29_gram1164_checked box27686_29_gram1165_checked

def box27686_29_gram1159 : Tree 12 := .split 13 0xa251923021306320321060722130765375a1a471847132717031 3 7 (56621790610040) box27686_29_gram1160 box27686_29_gram1163
private theorem box27686_29_gram1159_checked : box27686_29_gram1159.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1158_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1159_run box27686_29_gram1159_left_eq box27686_29_gram1159_right_eq box27686_29_gram1160_checked box27686_29_gram1163_checked

private def box27686_29_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1158_right.bind (run row27686Orientation.signs 2 0xa4718471))).map Grid.toRows)
private def box27686_29_gram1166_run0 : Option (Grid 12) := box27686_29_gram1166_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1166_run0_eq : (box27686_29_gram1158_right.bind (run row27686Orientation.signs 2 0xa4718471)) = box27686_29_gram1166_run0 := by decide +kernel

private theorem box27686_29_gram1166_run : box27686_29_gram1158_right.bind (run row27686Orientation.signs 2 0xa4718471) = box27686_29_gram1166_run0 :=
  box27686_29_gram1166_run0_eq

private def box27686_29_gram1166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1166_run0 0 0 3 7 (56621790610040) false).map Grid.toRows)
private def box27686_29_gram1166_left : Option (Grid 12) := box27686_29_gram1166_leftRows.map Grid.ofRows
private theorem box27686_29_gram1166_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1166_run0 0 0 3 7 (56621790610040) false = box27686_29_gram1166_left := by decide +kernel

private def box27686_29_gram1166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1166_run0 0 0 3 7 (56621790610040) true).map Grid.toRows)
private def box27686_29_gram1166_right : Option (Grid 12) := box27686_29_gram1166_rightRows.map Grid.ofRows
private theorem box27686_29_gram1166_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1166_run0 0 0 3 7 (56621790610040) true = box27686_29_gram1166_right := by decide +kernel

private def box27686_29_gram1167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1166_left.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_29_gram1167_run0 : Option (Grid 12) := box27686_29_gram1167_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1167_run0_eq : (box27686_29_gram1166_left.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a187a3a3717031)) = box27686_29_gram1167_run0 := by decide +kernel

private theorem box27686_29_gram1167_run : box27686_29_gram1166_left.bind (run row27686Orientation.signs 9 0x81748490984084a7807387a187a3a3717031) = box27686_29_gram1167_run0 :=
  box27686_29_gram1167_run0_eq

def box27686_29_gram1167 : Tree 12 := .close 9 0x81748490984084a7807387a187a3a3717031
private theorem box27686_29_gram1167_checked : box27686_29_gram1167.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1166_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1167_run (by decide +kernel)

private def box27686_29_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1166_right.bind (run row27686Orientation.signs 10 0x87418490983084a78173807387a187a3a3717031))).map Grid.toRows)
private def box27686_29_gram1168_run0 : Option (Grid 12) := box27686_29_gram1168_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1168_run0_eq : (box27686_29_gram1166_right.bind (run row27686Orientation.signs 10 0x87418490983084a78173807387a187a3a3717031)) = box27686_29_gram1168_run0 := by decide +kernel

private theorem box27686_29_gram1168_run : box27686_29_gram1166_right.bind (run row27686Orientation.signs 10 0x87418490983084a78173807387a187a3a3717031) = box27686_29_gram1168_run0 :=
  box27686_29_gram1168_run0_eq

def box27686_29_gram1168 : Tree 12 := .close 10 0x87418490983084a78173807387a187a3a3717031
private theorem box27686_29_gram1168_checked : box27686_29_gram1168.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1166_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1168_run (by decide +kernel)

def box27686_29_gram1166 : Tree 12 := .split 2 0xa4718471 3 7 (56621790610040) box27686_29_gram1167 box27686_29_gram1168
private theorem box27686_29_gram1166_checked : box27686_29_gram1166.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1158_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1166_run box27686_29_gram1166_left_eq box27686_29_gram1166_right_eq box27686_29_gram1167_checked box27686_29_gram1168_checked

def box27686_29_gram1158 : Tree 12 := .split 1 0x54a1 1 7 (-95511602917857) box27686_29_gram1159 box27686_29_gram1166
private theorem box27686_29_gram1158_checked : box27686_29_gram1158.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1157_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1158_run box27686_29_gram1158_left_eq box27686_29_gram1158_right_eq box27686_29_gram1159_checked box27686_29_gram1166_checked

private theorem box27686_29_gram1169_run : box27686_29_gram1157_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram1157_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram1157_right

private def box27686_29_gram1169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1157_right 0 0 1 7 (-95511602917857) false).map Grid.toRows)
private def box27686_29_gram1169_left : Option (Grid 12) := box27686_29_gram1169_leftRows.map Grid.ofRows
private theorem box27686_29_gram1169_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1157_right 0 0 1 7 (-95511602917857) false = box27686_29_gram1169_left := by decide +kernel

private def box27686_29_gram1169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1157_right 0 0 1 7 (-95511602917857) true).map Grid.toRows)
private def box27686_29_gram1169_right : Option (Grid 12) := box27686_29_gram1169_rightRows.map Grid.ofRows
private theorem box27686_29_gram1169_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1157_right 0 0 1 7 (-95511602917857) true = box27686_29_gram1169_right := by decide +kernel

private def box27686_29_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1169_left.bind (run row27686Orientation.signs 4 0x3210213032103271))).map Grid.toRows)
private def box27686_29_gram1170_run0 : Option (Grid 12) := box27686_29_gram1170_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1170_run0_eq : (box27686_29_gram1169_left.bind (run row27686Orientation.signs 4 0x3210213032103271)) = box27686_29_gram1170_run0 := by decide +kernel

private theorem box27686_29_gram1170_run : box27686_29_gram1169_left.bind (run row27686Orientation.signs 4 0x3210213032103271) = box27686_29_gram1170_run0 :=
  box27686_29_gram1170_run0_eq

private def box27686_29_gram1170_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1170_run0 0 0 3 7 (56621790610040) false).map Grid.toRows)
private def box27686_29_gram1170_left : Option (Grid 12) := box27686_29_gram1170_leftRows.map Grid.ofRows
private theorem box27686_29_gram1170_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1170_run0 0 0 3 7 (56621790610040) false = box27686_29_gram1170_left := by decide +kernel

private def box27686_29_gram1170_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1170_run0 0 0 3 7 (56621790610040) true).map Grid.toRows)
private def box27686_29_gram1170_right : Option (Grid 12) := box27686_29_gram1170_rightRows.map Grid.ofRows
private theorem box27686_29_gram1170_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1170_run0 0 0 3 7 (56621790610040) true = box27686_29_gram1170_right := by decide +kernel

private def box27686_29_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1170_left.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_29_gram1171_run0 : Option (Grid 12) := box27686_29_gram1171_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1171_run0_eq : (box27686_29_gram1170_left.bind (run row27686Orientation.signs 1 0x7031)) = box27686_29_gram1171_run0 := by decide +kernel

private theorem box27686_29_gram1171_run : box27686_29_gram1170_left.bind (run row27686Orientation.signs 1 0x7031) = box27686_29_gram1171_run0 :=
  box27686_29_gram1171_run0_eq

private def box27686_29_gram1171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1171_run0 0 0 1 10 (63077555366089) false).map Grid.toRows)
private def box27686_29_gram1171_left : Option (Grid 12) := box27686_29_gram1171_leftRows.map Grid.ofRows
private theorem box27686_29_gram1171_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1171_run0 0 0 1 10 (63077555366089) false = box27686_29_gram1171_left := by decide +kernel

private def box27686_29_gram1171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1171_run0 0 0 1 10 (63077555366089) true).map Grid.toRows)
private def box27686_29_gram1171_right : Option (Grid 12) := box27686_29_gram1171_rightRows.map Grid.ofRows
private theorem box27686_29_gram1171_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1171_run0 0 0 1 10 (63077555366089) true = box27686_29_gram1171_right := by decide +kernel

private def box27686_29_gram1172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1171_left.bind (run row27686Orientation.signs 11 0x87418490984084a78493807387a1437187a3a471a371))).map Grid.toRows)
private def box27686_29_gram1172_run0 : Option (Grid 12) := box27686_29_gram1172_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1172_run0_eq : (box27686_29_gram1171_left.bind (run row27686Orientation.signs 11 0x87418490984084a78493807387a1437187a3a471a371)) = box27686_29_gram1172_run0 := by decide +kernel

private theorem box27686_29_gram1172_run : box27686_29_gram1171_left.bind (run row27686Orientation.signs 11 0x87418490984084a78493807387a1437187a3a471a371) = box27686_29_gram1172_run0 :=
  box27686_29_gram1172_run0_eq

def box27686_29_gram1172 : Tree 12 := .close 11 0x87418490984084a78493807387a1437187a3a471a371
private theorem box27686_29_gram1172_checked : box27686_29_gram1172.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1171_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1172_run (by decide +kernel)

private def box27686_29_gram1173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1171_right.bind (run row27686Orientation.signs 11 0x87418490984084a78493807387a1437187a3a471a371))).map Grid.toRows)
private def box27686_29_gram1173_run0 : Option (Grid 12) := box27686_29_gram1173_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1173_run0_eq : (box27686_29_gram1171_right.bind (run row27686Orientation.signs 11 0x87418490984084a78493807387a1437187a3a471a371)) = box27686_29_gram1173_run0 := by decide +kernel

private theorem box27686_29_gram1173_run : box27686_29_gram1171_right.bind (run row27686Orientation.signs 11 0x87418490984084a78493807387a1437187a3a471a371) = box27686_29_gram1173_run0 :=
  box27686_29_gram1173_run0_eq

def box27686_29_gram1173 : Tree 12 := .close 11 0x87418490984084a78493807387a1437187a3a471a371
private theorem box27686_29_gram1173_checked : box27686_29_gram1173.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1171_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1173_run (by decide +kernel)

def box27686_29_gram1171 : Tree 12 := .split 1 0x7031 1 10 (63077555366089) box27686_29_gram1172 box27686_29_gram1173
private theorem box27686_29_gram1171_checked : box27686_29_gram1171.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1170_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1171_run box27686_29_gram1171_left_eq box27686_29_gram1171_right_eq box27686_29_gram1172_checked box27686_29_gram1173_checked

private def box27686_29_gram1174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1170_right.bind (run row27686Orientation.signs 9 0xa32121303210a27391732173a37132717031))).map Grid.toRows)
private def box27686_29_gram1174_run0 : Option (Grid 12) := box27686_29_gram1174_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1174_run0_eq : (box27686_29_gram1170_right.bind (run row27686Orientation.signs 9 0xa32121303210a27391732173a37132717031)) = box27686_29_gram1174_run0 := by decide +kernel

private theorem box27686_29_gram1174_run : box27686_29_gram1170_right.bind (run row27686Orientation.signs 9 0xa32121303210a27391732173a37132717031) = box27686_29_gram1174_run0 :=
  box27686_29_gram1174_run0_eq

private def box27686_29_gram1174_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1174_run0 0 0 1 10 (63077555366089) false).map Grid.toRows)
private def box27686_29_gram1174_left : Option (Grid 12) := box27686_29_gram1174_leftRows.map Grid.ofRows
private theorem box27686_29_gram1174_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1174_run0 0 0 1 10 (63077555366089) false = box27686_29_gram1174_left := by decide +kernel

private def box27686_29_gram1174_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1174_run0 0 0 1 10 (63077555366089) true).map Grid.toRows)
private def box27686_29_gram1174_right : Option (Grid 12) := box27686_29_gram1174_rightRows.map Grid.ofRows
private theorem box27686_29_gram1174_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1174_run0 0 0 1 10 (63077555366089) true = box27686_29_gram1174_right := by decide +kernel

private def box27686_29_gram1175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1174_left.bind (run row27686Orientation.signs 8 0x8741849098308173807387a187a3a371))).map Grid.toRows)
private def box27686_29_gram1175_run0 : Option (Grid 12) := box27686_29_gram1175_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1175_run0_eq : (box27686_29_gram1174_left.bind (run row27686Orientation.signs 8 0x8741849098308173807387a187a3a371)) = box27686_29_gram1175_run0 := by decide +kernel

private theorem box27686_29_gram1175_run : box27686_29_gram1174_left.bind (run row27686Orientation.signs 8 0x8741849098308173807387a187a3a371) = box27686_29_gram1175_run0 :=
  box27686_29_gram1175_run0_eq

def box27686_29_gram1175 : Tree 12 := .close 8 0x8741849098308173807387a187a3a371
private theorem box27686_29_gram1175_checked : box27686_29_gram1175.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1174_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1175_run (by decide +kernel)

private def box27686_29_gram1176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1174_right.bind (run row27686Orientation.signs 24 0x931090a89174a9839783807387a1984084a787a38493a083a073a34140319830807343714351a94187a354a1a471a371))).map Grid.toRows)
private def box27686_29_gram1176_run0 : Option (Grid 12) := box27686_29_gram1176_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1176_run0_eq : (box27686_29_gram1174_right.bind (run row27686Orientation.signs 24 0x931090a89174a9839783807387a1984084a787a38493a083a073a34140319830807343714351a94187a354a1a471a371)) = box27686_29_gram1176_run0 := by decide +kernel

private theorem box27686_29_gram1176_run : box27686_29_gram1174_right.bind (run row27686Orientation.signs 24 0x931090a89174a9839783807387a1984084a787a38493a083a073a34140319830807343714351a94187a354a1a471a371) = box27686_29_gram1176_run0 :=
  box27686_29_gram1176_run0_eq

def box27686_29_gram1176 : Tree 12 := .close 24 0x931090a89174a9839783807387a1984084a787a38493a083a073a34140319830807343714351a94187a354a1a471a371
private theorem box27686_29_gram1176_checked : box27686_29_gram1176.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1174_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1176_run (by decide +kernel)

def box27686_29_gram1174 : Tree 12 := .split 9 0xa32121303210a27391732173a37132717031 1 10 (63077555366089) box27686_29_gram1175 box27686_29_gram1176
private theorem box27686_29_gram1174_checked : box27686_29_gram1174.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1170_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1174_run box27686_29_gram1174_left_eq box27686_29_gram1174_right_eq box27686_29_gram1175_checked box27686_29_gram1176_checked

def box27686_29_gram1170 : Tree 12 := .split 4 0x3210213032103271 3 7 (56621790610040) box27686_29_gram1171 box27686_29_gram1174
private theorem box27686_29_gram1170_checked : box27686_29_gram1170.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1169_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1170_run box27686_29_gram1170_left_eq box27686_29_gram1170_right_eq box27686_29_gram1171_checked box27686_29_gram1174_checked

private def box27686_29_gram1177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1169_right.bind (run row27686Orientation.signs 2 0xa4718471))).map Grid.toRows)
private def box27686_29_gram1177_run0 : Option (Grid 12) := box27686_29_gram1177_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1177_run0_eq : (box27686_29_gram1169_right.bind (run row27686Orientation.signs 2 0xa4718471)) = box27686_29_gram1177_run0 := by decide +kernel

private theorem box27686_29_gram1177_run : box27686_29_gram1169_right.bind (run row27686Orientation.signs 2 0xa4718471) = box27686_29_gram1177_run0 :=
  box27686_29_gram1177_run0_eq

private def box27686_29_gram1177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1177_run0 0 0 3 7 (56621790610040) false).map Grid.toRows)
private def box27686_29_gram1177_left : Option (Grid 12) := box27686_29_gram1177_leftRows.map Grid.ofRows
private theorem box27686_29_gram1177_left_eq : splitChild? row27686Orientation.signs box27686_29_gram1177_run0 0 0 3 7 (56621790610040) false = box27686_29_gram1177_left := by decide +kernel

private def box27686_29_gram1177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram1177_run0 0 0 3 7 (56621790610040) true).map Grid.toRows)
private def box27686_29_gram1177_right : Option (Grid 12) := box27686_29_gram1177_rightRows.map Grid.ofRows
private theorem box27686_29_gram1177_right_eq : splitChild? row27686Orientation.signs box27686_29_gram1177_run0 0 0 3 7 (56621790610040) true = box27686_29_gram1177_right := by decide +kernel

private def box27686_29_gram1178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1177_left.bind (run row27686Orientation.signs 18 0x81a781a47194a18481749783a4818471874184909180983084a7807387a187a3a3717031))).map Grid.toRows)
private def box27686_29_gram1178_run0 : Option (Grid 12) := box27686_29_gram1178_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1178_run0_eq : (box27686_29_gram1177_left.bind (run row27686Orientation.signs 18 0x81a781a47194a18481749783a4818471874184909180983084a7807387a187a3a3717031)) = box27686_29_gram1178_run0 := by decide +kernel

private theorem box27686_29_gram1178_run : box27686_29_gram1177_left.bind (run row27686Orientation.signs 18 0x81a781a47194a18481749783a4818471874184909180983084a7807387a187a3a3717031) = box27686_29_gram1178_run0 :=
  box27686_29_gram1178_run0_eq

def box27686_29_gram1178 : Tree 12 := .close 18 0x81a781a47194a18481749783a4818471874184909180983084a7807387a187a3a3717031
private theorem box27686_29_gram1178_checked : box27686_29_gram1178.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1177_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1178_run (by decide +kernel)

private def box27686_29_gram1179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram1177_right.bind (run row27686Orientation.signs 12 0x8174817387a18490983084a78173807387a187a3a3717031))).map Grid.toRows)
private def box27686_29_gram1179_run0 : Option (Grid 12) := box27686_29_gram1179_run0Rows.map Grid.ofRows
private theorem box27686_29_gram1179_run0_eq : (box27686_29_gram1177_right.bind (run row27686Orientation.signs 12 0x8174817387a18490983084a78173807387a187a3a3717031)) = box27686_29_gram1179_run0 := by decide +kernel

private theorem box27686_29_gram1179_run : box27686_29_gram1177_right.bind (run row27686Orientation.signs 12 0x8174817387a18490983084a78173807387a187a3a3717031) = box27686_29_gram1179_run0 :=
  box27686_29_gram1179_run0_eq

def box27686_29_gram1179 : Tree 12 := .close 12 0x8174817387a18490983084a78173807387a187a3a3717031
private theorem box27686_29_gram1179_checked : box27686_29_gram1179.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1177_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram1179_run (by decide +kernel)

def box27686_29_gram1177 : Tree 12 := .split 2 0xa4718471 3 7 (56621790610040) box27686_29_gram1178 box27686_29_gram1179
private theorem box27686_29_gram1177_checked : box27686_29_gram1177.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1169_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1177_run box27686_29_gram1177_left_eq box27686_29_gram1177_right_eq box27686_29_gram1178_checked box27686_29_gram1179_checked

def box27686_29_gram1169 : Tree 12 := .split 0 0x0 1 7 (-95511602917857) box27686_29_gram1170 box27686_29_gram1177
private theorem box27686_29_gram1169_checked : box27686_29_gram1169.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1157_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1169_run box27686_29_gram1169_left_eq box27686_29_gram1169_right_eq box27686_29_gram1170_checked box27686_29_gram1177_checked

def box27686_29_gram1157 : Tree 12 := .split 0 0x0 1 10 (51827411798673) box27686_29_gram1158 box27686_29_gram1169
private theorem box27686_29_gram1157_checked : box27686_29_gram1157.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1143_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1157_run box27686_29_gram1157_left_eq box27686_29_gram1157_right_eq box27686_29_gram1158_checked box27686_29_gram1169_checked

def box27686_29_gram1143 : Tree 12 := .split 0 0x0 3 7 (44875049753697) box27686_29_gram1144 box27686_29_gram1157
theorem box27686_29_gram1143_checked : box27686_29_gram1143.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram1142_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram1143_run box27686_29_gram1143_left_eq box27686_29_gram1143_right_eq box27686_29_gram1144_checked box27686_29_gram1157_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
