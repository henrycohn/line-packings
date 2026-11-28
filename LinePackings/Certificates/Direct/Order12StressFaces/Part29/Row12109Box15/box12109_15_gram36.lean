module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box15.Bounds

/-! # Gram checks for row 12109 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12109_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram0_right.bind (run row12109Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12109_15_gram36_run0 : Option (Grid 12) := box12109_15_gram36_run0Rows.map Grid.ofRows
private theorem box12109_15_gram36_run0_eq : (box12109_15_gram0_right.bind (run row12109Orientation.signs 1 0x4285)) = box12109_15_gram36_run0 := by decide +kernel

private theorem box12109_15_gram36_run : box12109_15_gram0_right.bind (run row12109Orientation.signs 1 0x4285) = box12109_15_gram36_run0 :=
  box12109_15_gram36_run0_eq

private def box12109_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram36_run0 0 0 2 3 (93259581761167) false).map Grid.toRows)
private def box12109_15_gram36_left : Option (Grid 12) := box12109_15_gram36_leftRows.map Grid.ofRows
private theorem box12109_15_gram36_left_eq : splitChild? row12109Orientation.signs box12109_15_gram36_run0 0 0 2 3 (93259581761167) false = box12109_15_gram36_left := by decide +kernel

private def box12109_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram36_run0 0 0 2 3 (93259581761167) true).map Grid.toRows)
private def box12109_15_gram36_right : Option (Grid 12) := box12109_15_gram36_rightRows.map Grid.ofRows
private theorem box12109_15_gram36_right_eq : splitChild? row12109Orientation.signs box12109_15_gram36_run0 0 0 2 3 (93259581761167) true = box12109_15_gram36_right := by decide +kernel

private theorem box12109_15_gram37_run : box12109_15_gram36_left.bind (run row12109Orientation.signs 0 0x0) = box12109_15_gram36_left :=
  run_from_zero row12109Orientation.signs 0 box12109_15_gram36_left

private def box12109_15_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram36_left 0 0 2 8 (-74831993377562) false).map Grid.toRows)
private def box12109_15_gram37_left : Option (Grid 12) := box12109_15_gram37_leftRows.map Grid.ofRows
private theorem box12109_15_gram37_left_eq : splitChild? row12109Orientation.signs box12109_15_gram36_left 0 0 2 8 (-74831993377562) false = box12109_15_gram37_left := by decide +kernel

private def box12109_15_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram36_left 0 0 2 8 (-74831993377562) true).map Grid.toRows)
private def box12109_15_gram37_right : Option (Grid 12) := box12109_15_gram37_rightRows.map Grid.ofRows
private theorem box12109_15_gram37_right_eq : splitChild? row12109Orientation.signs box12109_15_gram36_left 0 0 2 8 (-74831993377562) true = box12109_15_gram37_right := by decide +kernel

private def box12109_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram37_left.bind (run row12109Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12109_15_gram38_run0 : Option (Grid 12) := box12109_15_gram38_run0Rows.map Grid.ofRows
private theorem box12109_15_gram38_run0_eq : (box12109_15_gram37_left.bind (run row12109Orientation.signs 1 0xa285)) = box12109_15_gram38_run0 := by decide +kernel

private theorem box12109_15_gram38_run : box12109_15_gram37_left.bind (run row12109Orientation.signs 1 0xa285) = box12109_15_gram38_run0 :=
  box12109_15_gram38_run0_eq

private def box12109_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram38_run0 0 0 2 3 (61567976857384) false).map Grid.toRows)
private def box12109_15_gram38_left : Option (Grid 12) := box12109_15_gram38_leftRows.map Grid.ofRows
private theorem box12109_15_gram38_left_eq : splitChild? row12109Orientation.signs box12109_15_gram38_run0 0 0 2 3 (61567976857384) false = box12109_15_gram38_left := by decide +kernel

private def box12109_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram38_run0 0 0 2 3 (61567976857384) true).map Grid.toRows)
private def box12109_15_gram38_right : Option (Grid 12) := box12109_15_gram38_rightRows.map Grid.ofRows
private theorem box12109_15_gram38_right_eq : splitChild? row12109Orientation.signs box12109_15_gram38_run0 0 0 2 3 (61567976857384) true = box12109_15_gram38_right := by decide +kernel

private def box12109_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram38_left.bind (run row12109Orientation.signs 2 0x7285a253))).map Grid.toRows)
private def box12109_15_gram39_run0 : Option (Grid 12) := box12109_15_gram39_run0Rows.map Grid.ofRows
private theorem box12109_15_gram39_run0_eq : (box12109_15_gram38_left.bind (run row12109Orientation.signs 2 0x7285a253)) = box12109_15_gram39_run0 := by decide +kernel

private theorem box12109_15_gram39_run : box12109_15_gram38_left.bind (run row12109Orientation.signs 2 0x7285a253) = box12109_15_gram39_run0 :=
  box12109_15_gram39_run0_eq

private def box12109_15_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram39_run0 0 0 2 8 (-97309804089542) false).map Grid.toRows)
private def box12109_15_gram39_left : Option (Grid 12) := box12109_15_gram39_leftRows.map Grid.ofRows
private theorem box12109_15_gram39_left_eq : splitChild? row12109Orientation.signs box12109_15_gram39_run0 0 0 2 8 (-97309804089542) false = box12109_15_gram39_left := by decide +kernel

private def box12109_15_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram39_run0 0 0 2 8 (-97309804089542) true).map Grid.toRows)
private def box12109_15_gram39_right : Option (Grid 12) := box12109_15_gram39_rightRows.map Grid.ofRows
private theorem box12109_15_gram39_right_eq : splitChild? row12109Orientation.signs box12109_15_gram39_run0 0 0 2 8 (-97309804089542) true = box12109_15_gram39_right := by decide +kernel

private def box12109_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram39_left.bind (run row12109Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12109_15_gram40_run0 : Option (Grid 12) := box12109_15_gram40_run0Rows.map Grid.ofRows
private theorem box12109_15_gram40_run0_eq : (box12109_15_gram39_left.bind (run row12109Orientation.signs 1 0x7285)) = box12109_15_gram40_run0 := by decide +kernel

private theorem box12109_15_gram40_run : box12109_15_gram39_left.bind (run row12109Orientation.signs 1 0x7285) = box12109_15_gram40_run0 :=
  box12109_15_gram40_run0_eq

private def box12109_15_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram40_run0 0 0 2 3 (45722174405493) false).map Grid.toRows)
private def box12109_15_gram40_left : Option (Grid 12) := box12109_15_gram40_leftRows.map Grid.ofRows
private theorem box12109_15_gram40_left_eq : splitChild? row12109Orientation.signs box12109_15_gram40_run0 0 0 2 3 (45722174405493) false = box12109_15_gram40_left := by decide +kernel

private def box12109_15_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram40_run0 0 0 2 3 (45722174405493) true).map Grid.toRows)
private def box12109_15_gram40_right : Option (Grid 12) := box12109_15_gram40_rightRows.map Grid.ofRows
private theorem box12109_15_gram40_right_eq : splitChild? row12109Orientation.signs box12109_15_gram40_run0 0 0 2 3 (45722174405493) true = box12109_15_gram40_right := by decide +kernel

private def box12109_15_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram40_left.bind (run row12109Orientation.signs 10 0xa387b285a285a832b8a7a387a2857283a8322130))).map Grid.toRows)
private def box12109_15_gram41_run0 : Option (Grid 12) := box12109_15_gram41_run0Rows.map Grid.ofRows
private theorem box12109_15_gram41_run0_eq : (box12109_15_gram40_left.bind (run row12109Orientation.signs 10 0xa387b285a285a832b8a7a387a2857283a8322130)) = box12109_15_gram41_run0 := by decide +kernel

private theorem box12109_15_gram41_run : box12109_15_gram40_left.bind (run row12109Orientation.signs 10 0xa387b285a285a832b8a7a387a2857283a8322130) = box12109_15_gram41_run0 :=
  box12109_15_gram41_run0_eq

private def box12109_15_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram41_run0 0 0 2 8 (-108548709445532) false).map Grid.toRows)
private def box12109_15_gram41_left : Option (Grid 12) := box12109_15_gram41_leftRows.map Grid.ofRows
private theorem box12109_15_gram41_left_eq : splitChild? row12109Orientation.signs box12109_15_gram41_run0 0 0 2 8 (-108548709445532) false = box12109_15_gram41_left := by decide +kernel

private def box12109_15_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram41_run0 0 0 2 8 (-108548709445532) true).map Grid.toRows)
private def box12109_15_gram41_right : Option (Grid 12) := box12109_15_gram41_rightRows.map Grid.ofRows
private theorem box12109_15_gram41_right_eq : splitChild? row12109Orientation.signs box12109_15_gram41_run0 0 0 2 8 (-108548709445532) true = box12109_15_gram41_right := by decide +kernel

private def box12109_15_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram41_left.bind (run row12109Orientation.signs 32 0xb286b2a386b28692b382b8a7a38792b6b296a285b9a4a874b2a3928374a2937292714271b4a784a7b3a7a38792b6a28591742174b2a374a2a832b43242714231b9a7b3a7a387a28543a2a982b372a832927142a7a3874287b285a2857283a832))).map Grid.toRows)
private def box12109_15_gram42_run0 : Option (Grid 12) := box12109_15_gram42_run0Rows.map Grid.ofRows
private theorem box12109_15_gram42_run0_eq : (box12109_15_gram41_left.bind (run row12109Orientation.signs 32 0xb286b2a386b28692b382b8a7a38792b6b296a285b9a4a874b2a3928374a2937292714271b4a784a7b3a7a38792b6a28591742174b2a374a2a832b43242714231b9a7b3a7a387a28543a2a982b372a832927142a7a3874287b285a2857283a832)) = box12109_15_gram42_run0 := by decide +kernel

private def box12109_15_gram42_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram42_run0.bind (run row12109Orientation.signs 16 0xb286b2a386b28692b382b8a7a38792b6b296a285b9a4a874b2a3928374a29372))).map Grid.toRows)
private def box12109_15_gram42_run32 : Option (Grid 12) := box12109_15_gram42_run32Rows.map Grid.ofRows
private theorem box12109_15_gram42_run32_eq : (box12109_15_gram42_run0.bind (run row12109Orientation.signs 16 0xb286b2a386b28692b382b8a7a38792b6b296a285b9a4a874b2a3928374a29372)) = box12109_15_gram42_run32 := by decide +kernel

private theorem box12109_15_gram42_run : box12109_15_gram41_left.bind (run row12109Orientation.signs 48 0xb286b2a386b28692b382b8a7a38792b6b296a285b9a4a874b2a3928374a2937292714271b4a784a7b3a7a38792b6a28591742174b2a374a2a832b43242714231b9a7b3a7a387a28543a2a982b372a832927142a7a3874287b285a2857283a832) = box12109_15_gram42_run32 :=
  run_from_eq row12109Orientation.signs 32 16 0xb286b2a386b28692b382b8a7a38792b6b296a285b9a4a874b2a3928374a2937292714271b4a784a7b3a7a38792b6a28591742174b2a374a2a832b43242714231b9a7b3a7a387a28543a2a982b372a832927142a7a3874287b285a2857283a832 box12109_15_gram42_run0_eq (box12109_15_gram42_run32_eq)

def box12109_15_gram42 : Tree 12 := .close 48 0xb286b2a386b28692b382b8a7a38792b6b296a285b9a4a874b2a3928374a2937292714271b4a784a7b3a7a38792b6a28591742174b2a374a2a832b43242714231b9a7b3a7a387a28543a2a982b372a832927142a7a3874287b285a2857283a832
private theorem box12109_15_gram42_checked : box12109_15_gram42.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram41_left = true :=
  Tree.checkToFrom_close_eq box12109_15_gram42_run (by decide +kernel)

private def box12109_15_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram41_right.bind (run row12109Orientation.signs 18 0x8174718381434382814284324231432143bab4a884a7b3a742a7a38742877283b372a832))).map Grid.toRows)
private def box12109_15_gram43_run0 : Option (Grid 12) := box12109_15_gram43_run0Rows.map Grid.ofRows
private theorem box12109_15_gram43_run0_eq : (box12109_15_gram41_right.bind (run row12109Orientation.signs 18 0x8174718381434382814284324231432143bab4a884a7b3a742a7a38742877283b372a832)) = box12109_15_gram43_run0 := by decide +kernel

private theorem box12109_15_gram43_run : box12109_15_gram41_right.bind (run row12109Orientation.signs 18 0x8174718381434382814284324231432143bab4a884a7b3a742a7a38742877283b372a832) = box12109_15_gram43_run0 :=
  box12109_15_gram43_run0_eq

def box12109_15_gram43 : Tree 12 := .close 18 0x8174718381434382814284324231432143bab4a884a7b3a742a7a38742877283b372a832
private theorem box12109_15_gram43_checked : box12109_15_gram43.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram41_right = true :=
  Tree.checkToFrom_close_eq box12109_15_gram43_run (by decide +kernel)

def box12109_15_gram41 : Tree 12 := .split 10 0xa387b285a285a832b8a7a387a2857283a8322130 2 8 (-108548709445532) box12109_15_gram42 box12109_15_gram43
private theorem box12109_15_gram41_checked : box12109_15_gram41.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram40_left = true :=
  Tree.checkToFrom_split_eq box12109_15_gram41_run box12109_15_gram41_left_eq box12109_15_gram41_right_eq box12109_15_gram42_checked box12109_15_gram43_checked

private def box12109_15_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram40_right.bind (run row12109Orientation.signs 14 0x743242717241432142a37132432142a74297a3877283a83292712130))).map Grid.toRows)
private def box12109_15_gram44_run0 : Option (Grid 12) := box12109_15_gram44_run0Rows.map Grid.ofRows
private theorem box12109_15_gram44_run0_eq : (box12109_15_gram40_right.bind (run row12109Orientation.signs 14 0x743242717241432142a37132432142a74297a3877283a83292712130)) = box12109_15_gram44_run0 := by decide +kernel

private theorem box12109_15_gram44_run : box12109_15_gram40_right.bind (run row12109Orientation.signs 14 0x743242717241432142a37132432142a74297a3877283a83292712130) = box12109_15_gram44_run0 :=
  box12109_15_gram44_run0_eq

def box12109_15_gram44 : Tree 12 := .close 14 0x743242717241432142a37132432142a74297a3877283a83292712130
private theorem box12109_15_gram44_checked : box12109_15_gram44.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram40_right = true :=
  Tree.checkToFrom_close_eq box12109_15_gram44_run (by decide +kernel)

def box12109_15_gram40 : Tree 12 := .split 1 0x7285 2 3 (45722174405493) box12109_15_gram41 box12109_15_gram44
private theorem box12109_15_gram40_checked : box12109_15_gram40.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram39_left = true :=
  Tree.checkToFrom_split_eq box12109_15_gram40_run box12109_15_gram40_left_eq box12109_15_gram40_right_eq box12109_15_gram41_checked box12109_15_gram44_checked

private def box12109_15_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram39_right.bind (run row12109Orientation.signs 27 0x93a84387b28572a3b283b372b8a784a742a7a832a387a28572a3b283b372a832a387b285a28572a3a832b8a7a3874287a2857283a832))).map Grid.toRows)
private def box12109_15_gram45_run0 : Option (Grid 12) := box12109_15_gram45_run0Rows.map Grid.ofRows
private theorem box12109_15_gram45_run0_eq : (box12109_15_gram39_right.bind (run row12109Orientation.signs 27 0x93a84387b28572a3b283b372b8a784a742a7a832a387a28572a3b283b372a832a387b285a28572a3a832b8a7a3874287a2857283a832)) = box12109_15_gram45_run0 := by decide +kernel

private theorem box12109_15_gram45_run : box12109_15_gram39_right.bind (run row12109Orientation.signs 27 0x93a84387b28572a3b283b372b8a784a742a7a832a387a28572a3b283b372a832a387b285a28572a3a832b8a7a3874287a2857283a832) = box12109_15_gram45_run0 :=
  box12109_15_gram45_run0_eq

private def box12109_15_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram45_run0 0 0 2 3 (45722174405493) false).map Grid.toRows)
private def box12109_15_gram45_left : Option (Grid 12) := box12109_15_gram45_leftRows.map Grid.ofRows
private theorem box12109_15_gram45_left_eq : splitChild? row12109Orientation.signs box12109_15_gram45_run0 0 0 2 3 (45722174405493) false = box12109_15_gram45_left := by decide +kernel

private def box12109_15_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram45_run0 0 0 2 3 (45722174405493) true).map Grid.toRows)
private def box12109_15_gram45_right : Option (Grid 12) := box12109_15_gram45_rightRows.map Grid.ofRows
private theorem box12109_15_gram45_right_eq : splitChild? row12109Orientation.signs box12109_15_gram45_run0 0 0 2 3 (45722174405493) true = box12109_15_gram45_right := by decide +kernel

private def box12109_15_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram45_left.bind (run row12109Orientation.signs 10 0xb296b9a3b2839283a982b382b372a83292712130))).map Grid.toRows)
private def box12109_15_gram46_run0 : Option (Grid 12) := box12109_15_gram46_run0Rows.map Grid.ofRows
private theorem box12109_15_gram46_run0_eq : (box12109_15_gram45_left.bind (run row12109Orientation.signs 10 0xb296b9a3b2839283a982b382b372a83292712130)) = box12109_15_gram46_run0 := by decide +kernel

private theorem box12109_15_gram46_run : box12109_15_gram45_left.bind (run row12109Orientation.signs 10 0xb296b9a3b2839283a982b382b372a83292712130) = box12109_15_gram46_run0 :=
  box12109_15_gram46_run0_eq

def box12109_15_gram46 : Tree 12 := .close 10 0xb296b9a3b2839283a982b382b372a83292712130
private theorem box12109_15_gram46_checked : box12109_15_gram46.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram45_left = true :=
  Tree.checkToFrom_close_eq box12109_15_gram46_run (by decide +kernel)

private def box12109_15_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram45_right.bind (run row12109Orientation.signs 6 0x207370437032403143212130))).map Grid.toRows)
private def box12109_15_gram47_run0 : Option (Grid 12) := box12109_15_gram47_run0Rows.map Grid.ofRows
private theorem box12109_15_gram47_run0_eq : (box12109_15_gram45_right.bind (run row12109Orientation.signs 6 0x207370437032403143212130)) = box12109_15_gram47_run0 := by decide +kernel

private theorem box12109_15_gram47_run : box12109_15_gram45_right.bind (run row12109Orientation.signs 6 0x207370437032403143212130) = box12109_15_gram47_run0 :=
  box12109_15_gram47_run0_eq

def box12109_15_gram47 : Tree 12 := .close 6 0x207370437032403143212130
private theorem box12109_15_gram47_checked : box12109_15_gram47.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram45_right = true :=
  Tree.checkToFrom_close_eq box12109_15_gram47_run (by decide +kernel)

def box12109_15_gram45 : Tree 12 := .split 27 0x93a84387b28572a3b283b372b8a784a742a7a832a387a28572a3b283b372a832a387b285a28572a3a832b8a7a3874287a2857283a832 2 3 (45722174405493) box12109_15_gram46 box12109_15_gram47
private theorem box12109_15_gram45_checked : box12109_15_gram45.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram39_right = true :=
  Tree.checkToFrom_split_eq box12109_15_gram45_run box12109_15_gram45_left_eq box12109_15_gram45_right_eq box12109_15_gram46_checked box12109_15_gram47_checked

def box12109_15_gram39 : Tree 12 := .split 2 0x7285a253 2 8 (-97309804089542) box12109_15_gram40 box12109_15_gram45
private theorem box12109_15_gram39_checked : box12109_15_gram39.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram38_left = true :=
  Tree.checkToFrom_split_eq box12109_15_gram39_run box12109_15_gram39_left_eq box12109_15_gram39_right_eq box12109_15_gram40_checked box12109_15_gram45_checked

private def box12109_15_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram38_right.bind (run row12109Orientation.signs 2 0x7283a253))).map Grid.toRows)
private def box12109_15_gram48_run0 : Option (Grid 12) := box12109_15_gram48_run0Rows.map Grid.ofRows
private theorem box12109_15_gram48_run0_eq : (box12109_15_gram38_right.bind (run row12109Orientation.signs 2 0x7283a253)) = box12109_15_gram48_run0 := by decide +kernel

private theorem box12109_15_gram48_run : box12109_15_gram38_right.bind (run row12109Orientation.signs 2 0x7283a253) = box12109_15_gram48_run0 :=
  box12109_15_gram48_run0_eq

private def box12109_15_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram48_run0 0 0 2 8 (-97309804089542) false).map Grid.toRows)
private def box12109_15_gram48_left : Option (Grid 12) := box12109_15_gram48_leftRows.map Grid.ofRows
private theorem box12109_15_gram48_left_eq : splitChild? row12109Orientation.signs box12109_15_gram48_run0 0 0 2 8 (-97309804089542) false = box12109_15_gram48_left := by decide +kernel

private def box12109_15_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram48_run0 0 0 2 8 (-97309804089542) true).map Grid.toRows)
private def box12109_15_gram48_right : Option (Grid 12) := box12109_15_gram48_rightRows.map Grid.ofRows
private theorem box12109_15_gram48_right_eq : splitChild? row12109Orientation.signs box12109_15_gram48_run0 0 0 2 8 (-97309804089542) true = box12109_15_gram48_right := by decide +kernel

private def box12109_15_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram48_left.bind (run row12109Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12109_15_gram49_run0 : Option (Grid 12) := box12109_15_gram49_run0Rows.map Grid.ofRows
private theorem box12109_15_gram49_run0_eq : (box12109_15_gram48_left.bind (run row12109Orientation.signs 1 0x7285)) = box12109_15_gram49_run0 := by decide +kernel

private theorem box12109_15_gram49_run : box12109_15_gram48_left.bind (run row12109Orientation.signs 1 0x7285) = box12109_15_gram49_run0 :=
  box12109_15_gram49_run0_eq

private def box12109_15_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram49_run0 0 0 2 3 (77413779309275) false).map Grid.toRows)
private def box12109_15_gram49_left : Option (Grid 12) := box12109_15_gram49_leftRows.map Grid.ofRows
private theorem box12109_15_gram49_left_eq : splitChild? row12109Orientation.signs box12109_15_gram49_run0 0 0 2 3 (77413779309275) false = box12109_15_gram49_left := by decide +kernel

private def box12109_15_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram49_run0 0 0 2 3 (77413779309275) true).map Grid.toRows)
private def box12109_15_gram49_right : Option (Grid 12) := box12109_15_gram49_rightRows.map Grid.ofRows
private theorem box12109_15_gram49_right_eq : splitChild? row12109Orientation.signs box12109_15_gram49_run0 0 0 2 3 (77413779309275) true = box12109_15_gram49_right := by decide +kernel

private def box12109_15_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram49_left.bind (run row12109Orientation.signs 8 0x75a995825132927151a47283a1322130))).map Grid.toRows)
private def box12109_15_gram50_run0 : Option (Grid 12) := box12109_15_gram50_run0Rows.map Grid.ofRows
private theorem box12109_15_gram50_run0_eq : (box12109_15_gram49_left.bind (run row12109Orientation.signs 8 0x75a995825132927151a47283a1322130)) = box12109_15_gram50_run0 := by decide +kernel

private theorem box12109_15_gram50_run : box12109_15_gram49_left.bind (run row12109Orientation.signs 8 0x75a995825132927151a47283a1322130) = box12109_15_gram50_run0 :=
  box12109_15_gram50_run0_eq

private def box12109_15_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram50_run0 0 0 2 8 (-108548709445532) false).map Grid.toRows)
private def box12109_15_gram50_left : Option (Grid 12) := box12109_15_gram50_leftRows.map Grid.ofRows
private theorem box12109_15_gram50_left_eq : splitChild? row12109Orientation.signs box12109_15_gram50_run0 0 0 2 8 (-108548709445532) false = box12109_15_gram50_left := by decide +kernel

private def box12109_15_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram50_run0 0 0 2 8 (-108548709445532) true).map Grid.toRows)
private def box12109_15_gram50_right : Option (Grid 12) := box12109_15_gram50_rightRows.map Grid.ofRows
private theorem box12109_15_gram50_right_eq : splitChild? row12109Orientation.signs box12109_15_gram50_run0 0 0 2 8 (-108548709445532) true = box12109_15_gram50_right := by decide +kernel

private def box12109_15_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram50_left.bind (run row12109Orientation.signs 32 0x7421213042a7328772b67243762143217285428561948473754372436482548291728452724143214296648284524352427142977285869292717521b28572857283))).map Grid.toRows)
private def box12109_15_gram51_run0 : Option (Grid 12) := box12109_15_gram51_run0Rows.map Grid.ofRows
private theorem box12109_15_gram51_run0_eq : (box12109_15_gram50_left.bind (run row12109Orientation.signs 32 0x7421213042a7328772b67243762143217285428561948473754372436482548291728452724143214296648284524352427142977285869292717521b28572857283)) = box12109_15_gram51_run0 := by decide +kernel

private def box12109_15_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram51_run0.bind (run row12109Orientation.signs 1 0x7421))).map Grid.toRows)
private def box12109_15_gram51_run32 : Option (Grid 12) := box12109_15_gram51_run32Rows.map Grid.ofRows
private theorem box12109_15_gram51_run32_eq : (box12109_15_gram51_run0.bind (run row12109Orientation.signs 1 0x7421)) = box12109_15_gram51_run32 := by decide +kernel

private theorem box12109_15_gram51_run : box12109_15_gram50_left.bind (run row12109Orientation.signs 33 0x7421213042a7328772b67243762143217285428561948473754372436482548291728452724143214296648284524352427142977285869292717521b28572857283) = box12109_15_gram51_run32 :=
  run_from_eq row12109Orientation.signs 32 1 0x7421213042a7328772b67243762143217285428561948473754372436482548291728452724143214296648284524352427142977285869292717521b28572857283 box12109_15_gram51_run0_eq (box12109_15_gram51_run32_eq)

def box12109_15_gram51 : Tree 12 := .close 33 0x7421213042a7328772b67243762143217285428561948473754372436482548291728452724143214296648284524352427142977285869292717521b28572857283
private theorem box12109_15_gram51_checked : box12109_15_gram51.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram50_left = true :=
  Tree.checkToFrom_close_eq box12109_15_gram51_run (by decide +kernel)

private def box12109_15_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram50_right.bind (run row12109Orientation.signs 8 0x743242717241432142a7429772837285))).map Grid.toRows)
private def box12109_15_gram52_run0 : Option (Grid 12) := box12109_15_gram52_run0Rows.map Grid.ofRows
private theorem box12109_15_gram52_run0_eq : (box12109_15_gram50_right.bind (run row12109Orientation.signs 8 0x743242717241432142a7429772837285)) = box12109_15_gram52_run0 := by decide +kernel

private theorem box12109_15_gram52_run : box12109_15_gram50_right.bind (run row12109Orientation.signs 8 0x743242717241432142a7429772837285) = box12109_15_gram52_run0 :=
  box12109_15_gram52_run0_eq

def box12109_15_gram52 : Tree 12 := .close 8 0x743242717241432142a7429772837285
private theorem box12109_15_gram52_checked : box12109_15_gram52.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram50_right = true :=
  Tree.checkToFrom_close_eq box12109_15_gram52_run (by decide +kernel)

def box12109_15_gram50 : Tree 12 := .split 8 0x75a995825132927151a47283a1322130 2 8 (-108548709445532) box12109_15_gram51 box12109_15_gram52
private theorem box12109_15_gram50_checked : box12109_15_gram50.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram49_left = true :=
  Tree.checkToFrom_split_eq box12109_15_gram50_run box12109_15_gram50_left_eq box12109_15_gram50_right_eq box12109_15_gram51_checked box12109_15_gram52_checked

private def box12109_15_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram49_right.bind (run row12109Orientation.signs 22 0x72b6b28576216194648291728452724172854285847375438692432143a25432427142979271728342532130))).map Grid.toRows)
private def box12109_15_gram53_run0 : Option (Grid 12) := box12109_15_gram53_run0Rows.map Grid.ofRows
private theorem box12109_15_gram53_run0_eq : (box12109_15_gram49_right.bind (run row12109Orientation.signs 22 0x72b6b28576216194648291728452724172854285847375438692432143a25432427142979271728342532130)) = box12109_15_gram53_run0 := by decide +kernel

private theorem box12109_15_gram53_run : box12109_15_gram49_right.bind (run row12109Orientation.signs 22 0x72b6b28576216194648291728452724172854285847375438692432143a25432427142979271728342532130) = box12109_15_gram53_run0 :=
  box12109_15_gram53_run0_eq

def box12109_15_gram53 : Tree 12 := .close 22 0x72b6b28576216194648291728452724172854285847375438692432143a25432427142979271728342532130
private theorem box12109_15_gram53_checked : box12109_15_gram53.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram49_right = true :=
  Tree.checkToFrom_close_eq box12109_15_gram53_run (by decide +kernel)

def box12109_15_gram49 : Tree 12 := .split 1 0x7285 2 3 (77413779309275) box12109_15_gram50 box12109_15_gram53
private theorem box12109_15_gram49_checked : box12109_15_gram49.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram48_left = true :=
  Tree.checkToFrom_split_eq box12109_15_gram49_run box12109_15_gram49_left_eq box12109_15_gram49_right_eq box12109_15_gram50_checked box12109_15_gram53_checked

private def box12109_15_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram48_right.bind (run row12109Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12109_15_gram54_run0 : Option (Grid 12) := box12109_15_gram54_run0Rows.map Grid.ofRows
private theorem box12109_15_gram54_run0_eq : (box12109_15_gram48_right.bind (run row12109Orientation.signs 1 0x7285)) = box12109_15_gram54_run0 := by decide +kernel

private theorem box12109_15_gram54_run : box12109_15_gram48_right.bind (run row12109Orientation.signs 1 0x7285) = box12109_15_gram54_run0 :=
  box12109_15_gram54_run0_eq

private def box12109_15_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram54_run0 0 0 2 3 (77413779309275) false).map Grid.toRows)
private def box12109_15_gram54_left : Option (Grid 12) := box12109_15_gram54_leftRows.map Grid.ofRows
private theorem box12109_15_gram54_left_eq : splitChild? row12109Orientation.signs box12109_15_gram54_run0 0 0 2 3 (77413779309275) false = box12109_15_gram54_left := by decide +kernel

private def box12109_15_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram54_run0 0 0 2 3 (77413779309275) true).map Grid.toRows)
private def box12109_15_gram54_right : Option (Grid 12) := box12109_15_gram54_rightRows.map Grid.ofRows
private theorem box12109_15_gram54_right_eq : splitChild? row12109Orientation.signs box12109_15_gram54_run0 0 0 2 3 (77413779309275) true = box12109_15_gram54_right := by decide +kernel

private def box12109_15_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram54_left.bind (run row12109Orientation.signs 9 0x403242714031432142a74297728392712130))).map Grid.toRows)
private def box12109_15_gram55_run0 : Option (Grid 12) := box12109_15_gram55_run0Rows.map Grid.ofRows
private theorem box12109_15_gram55_run0_eq : (box12109_15_gram54_left.bind (run row12109Orientation.signs 9 0x403242714031432142a74297728392712130)) = box12109_15_gram55_run0 := by decide +kernel

private theorem box12109_15_gram55_run : box12109_15_gram54_left.bind (run row12109Orientation.signs 9 0x403242714031432142a74297728392712130) = box12109_15_gram55_run0 :=
  box12109_15_gram55_run0_eq

def box12109_15_gram55 : Tree 12 := .close 9 0x403242714031432142a74297728392712130
private theorem box12109_15_gram55_checked : box12109_15_gram55.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram54_left = true :=
  Tree.checkToFrom_close_eq box12109_15_gram55_run (by decide +kernel)

private def box12109_15_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram54_right.bind (run row12109Orientation.signs 8 0x728575a951a49582a132927172832130))).map Grid.toRows)
private def box12109_15_gram56_run0 : Option (Grid 12) := box12109_15_gram56_run0Rows.map Grid.ofRows
private theorem box12109_15_gram56_run0_eq : (box12109_15_gram54_right.bind (run row12109Orientation.signs 8 0x728575a951a49582a132927172832130)) = box12109_15_gram56_run0 := by decide +kernel

private theorem box12109_15_gram56_run : box12109_15_gram54_right.bind (run row12109Orientation.signs 8 0x728575a951a49582a132927172832130) = box12109_15_gram56_run0 :=
  box12109_15_gram56_run0_eq

private def box12109_15_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram56_run0 0 0 2 8 (-86070898733552) false).map Grid.toRows)
private def box12109_15_gram56_left : Option (Grid 12) := box12109_15_gram56_leftRows.map Grid.ofRows
private theorem box12109_15_gram56_left_eq : splitChild? row12109Orientation.signs box12109_15_gram56_run0 0 0 2 8 (-86070898733552) false = box12109_15_gram56_left := by decide +kernel

private def box12109_15_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram56_run0 0 0 2 8 (-86070898733552) true).map Grid.toRows)
private def box12109_15_gram56_right : Option (Grid 12) := box12109_15_gram56_rightRows.map Grid.ofRows
private theorem box12109_15_gram56_right_eq : splitChild? row12109Orientation.signs box12109_15_gram56_run0 0 0 2 8 (-86070898733552) true = box12109_15_gram56_right := by decide +kernel

private def box12109_15_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram56_left.bind (run row12109Orientation.signs 15 0x724142a74297728371838132728581525132927175a97583728395825382))).map Grid.toRows)
private def box12109_15_gram57_run0 : Option (Grid 12) := box12109_15_gram57_run0Rows.map Grid.ofRows
private theorem box12109_15_gram57_run0_eq : (box12109_15_gram56_left.bind (run row12109Orientation.signs 15 0x724142a74297728371838132728581525132927175a97583728395825382)) = box12109_15_gram57_run0 := by decide +kernel

private theorem box12109_15_gram57_run : box12109_15_gram56_left.bind (run row12109Orientation.signs 15 0x724142a74297728371838132728581525132927175a97583728395825382) = box12109_15_gram57_run0 :=
  box12109_15_gram57_run0_eq

def box12109_15_gram57 : Tree 12 := .close 15 0x724142a74297728371838132728581525132927175a97583728395825382
private theorem box12109_15_gram57_checked : box12109_15_gram57.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram56_left = true :=
  Tree.checkToFrom_close_eq box12109_15_gram57_run (by decide +kernel)

private def box12109_15_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram56_right.bind (run row12109Orientation.signs 6 0x742142a74297728371838132))).map Grid.toRows)
private def box12109_15_gram58_run0 : Option (Grid 12) := box12109_15_gram58_run0Rows.map Grid.ofRows
private theorem box12109_15_gram58_run0_eq : (box12109_15_gram56_right.bind (run row12109Orientation.signs 6 0x742142a74297728371838132)) = box12109_15_gram58_run0 := by decide +kernel

private theorem box12109_15_gram58_run : box12109_15_gram56_right.bind (run row12109Orientation.signs 6 0x742142a74297728371838132) = box12109_15_gram58_run0 :=
  box12109_15_gram58_run0_eq

def box12109_15_gram58 : Tree 12 := .close 6 0x742142a74297728371838132
private theorem box12109_15_gram58_checked : box12109_15_gram58.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram56_right = true :=
  Tree.checkToFrom_close_eq box12109_15_gram58_run (by decide +kernel)

def box12109_15_gram56 : Tree 12 := .split 8 0x728575a951a49582a132927172832130 2 8 (-86070898733552) box12109_15_gram57 box12109_15_gram58
private theorem box12109_15_gram56_checked : box12109_15_gram56.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram54_right = true :=
  Tree.checkToFrom_split_eq box12109_15_gram56_run box12109_15_gram56_left_eq box12109_15_gram56_right_eq box12109_15_gram57_checked box12109_15_gram58_checked

def box12109_15_gram54 : Tree 12 := .split 1 0x7285 2 3 (77413779309275) box12109_15_gram55 box12109_15_gram56
private theorem box12109_15_gram54_checked : box12109_15_gram54.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram48_right = true :=
  Tree.checkToFrom_split_eq box12109_15_gram54_run box12109_15_gram54_left_eq box12109_15_gram54_right_eq box12109_15_gram55_checked box12109_15_gram56_checked

def box12109_15_gram48 : Tree 12 := .split 2 0x7283a253 2 8 (-97309804089542) box12109_15_gram49 box12109_15_gram54
private theorem box12109_15_gram48_checked : box12109_15_gram48.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram38_right = true :=
  Tree.checkToFrom_split_eq box12109_15_gram48_run box12109_15_gram48_left_eq box12109_15_gram48_right_eq box12109_15_gram49_checked box12109_15_gram54_checked

def box12109_15_gram38 : Tree 12 := .split 1 0xa285 2 3 (61567976857384) box12109_15_gram39 box12109_15_gram48
private theorem box12109_15_gram38_checked : box12109_15_gram38.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram37_left = true :=
  Tree.checkToFrom_split_eq box12109_15_gram38_run box12109_15_gram38_left_eq box12109_15_gram38_right_eq box12109_15_gram39_checked box12109_15_gram48_checked

private def box12109_15_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram37_right.bind (run row12109Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12109_15_gram59_run0 : Option (Grid 12) := box12109_15_gram59_run0Rows.map Grid.ofRows
private theorem box12109_15_gram59_run0_eq : (box12109_15_gram37_right.bind (run row12109Orientation.signs 1 0x4285)) = box12109_15_gram59_run0 := by decide +kernel

private theorem box12109_15_gram59_run : box12109_15_gram37_right.bind (run row12109Orientation.signs 1 0x4285) = box12109_15_gram59_run0 :=
  box12109_15_gram59_run0_eq

private def box12109_15_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram59_run0 0 0 2 3 (61567976857384) false).map Grid.toRows)
private def box12109_15_gram59_left : Option (Grid 12) := box12109_15_gram59_leftRows.map Grid.ofRows
private theorem box12109_15_gram59_left_eq : splitChild? row12109Orientation.signs box12109_15_gram59_run0 0 0 2 3 (61567976857384) false = box12109_15_gram59_left := by decide +kernel

private def box12109_15_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram59_run0 0 0 2 3 (61567976857384) true).map Grid.toRows)
private def box12109_15_gram59_right : Option (Grid 12) := box12109_15_gram59_rightRows.map Grid.ofRows
private theorem box12109_15_gram59_right_eq : splitChild? row12109Orientation.signs box12109_15_gram59_run0 0 0 2 3 (61567976857384) true = box12109_15_gram59_right := by decide +kernel

private def box12109_15_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram59_left.bind (run row12109Orientation.signs 24 0x72414231213042b832b8b3a872a84298b8a784a74387b296728572a39283a83275a893a8b9a784a7a987a387a832a253))).map Grid.toRows)
private def box12109_15_gram60_run0 : Option (Grid 12) := box12109_15_gram60_run0Rows.map Grid.ofRows
private theorem box12109_15_gram60_run0_eq : (box12109_15_gram59_left.bind (run row12109Orientation.signs 24 0x72414231213042b832b8b3a872a84298b8a784a74387b296728572a39283a83275a893a8b9a784a7a987a387a832a253)) = box12109_15_gram60_run0 := by decide +kernel

private theorem box12109_15_gram60_run : box12109_15_gram59_left.bind (run row12109Orientation.signs 24 0x72414231213042b832b8b3a872a84298b8a784a74387b296728572a39283a83275a893a8b9a784a7a987a387a832a253) = box12109_15_gram60_run0 :=
  box12109_15_gram60_run0_eq

def box12109_15_gram60 : Tree 12 := .close 24 0x72414231213042b832b8b3a872a84298b8a784a74387b296728572a39283a83275a893a8b9a784a7a987a387a832a253
private theorem box12109_15_gram60_checked : box12109_15_gram60.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram59_left = true :=
  Tree.checkToFrom_close_eq box12109_15_gram60_run (by decide +kernel)

private def box12109_15_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram59_right.bind (run row12109Orientation.signs 14 0x21838142421042858473845381434031432142104031432142102130))).map Grid.toRows)
private def box12109_15_gram61_run0 : Option (Grid 12) := box12109_15_gram61_run0Rows.map Grid.ofRows
private theorem box12109_15_gram61_run0_eq : (box12109_15_gram59_right.bind (run row12109Orientation.signs 14 0x21838142421042858473845381434031432142104031432142102130)) = box12109_15_gram61_run0 := by decide +kernel

private theorem box12109_15_gram61_run : box12109_15_gram59_right.bind (run row12109Orientation.signs 14 0x21838142421042858473845381434031432142104031432142102130) = box12109_15_gram61_run0 :=
  box12109_15_gram61_run0_eq

def box12109_15_gram61 : Tree 12 := .close 14 0x21838142421042858473845381434031432142104031432142102130
private theorem box12109_15_gram61_checked : box12109_15_gram61.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram59_right = true :=
  Tree.checkToFrom_close_eq box12109_15_gram61_run (by decide +kernel)

def box12109_15_gram59 : Tree 12 := .split 1 0x4285 2 3 (61567976857384) box12109_15_gram60 box12109_15_gram61
private theorem box12109_15_gram59_checked : box12109_15_gram59.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram37_right = true :=
  Tree.checkToFrom_split_eq box12109_15_gram59_run box12109_15_gram59_left_eq box12109_15_gram59_right_eq box12109_15_gram60_checked box12109_15_gram61_checked

def box12109_15_gram37 : Tree 12 := .split 0 0x0 2 8 (-74831993377562) box12109_15_gram38 box12109_15_gram59
private theorem box12109_15_gram37_checked : box12109_15_gram37.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram36_left = true :=
  Tree.checkToFrom_split_eq box12109_15_gram37_run box12109_15_gram37_left_eq box12109_15_gram37_right_eq box12109_15_gram38_checked box12109_15_gram59_checked

private def box12109_15_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram36_right.bind (run row12109Orientation.signs 13 0x4210321021303210213032102130321021303210425372302130))).map Grid.toRows)
private def box12109_15_gram62_run0 : Option (Grid 12) := box12109_15_gram62_run0Rows.map Grid.ofRows
private theorem box12109_15_gram62_run0_eq : (box12109_15_gram36_right.bind (run row12109Orientation.signs 13 0x4210321021303210213032102130321021303210425372302130)) = box12109_15_gram62_run0 := by decide +kernel

private theorem box12109_15_gram62_run : box12109_15_gram36_right.bind (run row12109Orientation.signs 13 0x4210321021303210213032102130321021303210425372302130) = box12109_15_gram62_run0 :=
  box12109_15_gram62_run0_eq

private def box12109_15_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram62_run0 0 0 2 8 (-74831993377562) false).map Grid.toRows)
private def box12109_15_gram62_left : Option (Grid 12) := box12109_15_gram62_leftRows.map Grid.ofRows
private theorem box12109_15_gram62_left_eq : splitChild? row12109Orientation.signs box12109_15_gram62_run0 0 0 2 8 (-74831993377562) false = box12109_15_gram62_left := by decide +kernel

private def box12109_15_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram62_run0 0 0 2 8 (-74831993377562) true).map Grid.toRows)
private def box12109_15_gram62_right : Option (Grid 12) := box12109_15_gram62_rightRows.map Grid.ofRows
private theorem box12109_15_gram62_right_eq : splitChild? row12109Orientation.signs box12109_15_gram62_run0 0 0 2 8 (-74831993377562) true = box12109_15_gram62_right := by decide +kernel

private def box12109_15_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram62_left.bind (run row12109Orientation.signs 3 0x429792717283))).map Grid.toRows)
private def box12109_15_gram63_run0 : Option (Grid 12) := box12109_15_gram63_run0Rows.map Grid.ofRows
private theorem box12109_15_gram63_run0_eq : (box12109_15_gram62_left.bind (run row12109Orientation.signs 3 0x429792717283)) = box12109_15_gram63_run0 := by decide +kernel

private theorem box12109_15_gram63_run : box12109_15_gram62_left.bind (run row12109Orientation.signs 3 0x429792717283) = box12109_15_gram63_run0 :=
  box12109_15_gram63_run0_eq

private def box12109_15_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram63_run0 0 0 2 8 (-97309804089542) false).map Grid.toRows)
private def box12109_15_gram63_left : Option (Grid 12) := box12109_15_gram63_leftRows.map Grid.ofRows
private theorem box12109_15_gram63_left_eq : splitChild? row12109Orientation.signs box12109_15_gram63_run0 0 0 2 8 (-97309804089542) false = box12109_15_gram63_left := by decide +kernel

private def box12109_15_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram63_run0 0 0 2 8 (-97309804089542) true).map Grid.toRows)
private def box12109_15_gram63_right : Option (Grid 12) := box12109_15_gram63_rightRows.map Grid.ofRows
private theorem box12109_15_gram63_right_eq : splitChild? row12109Orientation.signs box12109_15_gram63_run0 0 0 2 8 (-97309804089542) true = box12109_15_gram63_right := by decide +kernel

private def box12109_15_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram63_left.bind (run row12109Orientation.signs 11 0x72b67241762161946482917284524271b28572838692))).map Grid.toRows)
private def box12109_15_gram64_run0 : Option (Grid 12) := box12109_15_gram64_run0Rows.map Grid.ofRows
private theorem box12109_15_gram64_run0_eq : (box12109_15_gram63_left.bind (run row12109Orientation.signs 11 0x72b67241762161946482917284524271b28572838692)) = box12109_15_gram64_run0 := by decide +kernel

private theorem box12109_15_gram64_run : box12109_15_gram63_left.bind (run row12109Orientation.signs 11 0x72b67241762161946482917284524271b28572838692) = box12109_15_gram64_run0 :=
  box12109_15_gram64_run0_eq

def box12109_15_gram64 : Tree 12 := .close 11 0x72b67241762161946482917284524271b28572838692
private theorem box12109_15_gram64_checked : box12109_15_gram64.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram63_left = true :=
  Tree.checkToFrom_close_eq box12109_15_gram64_run (by decide +kernel)

private def box12109_15_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram63_right.bind (run row12109Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12109_15_gram65_run0 : Option (Grid 12) := box12109_15_gram65_run0Rows.map Grid.ofRows
private theorem box12109_15_gram65_run0_eq : (box12109_15_gram63_right.bind (run row12109Orientation.signs 1 0x4285)) = box12109_15_gram65_run0 := by decide +kernel

private theorem box12109_15_gram65_run : box12109_15_gram63_right.bind (run row12109Orientation.signs 1 0x4285) = box12109_15_gram65_run0 :=
  box12109_15_gram65_run0_eq

private def box12109_15_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram65_run0 0 0 2 8 (-86070898733552) false).map Grid.toRows)
private def box12109_15_gram65_left : Option (Grid 12) := box12109_15_gram65_leftRows.map Grid.ofRows
private theorem box12109_15_gram65_left_eq : splitChild? row12109Orientation.signs box12109_15_gram65_run0 0 0 2 8 (-86070898733552) false = box12109_15_gram65_left := by decide +kernel

private def box12109_15_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_15_gram65_run0 0 0 2 8 (-86070898733552) true).map Grid.toRows)
private def box12109_15_gram65_right : Option (Grid 12) := box12109_15_gram65_rightRows.map Grid.ofRows
private theorem box12109_15_gram65_right_eq : splitChild? row12109Orientation.signs box12109_15_gram65_run0 0 0 2 8 (-86070898733552) true = box12109_15_gram65_right := by decide +kernel

private def box12109_15_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram65_left.bind (run row12109Orientation.signs 13 0x8462845242717241429672848692648284529271427172838692))).map Grid.toRows)
private def box12109_15_gram66_run0 : Option (Grid 12) := box12109_15_gram66_run0Rows.map Grid.ofRows
private theorem box12109_15_gram66_run0_eq : (box12109_15_gram65_left.bind (run row12109Orientation.signs 13 0x8462845242717241429672848692648284529271427172838692)) = box12109_15_gram66_run0 := by decide +kernel

private theorem box12109_15_gram66_run : box12109_15_gram65_left.bind (run row12109Orientation.signs 13 0x8462845242717241429672848692648284529271427172838692) = box12109_15_gram66_run0 :=
  box12109_15_gram66_run0_eq

def box12109_15_gram66 : Tree 12 := .close 13 0x8462845242717241429672848692648284529271427172838692
private theorem box12109_15_gram66_checked : box12109_15_gram66.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram65_left = true :=
  Tree.checkToFrom_close_eq box12109_15_gram66_run (by decide +kernel)

private def box12109_15_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram65_right.bind (run row12109Orientation.signs 11 0x84214230428584738453813240314321813042858032))).map Grid.toRows)
private def box12109_15_gram67_run0 : Option (Grid 12) := box12109_15_gram67_run0Rows.map Grid.ofRows
private theorem box12109_15_gram67_run0_eq : (box12109_15_gram65_right.bind (run row12109Orientation.signs 11 0x84214230428584738453813240314321813042858032)) = box12109_15_gram67_run0 := by decide +kernel

private theorem box12109_15_gram67_run : box12109_15_gram65_right.bind (run row12109Orientation.signs 11 0x84214230428584738453813240314321813042858032) = box12109_15_gram67_run0 :=
  box12109_15_gram67_run0_eq

def box12109_15_gram67 : Tree 12 := .close 11 0x84214230428584738453813240314321813042858032
private theorem box12109_15_gram67_checked : box12109_15_gram67.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram65_right = true :=
  Tree.checkToFrom_close_eq box12109_15_gram67_run (by decide +kernel)

def box12109_15_gram65 : Tree 12 := .split 1 0x4285 2 8 (-86070898733552) box12109_15_gram66 box12109_15_gram67
private theorem box12109_15_gram65_checked : box12109_15_gram65.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram63_right = true :=
  Tree.checkToFrom_split_eq box12109_15_gram65_run box12109_15_gram65_left_eq box12109_15_gram65_right_eq box12109_15_gram66_checked box12109_15_gram67_checked

def box12109_15_gram63 : Tree 12 := .split 3 0x429792717283 2 8 (-97309804089542) box12109_15_gram64 box12109_15_gram65
private theorem box12109_15_gram63_checked : box12109_15_gram63.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram62_left = true :=
  Tree.checkToFrom_split_eq box12109_15_gram63_run box12109_15_gram63_left_eq box12109_15_gram63_right_eq box12109_15_gram64_checked box12109_15_gram65_checked

private def box12109_15_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_15_gram62_right.bind (run row12109Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12109_15_gram68_run0 : Option (Grid 12) := box12109_15_gram68_run0Rows.map Grid.ofRows
private theorem box12109_15_gram68_run0_eq : (box12109_15_gram62_right.bind (run row12109Orientation.signs 8 0x80418431403184214321402142858132)) = box12109_15_gram68_run0 := by decide +kernel

private theorem box12109_15_gram68_run : box12109_15_gram62_right.bind (run row12109Orientation.signs 8 0x80418431403184214321402142858132) = box12109_15_gram68_run0 :=
  box12109_15_gram68_run0_eq

def box12109_15_gram68 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12109_15_gram68_checked : box12109_15_gram68.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram62_right = true :=
  Tree.checkToFrom_close_eq box12109_15_gram68_run (by decide +kernel)

def box12109_15_gram62 : Tree 12 := .split 13 0x4210321021303210213032102130321021303210425372302130 2 8 (-74831993377562) box12109_15_gram63 box12109_15_gram68
private theorem box12109_15_gram62_checked : box12109_15_gram62.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram36_right = true :=
  Tree.checkToFrom_split_eq box12109_15_gram62_run box12109_15_gram62_left_eq box12109_15_gram62_right_eq box12109_15_gram63_checked box12109_15_gram68_checked

def box12109_15_gram36 : Tree 12 := .split 1 0x4285 2 3 (93259581761167) box12109_15_gram37 box12109_15_gram62
theorem box12109_15_gram36_checked : box12109_15_gram36.checkToFrom row12109Orientation.signs (fun _ => false) box12109_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box12109_15_gram36_run box12109_15_gram36_left_eq box12109_15_gram36_right_eq box12109_15_gram37_checked box12109_15_gram62_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
