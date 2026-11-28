module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box12.Bounds

/-! # Gram checks for row 12109 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12109_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram0_right.bind (run row12109Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12109_12_gram30_run0 : Option (Grid 12) := box12109_12_gram30_run0Rows.map Grid.ofRows
private theorem box12109_12_gram30_run0_eq : (box12109_12_gram0_right.bind (run row12109Orientation.signs 1 0x4285)) = box12109_12_gram30_run0 := by decide +kernel

private theorem box12109_12_gram30_run : box12109_12_gram0_right.bind (run row12109Orientation.signs 1 0x4285) = box12109_12_gram30_run0 :=
  box12109_12_gram30_run0_eq

private def box12109_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram30_run0 0 0 2 3 (90789704913072) false).map Grid.toRows)
private def box12109_12_gram30_left : Option (Grid 12) := box12109_12_gram30_leftRows.map Grid.ofRows
private theorem box12109_12_gram30_left_eq : splitChild? row12109Orientation.signs box12109_12_gram30_run0 0 0 2 3 (90789704913072) false = box12109_12_gram30_left := by decide +kernel

private def box12109_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram30_run0 0 0 2 3 (90789704913072) true).map Grid.toRows)
private def box12109_12_gram30_right : Option (Grid 12) := box12109_12_gram30_rightRows.map Grid.ofRows
private theorem box12109_12_gram30_right_eq : splitChild? row12109Orientation.signs box12109_12_gram30_run0 0 0 2 3 (90789704913072) true = box12109_12_gram30_right := by decide +kernel

private theorem box12109_12_gram31_run : box12109_12_gram30_left.bind (run row12109Orientation.signs 0 0x0) = box12109_12_gram30_left :=
  run_from_zero row12109Orientation.signs 0 box12109_12_gram30_left

private def box12109_12_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram30_left 0 0 2 8 (-72088758595504) false).map Grid.toRows)
private def box12109_12_gram31_left : Option (Grid 12) := box12109_12_gram31_leftRows.map Grid.ofRows
private theorem box12109_12_gram31_left_eq : splitChild? row12109Orientation.signs box12109_12_gram30_left 0 0 2 8 (-72088758595504) false = box12109_12_gram31_left := by decide +kernel

private def box12109_12_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram30_left 0 0 2 8 (-72088758595504) true).map Grid.toRows)
private def box12109_12_gram31_right : Option (Grid 12) := box12109_12_gram31_rightRows.map Grid.ofRows
private theorem box12109_12_gram31_right_eq : splitChild? row12109Orientation.signs box12109_12_gram30_left 0 0 2 8 (-72088758595504) true = box12109_12_gram31_right := by decide +kernel

private def box12109_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram31_left.bind (run row12109Orientation.signs 2 0xa253a285))).map Grid.toRows)
private def box12109_12_gram32_run0 : Option (Grid 12) := box12109_12_gram32_run0Rows.map Grid.ofRows
private theorem box12109_12_gram32_run0_eq : (box12109_12_gram31_left.bind (run row12109Orientation.signs 2 0xa253a285)) = box12109_12_gram32_run0 := by decide +kernel

private theorem box12109_12_gram32_run : box12109_12_gram31_left.bind (run row12109Orientation.signs 2 0xa253a285) = box12109_12_gram32_run0 :=
  box12109_12_gram32_run0_eq

private def box12109_12_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram32_run0 0 0 2 3 (58688933198765) false).map Grid.toRows)
private def box12109_12_gram32_left : Option (Grid 12) := box12109_12_gram32_leftRows.map Grid.ofRows
private theorem box12109_12_gram32_left_eq : splitChild? row12109Orientation.signs box12109_12_gram32_run0 0 0 2 3 (58688933198765) false = box12109_12_gram32_left := by decide +kernel

private def box12109_12_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram32_run0 0 0 2 3 (58688933198765) true).map Grid.toRows)
private def box12109_12_gram32_right : Option (Grid 12) := box12109_12_gram32_rightRows.map Grid.ofRows
private theorem box12109_12_gram32_right_eq : splitChild? row12109Orientation.signs box12109_12_gram32_run0 0 0 2 3 (58688933198765) true = box12109_12_gram32_right := by decide +kernel

private def box12109_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram32_left.bind (run row12109Orientation.signs 6 0x728572a3a253a387a8322130))).map Grid.toRows)
private def box12109_12_gram33_run0 : Option (Grid 12) := box12109_12_gram33_run0Rows.map Grid.ofRows
private theorem box12109_12_gram33_run0_eq : (box12109_12_gram32_left.bind (run row12109Orientation.signs 6 0x728572a3a253a387a8322130)) = box12109_12_gram33_run0 := by decide +kernel

private theorem box12109_12_gram33_run : box12109_12_gram32_left.bind (run row12109Orientation.signs 6 0x728572a3a253a387a8322130) = box12109_12_gram33_run0 :=
  box12109_12_gram33_run0_eq

private def box12109_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram33_run0 0 0 2 8 (-94839057151027) false).map Grid.toRows)
private def box12109_12_gram33_left : Option (Grid 12) := box12109_12_gram33_leftRows.map Grid.ofRows
private theorem box12109_12_gram33_left_eq : splitChild? row12109Orientation.signs box12109_12_gram33_run0 0 0 2 8 (-94839057151027) false = box12109_12_gram33_left := by decide +kernel

private def box12109_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram33_run0 0 0 2 8 (-94839057151027) true).map Grid.toRows)
private def box12109_12_gram33_right : Option (Grid 12) := box12109_12_gram33_rightRows.map Grid.ofRows
private theorem box12109_12_gram33_right_eq : splitChild? row12109Orientation.signs box12109_12_gram33_run0 0 0 2 8 (-94839057151027) true = box12109_12_gram33_right := by decide +kernel

private def box12109_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram33_left.bind (run row12109Orientation.signs 2 0xa285a832))).map Grid.toRows)
private def box12109_12_gram34_run0 : Option (Grid 12) := box12109_12_gram34_run0Rows.map Grid.ofRows
private theorem box12109_12_gram34_run0_eq : (box12109_12_gram33_left.bind (run row12109Orientation.signs 2 0xa285a832)) = box12109_12_gram34_run0 := by decide +kernel

private theorem box12109_12_gram34_run : box12109_12_gram33_left.bind (run row12109Orientation.signs 2 0xa285a832) = box12109_12_gram34_run0 :=
  box12109_12_gram34_run0_eq

private def box12109_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram34_run0 0 0 2 3 (42638547341611) false).map Grid.toRows)
private def box12109_12_gram34_left : Option (Grid 12) := box12109_12_gram34_leftRows.map Grid.ofRows
private theorem box12109_12_gram34_left_eq : splitChild? row12109Orientation.signs box12109_12_gram34_run0 0 0 2 3 (42638547341611) false = box12109_12_gram34_left := by decide +kernel

private def box12109_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram34_run0 0 0 2 3 (42638547341611) true).map Grid.toRows)
private def box12109_12_gram34_right : Option (Grid 12) := box12109_12_gram34_rightRows.map Grid.ofRows
private theorem box12109_12_gram34_right_eq : splitChild? row12109Orientation.signs box12109_12_gram34_run0 0 0 2 3 (42638547341611) true = box12109_12_gram34_right := by decide +kernel

private def box12109_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram34_left.bind (run row12109Orientation.signs 32 0x32bab3a7a387b296a285a874928374a2b372937242714231b9a784a74297a98792b6b296b28543a2a8329271b9a7b8a742a74297a987a387a2857283a83292712130))).map Grid.toRows)
private def box12109_12_gram35_run0 : Option (Grid 12) := box12109_12_gram35_run0Rows.map Grid.ofRows
private theorem box12109_12_gram35_run0_eq : (box12109_12_gram34_left.bind (run row12109Orientation.signs 32 0x32bab3a7a387b296a285a874928374a2b372937242714231b9a784a74297a98792b6b296b28543a2a8329271b9a7b8a742a74297a987a387a2857283a83292712130)) = box12109_12_gram35_run0 := by decide +kernel

private def box12109_12_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram35_run0.bind (run row12109Orientation.signs 1 0x32ba))).map Grid.toRows)
private def box12109_12_gram35_run32 : Option (Grid 12) := box12109_12_gram35_run32Rows.map Grid.ofRows
private theorem box12109_12_gram35_run32_eq : (box12109_12_gram35_run0.bind (run row12109Orientation.signs 1 0x32ba)) = box12109_12_gram35_run32 := by decide +kernel

private theorem box12109_12_gram35_run : box12109_12_gram34_left.bind (run row12109Orientation.signs 33 0x32bab3a7a387b296a285a874928374a2b372937242714231b9a784a74297a98792b6b296b28543a2a8329271b9a7b8a742a74297a987a387a2857283a83292712130) = box12109_12_gram35_run32 :=
  run_from_eq row12109Orientation.signs 32 1 0x32bab3a7a387b296a285a874928374a2b372937242714231b9a784a74297a98792b6b296b28543a2a8329271b9a7b8a742a74297a987a387a2857283a83292712130 box12109_12_gram35_run0_eq (box12109_12_gram35_run32_eq)

def box12109_12_gram35 : Tree 12 := .close 33 0x32bab3a7a387b296a285a874928374a2b372937242714231b9a784a74297a98792b6b296b28543a2a8329271b9a7b8a742a74297a987a387a2857283a83292712130
private theorem box12109_12_gram35_checked : box12109_12_gram35.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box12109_12_gram35_run (by decide +kernel)

private def box12109_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram34_right.bind (run row12109Orientation.signs 8 0x74324271432142a74297728392712130))).map Grid.toRows)
private def box12109_12_gram36_run0 : Option (Grid 12) := box12109_12_gram36_run0Rows.map Grid.ofRows
private theorem box12109_12_gram36_run0_eq : (box12109_12_gram34_right.bind (run row12109Orientation.signs 8 0x74324271432142a74297728392712130)) = box12109_12_gram36_run0 := by decide +kernel

private theorem box12109_12_gram36_run : box12109_12_gram34_right.bind (run row12109Orientation.signs 8 0x74324271432142a74297728392712130) = box12109_12_gram36_run0 :=
  box12109_12_gram36_run0_eq

def box12109_12_gram36 : Tree 12 := .close 8 0x74324271432142a74297728392712130
private theorem box12109_12_gram36_checked : box12109_12_gram36.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram34_right = true :=
  Tree.checkToFrom_close_eq box12109_12_gram36_run (by decide +kernel)

def box12109_12_gram34 : Tree 12 := .split 2 0xa285a832 2 3 (42638547341611) box12109_12_gram35 box12109_12_gram36
private theorem box12109_12_gram34_checked : box12109_12_gram34.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram33_left = true :=
  Tree.checkToFrom_split_eq box12109_12_gram34_run box12109_12_gram34_left_eq box12109_12_gram34_right_eq box12109_12_gram35_checked box12109_12_gram36_checked

private def box12109_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram33_right.bind (run row12109Orientation.signs 32 0x724142312130329842a742972197438792b6b283928393a2a982b372a832b9a7b8a784a7a98792b6b296a28572a3b283b372a8329271b9a7b8a7a987a387b2857283a832))).map Grid.toRows)
private def box12109_12_gram37_run0 : Option (Grid 12) := box12109_12_gram37_run0Rows.map Grid.ofRows
private theorem box12109_12_gram37_run0_eq : (box12109_12_gram33_right.bind (run row12109Orientation.signs 32 0x724142312130329842a742972197438792b6b283928393a2a982b372a832b9a7b8a784a7a98792b6b296a28572a3b283b372a8329271b9a7b8a7a987a387b2857283a832)) = box12109_12_gram37_run0 := by decide +kernel

private def box12109_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram37_run0.bind (run row12109Orientation.signs 2 0x72414231))).map Grid.toRows)
private def box12109_12_gram37_run32 : Option (Grid 12) := box12109_12_gram37_run32Rows.map Grid.ofRows
private theorem box12109_12_gram37_run32_eq : (box12109_12_gram37_run0.bind (run row12109Orientation.signs 2 0x72414231)) = box12109_12_gram37_run32 := by decide +kernel

private theorem box12109_12_gram37_run : box12109_12_gram33_right.bind (run row12109Orientation.signs 34 0x724142312130329842a742972197438792b6b283928393a2a982b372a832b9a7b8a784a7a98792b6b296a28572a3b283b372a8329271b9a7b8a7a987a387b2857283a832) = box12109_12_gram37_run32 :=
  run_from_eq row12109Orientation.signs 32 2 0x724142312130329842a742972197438792b6b283928393a2a982b372a832b9a7b8a784a7a98792b6b296a28572a3b283b372a8329271b9a7b8a7a987a387b2857283a832 box12109_12_gram37_run0_eq (box12109_12_gram37_run32_eq)

def box12109_12_gram37 : Tree 12 := .close 34 0x724142312130329842a742972197438792b6b283928393a2a982b372a832b9a7b8a784a7a98792b6b296a28572a3b283b372a8329271b9a7b8a7a987a387b2857283a832
private theorem box12109_12_gram37_checked : box12109_12_gram37.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box12109_12_gram37_run (by decide +kernel)

def box12109_12_gram33 : Tree 12 := .split 6 0x728572a3a253a387a8322130 2 8 (-94839057151027) box12109_12_gram34 box12109_12_gram37
private theorem box12109_12_gram33_checked : box12109_12_gram33.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram32_left = true :=
  Tree.checkToFrom_split_eq box12109_12_gram33_run box12109_12_gram33_left_eq box12109_12_gram33_right_eq box12109_12_gram34_checked box12109_12_gram37_checked

private def box12109_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram32_right.bind (run row12109Orientation.signs 3 0x51a4a1322130))).map Grid.toRows)
private def box12109_12_gram38_run0 : Option (Grid 12) := box12109_12_gram38_run0Rows.map Grid.ofRows
private theorem box12109_12_gram38_run0_eq : (box12109_12_gram32_right.bind (run row12109Orientation.signs 3 0x51a4a1322130)) = box12109_12_gram38_run0 := by decide +kernel

private theorem box12109_12_gram38_run : box12109_12_gram32_right.bind (run row12109Orientation.signs 3 0x51a4a1322130) = box12109_12_gram38_run0 :=
  box12109_12_gram38_run0_eq

private def box12109_12_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram38_run0 0 0 2 8 (-94839057151027) false).map Grid.toRows)
private def box12109_12_gram38_left : Option (Grid 12) := box12109_12_gram38_leftRows.map Grid.ofRows
private theorem box12109_12_gram38_left_eq : splitChild? row12109Orientation.signs box12109_12_gram38_run0 0 0 2 8 (-94839057151027) false = box12109_12_gram38_left := by decide +kernel

private def box12109_12_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram38_run0 0 0 2 8 (-94839057151027) true).map Grid.toRows)
private def box12109_12_gram38_right : Option (Grid 12) := box12109_12_gram38_rightRows.map Grid.ofRows
private theorem box12109_12_gram38_right_eq : splitChild? row12109Orientation.signs box12109_12_gram38_run0 0 0 2 8 (-94839057151027) true = box12109_12_gram38_right := by decide +kernel

private def box12109_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram38_left.bind (run row12109Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12109_12_gram39_run0 : Option (Grid 12) := box12109_12_gram39_run0Rows.map Grid.ofRows
private theorem box12109_12_gram39_run0_eq : (box12109_12_gram38_left.bind (run row12109Orientation.signs 1 0x7285)) = box12109_12_gram39_run0 := by decide +kernel

private theorem box12109_12_gram39_run : box12109_12_gram38_left.bind (run row12109Orientation.signs 1 0x7285) = box12109_12_gram39_run0 :=
  box12109_12_gram39_run0_eq

private def box12109_12_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram39_run0 0 0 2 3 (74739319055918) false).map Grid.toRows)
private def box12109_12_gram39_left : Option (Grid 12) := box12109_12_gram39_leftRows.map Grid.ofRows
private theorem box12109_12_gram39_left_eq : splitChild? row12109Orientation.signs box12109_12_gram39_run0 0 0 2 3 (74739319055918) false = box12109_12_gram39_left := by decide +kernel

private def box12109_12_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram39_run0 0 0 2 3 (74739319055918) true).map Grid.toRows)
private def box12109_12_gram39_right : Option (Grid 12) := box12109_12_gram39_rightRows.map Grid.ofRows
private theorem box12109_12_gram39_right_eq : splitChild? row12109Orientation.signs box12109_12_gram39_run0 0 0 2 3 (74739319055918) true = box12109_12_gram39_right := by decide +kernel

private def box12109_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram39_left.bind (run row12109Orientation.signs 7 0x8692927172838152615251322130))).map Grid.toRows)
private def box12109_12_gram40_run0 : Option (Grid 12) := box12109_12_gram40_run0Rows.map Grid.ofRows
private theorem box12109_12_gram40_run0_eq : (box12109_12_gram39_left.bind (run row12109Orientation.signs 7 0x8692927172838152615251322130)) = box12109_12_gram40_run0 := by decide +kernel

private theorem box12109_12_gram40_run : box12109_12_gram39_left.bind (run row12109Orientation.signs 7 0x8692927172838152615251322130) = box12109_12_gram40_run0 :=
  box12109_12_gram40_run0_eq

private def box12109_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram40_run0 0 0 2 8 (-106214206428788) false).map Grid.toRows)
private def box12109_12_gram40_left : Option (Grid 12) := box12109_12_gram40_leftRows.map Grid.ofRows
private theorem box12109_12_gram40_left_eq : splitChild? row12109Orientation.signs box12109_12_gram40_run0 0 0 2 8 (-106214206428788) false = box12109_12_gram40_left := by decide +kernel

private def box12109_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram40_run0 0 0 2 8 (-106214206428788) true).map Grid.toRows)
private def box12109_12_gram40_right : Option (Grid 12) := box12109_12_gram40_rightRows.map Grid.ofRows
private theorem box12109_12_gram40_right_eq : splitChild? row12109Orientation.signs box12109_12_gram40_run0 0 0 2 8 (-106214206428788) true = box12109_12_gram40_right := by decide +kernel

private def box12109_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram40_left.bind (run row12109Orientation.signs 16 0x72917241972192b64296b985958264828452927142714297b285728572838692))).map Grid.toRows)
private def box12109_12_gram41_run0 : Option (Grid 12) := box12109_12_gram41_run0Rows.map Grid.ofRows
private theorem box12109_12_gram41_run0_eq : (box12109_12_gram40_left.bind (run row12109Orientation.signs 16 0x72917241972192b64296b985958264828452927142714297b285728572838692)) = box12109_12_gram41_run0 := by decide +kernel

private theorem box12109_12_gram41_run : box12109_12_gram40_left.bind (run row12109Orientation.signs 16 0x72917241972192b64296b985958264828452927142714297b285728572838692) = box12109_12_gram41_run0 :=
  box12109_12_gram41_run0_eq

def box12109_12_gram41 : Tree 12 := .close 16 0x72917241972192b64296b985958264828452927142714297b285728572838692
private theorem box12109_12_gram41_checked : box12109_12_gram41.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram40_left = true :=
  Tree.checkToFrom_close_eq box12109_12_gram41_run (by decide +kernel)

private def box12109_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram40_right.bind (run row12109Orientation.signs 11 0x742142a7429721966194917472837183918261828132))).map Grid.toRows)
private def box12109_12_gram42_run0 : Option (Grid 12) := box12109_12_gram42_run0Rows.map Grid.ofRows
private theorem box12109_12_gram42_run0_eq : (box12109_12_gram40_right.bind (run row12109Orientation.signs 11 0x742142a7429721966194917472837183918261828132)) = box12109_12_gram42_run0 := by decide +kernel

private theorem box12109_12_gram42_run : box12109_12_gram40_right.bind (run row12109Orientation.signs 11 0x742142a7429721966194917472837183918261828132) = box12109_12_gram42_run0 :=
  box12109_12_gram42_run0_eq

def box12109_12_gram42 : Tree 12 := .close 11 0x742142a7429721966194917472837183918261828132
private theorem box12109_12_gram42_checked : box12109_12_gram42.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram40_right = true :=
  Tree.checkToFrom_close_eq box12109_12_gram42_run (by decide +kernel)

def box12109_12_gram40 : Tree 12 := .split 7 0x8692927172838152615251322130 2 8 (-106214206428788) box12109_12_gram41 box12109_12_gram42
private theorem box12109_12_gram40_checked : box12109_12_gram40.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram39_left = true :=
  Tree.checkToFrom_split_eq box12109_12_gram40_run box12109_12_gram40_left_eq box12109_12_gram40_right_eq box12109_12_gram41_checked box12109_12_gram42_checked

private def box12109_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram39_right.bind (run row12109Orientation.signs 23 0xb286b276b28582548473869292714271724143214296648284524352427142977285869292717521728351322130))).map Grid.toRows)
private def box12109_12_gram43_run0 : Option (Grid 12) := box12109_12_gram43_run0Rows.map Grid.ofRows
private theorem box12109_12_gram43_run0_eq : (box12109_12_gram39_right.bind (run row12109Orientation.signs 23 0xb286b276b28582548473869292714271724143214296648284524352427142977285869292717521728351322130)) = box12109_12_gram43_run0 := by decide +kernel

private theorem box12109_12_gram43_run : box12109_12_gram39_right.bind (run row12109Orientation.signs 23 0xb286b276b28582548473869292714271724143214296648284524352427142977285869292717521728351322130) = box12109_12_gram43_run0 :=
  box12109_12_gram43_run0_eq

def box12109_12_gram43 : Tree 12 := .close 23 0xb286b276b28582548473869292714271724143214296648284524352427142977285869292717521728351322130
private theorem box12109_12_gram43_checked : box12109_12_gram43.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram39_right = true :=
  Tree.checkToFrom_close_eq box12109_12_gram43_run (by decide +kernel)

def box12109_12_gram39 : Tree 12 := .split 1 0x7285 2 3 (74739319055918) box12109_12_gram40 box12109_12_gram43
private theorem box12109_12_gram39_checked : box12109_12_gram39.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram38_left = true :=
  Tree.checkToFrom_split_eq box12109_12_gram39_run box12109_12_gram39_left_eq box12109_12_gram39_right_eq box12109_12_gram40_checked box12109_12_gram43_checked

private def box12109_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram38_right.bind (run row12109Orientation.signs 2 0x72856582))).map Grid.toRows)
private def box12109_12_gram44_run0 : Option (Grid 12) := box12109_12_gram44_run0Rows.map Grid.ofRows
private theorem box12109_12_gram44_run0_eq : (box12109_12_gram38_right.bind (run row12109Orientation.signs 2 0x72856582)) = box12109_12_gram44_run0 := by decide +kernel

private theorem box12109_12_gram44_run : box12109_12_gram38_right.bind (run row12109Orientation.signs 2 0x72856582) = box12109_12_gram44_run0 :=
  box12109_12_gram44_run0_eq

private def box12109_12_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram44_run0 0 0 2 3 (74739319055918) false).map Grid.toRows)
private def box12109_12_gram44_left : Option (Grid 12) := box12109_12_gram44_leftRows.map Grid.ofRows
private theorem box12109_12_gram44_left_eq : splitChild? row12109Orientation.signs box12109_12_gram44_run0 0 0 2 3 (74739319055918) false = box12109_12_gram44_left := by decide +kernel

private def box12109_12_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram44_run0 0 0 2 3 (74739319055918) true).map Grid.toRows)
private def box12109_12_gram44_right : Option (Grid 12) := box12109_12_gram44_rightRows.map Grid.ofRows
private theorem box12109_12_gram44_right_eq : splitChild? row12109Orientation.signs box12109_12_gram44_run0 0 0 2 3 (74739319055918) true = box12109_12_gram44_right := by decide +kernel

private def box12109_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram44_left.bind (run row12109Orientation.signs 9 0x842184a742a742977283a832813292712130))).map Grid.toRows)
private def box12109_12_gram45_run0 : Option (Grid 12) := box12109_12_gram45_run0Rows.map Grid.ofRows
private theorem box12109_12_gram45_run0_eq : (box12109_12_gram44_left.bind (run row12109Orientation.signs 9 0x842184a742a742977283a832813292712130)) = box12109_12_gram45_run0 := by decide +kernel

private theorem box12109_12_gram45_run : box12109_12_gram44_left.bind (run row12109Orientation.signs 9 0x842184a742a742977283a832813292712130) = box12109_12_gram45_run0 :=
  box12109_12_gram45_run0_eq

def box12109_12_gram45 : Tree 12 := .close 9 0x842184a742a742977283a832813292712130
private theorem box12109_12_gram45_checked : box12109_12_gram45.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram44_left = true :=
  Tree.checkToFrom_close_eq box12109_12_gram45_run (by decide +kernel)

private def box12109_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram44_right.bind (run row12109Orientation.signs 20 0x61949174718361829162816286526521619465829182813286928152615251329271728353822130))).map Grid.toRows)
private def box12109_12_gram46_run0 : Option (Grid 12) := box12109_12_gram46_run0Rows.map Grid.ofRows
private theorem box12109_12_gram46_run0_eq : (box12109_12_gram44_right.bind (run row12109Orientation.signs 20 0x61949174718361829162816286526521619465829182813286928152615251329271728353822130)) = box12109_12_gram46_run0 := by decide +kernel

private theorem box12109_12_gram46_run : box12109_12_gram44_right.bind (run row12109Orientation.signs 20 0x61949174718361829162816286526521619465829182813286928152615251329271728353822130) = box12109_12_gram46_run0 :=
  box12109_12_gram46_run0_eq

def box12109_12_gram46 : Tree 12 := .close 20 0x61949174718361829162816286526521619465829182813286928152615251329271728353822130
private theorem box12109_12_gram46_checked : box12109_12_gram46.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram44_right = true :=
  Tree.checkToFrom_close_eq box12109_12_gram46_run (by decide +kernel)

def box12109_12_gram44 : Tree 12 := .split 2 0x72856582 2 3 (74739319055918) box12109_12_gram45 box12109_12_gram46
private theorem box12109_12_gram44_checked : box12109_12_gram44.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram38_right = true :=
  Tree.checkToFrom_split_eq box12109_12_gram44_run box12109_12_gram44_left_eq box12109_12_gram44_right_eq box12109_12_gram45_checked box12109_12_gram46_checked

def box12109_12_gram38 : Tree 12 := .split 3 0x51a4a1322130 2 8 (-94839057151027) box12109_12_gram39 box12109_12_gram44
private theorem box12109_12_gram38_checked : box12109_12_gram38.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram32_right = true :=
  Tree.checkToFrom_split_eq box12109_12_gram38_run box12109_12_gram38_left_eq box12109_12_gram38_right_eq box12109_12_gram39_checked box12109_12_gram44_checked

def box12109_12_gram32 : Tree 12 := .split 2 0xa253a285 2 3 (58688933198765) box12109_12_gram33 box12109_12_gram38
private theorem box12109_12_gram32_checked : box12109_12_gram32.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram31_left = true :=
  Tree.checkToFrom_split_eq box12109_12_gram32_run box12109_12_gram32_left_eq box12109_12_gram32_right_eq box12109_12_gram33_checked box12109_12_gram38_checked

private def box12109_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram31_right.bind (run row12109Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12109_12_gram47_run0 : Option (Grid 12) := box12109_12_gram47_run0Rows.map Grid.ofRows
private theorem box12109_12_gram47_run0_eq : (box12109_12_gram31_right.bind (run row12109Orientation.signs 1 0x4285)) = box12109_12_gram47_run0 := by decide +kernel

private theorem box12109_12_gram47_run : box12109_12_gram31_right.bind (run row12109Orientation.signs 1 0x4285) = box12109_12_gram47_run0 :=
  box12109_12_gram47_run0_eq

private def box12109_12_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram47_run0 0 0 2 3 (58688933198765) false).map Grid.toRows)
private def box12109_12_gram47_left : Option (Grid 12) := box12109_12_gram47_leftRows.map Grid.ofRows
private theorem box12109_12_gram47_left_eq : splitChild? row12109Orientation.signs box12109_12_gram47_run0 0 0 2 3 (58688933198765) false = box12109_12_gram47_left := by decide +kernel

private def box12109_12_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram47_run0 0 0 2 3 (58688933198765) true).map Grid.toRows)
private def box12109_12_gram47_right : Option (Grid 12) := box12109_12_gram47_rightRows.map Grid.ofRows
private theorem box12109_12_gram47_right_eq : splitChild? row12109Orientation.signs box12109_12_gram47_run0 0 0 2 3 (58688933198765) true = box12109_12_gram47_right := by decide +kernel

private def box12109_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram47_left.bind (run row12109Orientation.signs 18 0x21b8b296b1a49283a132813281a9b4a893a8b9a7b8a784a7a987a387a832a132a2532130))).map Grid.toRows)
private def box12109_12_gram48_run0 : Option (Grid 12) := box12109_12_gram48_run0Rows.map Grid.ofRows
private theorem box12109_12_gram48_run0_eq : (box12109_12_gram47_left.bind (run row12109Orientation.signs 18 0x21b8b296b1a49283a132813281a9b4a893a8b9a7b8a784a7a987a387a832a132a2532130)) = box12109_12_gram48_run0 := by decide +kernel

private theorem box12109_12_gram48_run : box12109_12_gram47_left.bind (run row12109Orientation.signs 18 0x21b8b296b1a49283a132813281a9b4a893a8b9a7b8a784a7a987a387a832a132a2532130) = box12109_12_gram48_run0 :=
  box12109_12_gram48_run0_eq

def box12109_12_gram48 : Tree 12 := .close 18 0x21b8b296b1a49283a132813281a9b4a893a8b9a7b8a784a7a987a387a832a132a2532130
private theorem box12109_12_gram48_checked : box12109_12_gram48.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram47_left = true :=
  Tree.checkToFrom_close_eq box12109_12_gram48_run (by decide +kernel)

private def box12109_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram47_right.bind (run row12109Orientation.signs 14 0x21848274728342838143438172818431842143214210813272302130))).map Grid.toRows)
private def box12109_12_gram49_run0 : Option (Grid 12) := box12109_12_gram49_run0Rows.map Grid.ofRows
private theorem box12109_12_gram49_run0_eq : (box12109_12_gram47_right.bind (run row12109Orientation.signs 14 0x21848274728342838143438172818431842143214210813272302130)) = box12109_12_gram49_run0 := by decide +kernel

private theorem box12109_12_gram49_run : box12109_12_gram47_right.bind (run row12109Orientation.signs 14 0x21848274728342838143438172818431842143214210813272302130) = box12109_12_gram49_run0 :=
  box12109_12_gram49_run0_eq

def box12109_12_gram49 : Tree 12 := .close 14 0x21848274728342838143438172818431842143214210813272302130
private theorem box12109_12_gram49_checked : box12109_12_gram49.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram47_right = true :=
  Tree.checkToFrom_close_eq box12109_12_gram49_run (by decide +kernel)

def box12109_12_gram47 : Tree 12 := .split 1 0x4285 2 3 (58688933198765) box12109_12_gram48 box12109_12_gram49
private theorem box12109_12_gram47_checked : box12109_12_gram47.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram31_right = true :=
  Tree.checkToFrom_split_eq box12109_12_gram47_run box12109_12_gram47_left_eq box12109_12_gram47_right_eq box12109_12_gram48_checked box12109_12_gram49_checked

def box12109_12_gram31 : Tree 12 := .split 0 0x0 2 8 (-72088758595504) box12109_12_gram32 box12109_12_gram47
private theorem box12109_12_gram31_checked : box12109_12_gram31.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram30_left = true :=
  Tree.checkToFrom_split_eq box12109_12_gram31_run box12109_12_gram31_left_eq box12109_12_gram31_right_eq box12109_12_gram32_checked box12109_12_gram47_checked

private def box12109_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram30_right.bind (run row12109Orientation.signs 10 0x2130421032102130321021303210213032107230))).map Grid.toRows)
private def box12109_12_gram50_run0 : Option (Grid 12) := box12109_12_gram50_run0Rows.map Grid.ofRows
private theorem box12109_12_gram50_run0_eq : (box12109_12_gram30_right.bind (run row12109Orientation.signs 10 0x2130421032102130321021303210213032107230)) = box12109_12_gram50_run0 := by decide +kernel

private theorem box12109_12_gram50_run : box12109_12_gram30_right.bind (run row12109Orientation.signs 10 0x2130421032102130321021303210213032107230) = box12109_12_gram50_run0 :=
  box12109_12_gram50_run0_eq

private def box12109_12_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram50_run0 0 0 2 8 (-72088758595504) false).map Grid.toRows)
private def box12109_12_gram50_left : Option (Grid 12) := box12109_12_gram50_leftRows.map Grid.ofRows
private theorem box12109_12_gram50_left_eq : splitChild? row12109Orientation.signs box12109_12_gram50_run0 0 0 2 8 (-72088758595504) false = box12109_12_gram50_left := by decide +kernel

private def box12109_12_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram50_run0 0 0 2 8 (-72088758595504) true).map Grid.toRows)
private def box12109_12_gram50_right : Option (Grid 12) := box12109_12_gram50_rightRows.map Grid.ofRows
private theorem box12109_12_gram50_right_eq : splitChild? row12109Orientation.signs box12109_12_gram50_run0 0 0 2 8 (-72088758595504) true = box12109_12_gram50_right := by decide +kernel

private def box12109_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram50_left.bind (run row12109Orientation.signs 3 0x9271b2857283))).map Grid.toRows)
private def box12109_12_gram51_run0 : Option (Grid 12) := box12109_12_gram51_run0Rows.map Grid.ofRows
private theorem box12109_12_gram51_run0_eq : (box12109_12_gram50_left.bind (run row12109Orientation.signs 3 0x9271b2857283)) = box12109_12_gram51_run0 := by decide +kernel

private theorem box12109_12_gram51_run : box12109_12_gram50_left.bind (run row12109Orientation.signs 3 0x9271b2857283) = box12109_12_gram51_run0 :=
  box12109_12_gram51_run0_eq

private def box12109_12_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram51_run0 0 0 2 8 (-94839057151027) false).map Grid.toRows)
private def box12109_12_gram51_left : Option (Grid 12) := box12109_12_gram51_leftRows.map Grid.ofRows
private theorem box12109_12_gram51_left_eq : splitChild? row12109Orientation.signs box12109_12_gram51_run0 0 0 2 8 (-94839057151027) false = box12109_12_gram51_left := by decide +kernel

private def box12109_12_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_12_gram51_run0 0 0 2 8 (-94839057151027) true).map Grid.toRows)
private def box12109_12_gram51_right : Option (Grid 12) := box12109_12_gram51_rightRows.map Grid.ofRows
private theorem box12109_12_gram51_right_eq : splitChild? row12109Orientation.signs box12109_12_gram51_run0 0 0 2 8 (-94839057151027) true = box12109_12_gram51_right := by decide +kernel

private def box12109_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram51_left.bind (run row12109Orientation.signs 8 0x972192b6b985958291729271b2857283))).map Grid.toRows)
private def box12109_12_gram52_run0 : Option (Grid 12) := box12109_12_gram52_run0Rows.map Grid.ofRows
private theorem box12109_12_gram52_run0_eq : (box12109_12_gram51_left.bind (run row12109Orientation.signs 8 0x972192b6b985958291729271b2857283)) = box12109_12_gram52_run0 := by decide +kernel

private theorem box12109_12_gram52_run : box12109_12_gram51_left.bind (run row12109Orientation.signs 8 0x972192b6b985958291729271b2857283) = box12109_12_gram52_run0 :=
  box12109_12_gram52_run0_eq

def box12109_12_gram52 : Tree 12 := .close 8 0x972192b6b985958291729271b2857283
private theorem box12109_12_gram52_checked : box12109_12_gram52.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram51_left = true :=
  Tree.checkToFrom_close_eq box12109_12_gram52_run (by decide +kernel)

private def box12109_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram51_right.bind (run row12109Orientation.signs 15 0x714242717241429772837132729192b6b9859582917292b6b98542859582))).map Grid.toRows)
private def box12109_12_gram53_run0 : Option (Grid 12) := box12109_12_gram53_run0Rows.map Grid.ofRows
private theorem box12109_12_gram53_run0_eq : (box12109_12_gram51_right.bind (run row12109Orientation.signs 15 0x714242717241429772837132729192b6b9859582917292b6b98542859582)) = box12109_12_gram53_run0 := by decide +kernel

private theorem box12109_12_gram53_run : box12109_12_gram51_right.bind (run row12109Orientation.signs 15 0x714242717241429772837132729192b6b9859582917292b6b98542859582) = box12109_12_gram53_run0 :=
  box12109_12_gram53_run0_eq

def box12109_12_gram53 : Tree 12 := .close 15 0x714242717241429772837132729192b6b9859582917292b6b98542859582
private theorem box12109_12_gram53_checked : box12109_12_gram53.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram51_right = true :=
  Tree.checkToFrom_close_eq box12109_12_gram53_run (by decide +kernel)

def box12109_12_gram51 : Tree 12 := .split 3 0x9271b2857283 2 8 (-94839057151027) box12109_12_gram52 box12109_12_gram53
private theorem box12109_12_gram51_checked : box12109_12_gram51.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram50_left = true :=
  Tree.checkToFrom_split_eq box12109_12_gram51_run box12109_12_gram51_left_eq box12109_12_gram51_right_eq box12109_12_gram52_checked box12109_12_gram53_checked

private def box12109_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_12_gram50_right.bind (run row12109Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12109_12_gram54_run0 : Option (Grid 12) := box12109_12_gram54_run0Rows.map Grid.ofRows
private theorem box12109_12_gram54_run0_eq : (box12109_12_gram50_right.bind (run row12109Orientation.signs 8 0x80418431403184214321402142858132)) = box12109_12_gram54_run0 := by decide +kernel

private theorem box12109_12_gram54_run : box12109_12_gram50_right.bind (run row12109Orientation.signs 8 0x80418431403184214321402142858132) = box12109_12_gram54_run0 :=
  box12109_12_gram54_run0_eq

def box12109_12_gram54 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12109_12_gram54_checked : box12109_12_gram54.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram50_right = true :=
  Tree.checkToFrom_close_eq box12109_12_gram54_run (by decide +kernel)

def box12109_12_gram50 : Tree 12 := .split 10 0x2130421032102130321021303210213032107230 2 8 (-72088758595504) box12109_12_gram51 box12109_12_gram54
private theorem box12109_12_gram50_checked : box12109_12_gram50.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram30_right = true :=
  Tree.checkToFrom_split_eq box12109_12_gram50_run box12109_12_gram50_left_eq box12109_12_gram50_right_eq box12109_12_gram51_checked box12109_12_gram54_checked

def box12109_12_gram30 : Tree 12 := .split 1 0x4285 2 3 (90789704913072) box12109_12_gram31 box12109_12_gram50
theorem box12109_12_gram30_checked : box12109_12_gram30.checkToFrom row12109Orientation.signs (fun _ => false) box12109_12_gram0_right = true :=
  Tree.checkToFrom_split_eq box12109_12_gram30_run box12109_12_gram30_left_eq box12109_12_gram30_right_eq box12109_12_gram31_checked box12109_12_gram50_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
