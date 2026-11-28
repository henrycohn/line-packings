module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12109Box14.Bounds

/-! # Gram checks for row 12109 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12109_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram0_right.bind (run row12109Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12109_14_gram36_run0 : Option (Grid 12) := box12109_14_gram36_run0Rows.map Grid.ofRows
private theorem box12109_14_gram36_run0_eq : (box12109_14_gram0_right.bind (run row12109Orientation.signs 1 0x4285)) = box12109_14_gram36_run0 := by decide +kernel

private theorem box12109_14_gram36_run : box12109_14_gram0_right.bind (run row12109Orientation.signs 1 0x4285) = box12109_14_gram36_run0 :=
  box12109_14_gram36_run0_eq

private def box12109_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram36_run0 0 0 2 3 (92434833152021) false).map Grid.toRows)
private def box12109_14_gram36_left : Option (Grid 12) := box12109_14_gram36_leftRows.map Grid.ofRows
private theorem box12109_14_gram36_left_eq : splitChild? row12109Orientation.signs box12109_14_gram36_run0 0 0 2 3 (92434833152021) false = box12109_14_gram36_left := by decide +kernel

private def box12109_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram36_run0 0 0 2 3 (92434833152021) true).map Grid.toRows)
private def box12109_14_gram36_right : Option (Grid 12) := box12109_14_gram36_rightRows.map Grid.ofRows
private theorem box12109_14_gram36_right_eq : splitChild? row12109Orientation.signs box12109_14_gram36_run0 0 0 2 3 (92434833152021) true = box12109_14_gram36_right := by decide +kernel

private theorem box12109_14_gram37_run : box12109_14_gram36_left.bind (run row12109Orientation.signs 0 0x0) = box12109_14_gram36_left :=
  run_from_zero row12109Orientation.signs 0 box12109_14_gram36_left

private def box12109_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram36_left 0 0 2 8 (-73916127129659) false).map Grid.toRows)
private def box12109_14_gram37_left : Option (Grid 12) := box12109_14_gram37_leftRows.map Grid.ofRows
private theorem box12109_14_gram37_left_eq : splitChild? row12109Orientation.signs box12109_14_gram36_left 0 0 2 8 (-73916127129659) false = box12109_14_gram37_left := by decide +kernel

private def box12109_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram36_left 0 0 2 8 (-73916127129659) true).map Grid.toRows)
private def box12109_14_gram37_right : Option (Grid 12) := box12109_14_gram37_rightRows.map Grid.ofRows
private theorem box12109_14_gram37_right_eq : splitChild? row12109Orientation.signs box12109_14_gram36_left 0 0 2 8 (-73916127129659) true = box12109_14_gram37_right := by decide +kernel

private def box12109_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram37_left.bind (run row12109Orientation.signs 1 0xa285))).map Grid.toRows)
private def box12109_14_gram38_run0 : Option (Grid 12) := box12109_14_gram38_run0Rows.map Grid.ofRows
private theorem box12109_14_gram38_run0_eq : (box12109_14_gram37_left.bind (run row12109Orientation.signs 1 0xa285)) = box12109_14_gram38_run0 := by decide +kernel

private theorem box12109_14_gram38_run : box12109_14_gram37_left.bind (run row12109Orientation.signs 1 0xa285) = box12109_14_gram38_run0 :=
  box12109_14_gram38_run0_eq

private def box12109_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram38_run0 0 0 2 3 (60606597705365) false).map Grid.toRows)
private def box12109_14_gram38_left : Option (Grid 12) := box12109_14_gram38_leftRows.map Grid.ofRows
private theorem box12109_14_gram38_left_eq : splitChild? row12109Orientation.signs box12109_14_gram38_run0 0 0 2 3 (60606597705365) false = box12109_14_gram38_left := by decide +kernel

private def box12109_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram38_run0 0 0 2 3 (60606597705365) true).map Grid.toRows)
private def box12109_14_gram38_right : Option (Grid 12) := box12109_14_gram38_rightRows.map Grid.ofRows
private theorem box12109_14_gram38_right_eq : splitChild? row12109Orientation.signs box12109_14_gram38_run0 0 0 2 3 (60606597705365) true = box12109_14_gram38_right := by decide +kernel

private def box12109_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram38_left.bind (run row12109Orientation.signs 3 0x7285a2532130))).map Grid.toRows)
private def box12109_14_gram39_run0 : Option (Grid 12) := box12109_14_gram39_run0Rows.map Grid.ofRows
private theorem box12109_14_gram39_run0_eq : (box12109_14_gram38_left.bind (run row12109Orientation.signs 3 0x7285a2532130)) = box12109_14_gram39_run0 := by decide +kernel

private theorem box12109_14_gram39_run : box12109_14_gram38_left.bind (run row12109Orientation.signs 3 0x7285a2532130) = box12109_14_gram39_run0 :=
  box12109_14_gram39_run0_eq

private def box12109_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram39_run0 0 0 2 8 (-96485009565134) false).map Grid.toRows)
private def box12109_14_gram39_left : Option (Grid 12) := box12109_14_gram39_leftRows.map Grid.ofRows
private theorem box12109_14_gram39_left_eq : splitChild? row12109Orientation.signs box12109_14_gram39_run0 0 0 2 8 (-96485009565134) false = box12109_14_gram39_left := by decide +kernel

private def box12109_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram39_run0 0 0 2 8 (-96485009565134) true).map Grid.toRows)
private def box12109_14_gram39_right : Option (Grid 12) := box12109_14_gram39_rightRows.map Grid.ofRows
private theorem box12109_14_gram39_right_eq : splitChild? row12109Orientation.signs box12109_14_gram39_run0 0 0 2 8 (-96485009565134) true = box12109_14_gram39_right := by decide +kernel

private def box12109_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram39_left.bind (run row12109Orientation.signs 4 0xa387a2857283a832))).map Grid.toRows)
private def box12109_14_gram40_run0 : Option (Grid 12) := box12109_14_gram40_run0Rows.map Grid.ofRows
private theorem box12109_14_gram40_run0_eq : (box12109_14_gram39_left.bind (run row12109Orientation.signs 4 0xa387a2857283a832)) = box12109_14_gram40_run0 := by decide +kernel

private theorem box12109_14_gram40_run : box12109_14_gram39_left.bind (run row12109Orientation.signs 4 0xa387a2857283a832) = box12109_14_gram40_run0 :=
  box12109_14_gram40_run0_eq

private def box12109_14_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram40_run0 0 0 2 3 (44692479982037) false).map Grid.toRows)
private def box12109_14_gram40_left : Option (Grid 12) := box12109_14_gram40_leftRows.map Grid.ofRows
private theorem box12109_14_gram40_left_eq : splitChild? row12109Orientation.signs box12109_14_gram40_run0 0 0 2 3 (44692479982037) false = box12109_14_gram40_left := by decide +kernel

private def box12109_14_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram40_run0 0 0 2 3 (44692479982037) true).map Grid.toRows)
private def box12109_14_gram40_right : Option (Grid 12) := box12109_14_gram40_rightRows.map Grid.ofRows
private theorem box12109_14_gram40_right_eq : splitChild? row12109Orientation.signs box12109_14_gram40_run0 0 0 2 3 (44692479982037) true = box12109_14_gram40_right := by decide +kernel

private def box12109_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram40_left.bind (run row12109Orientation.signs 32 0x72434231431042a7438772a44283843240314310438774a242714031438774a28432428143104210408184a7813281a543a2a832a132513242a7a3874287a285728351a25382a832a1322130))).map Grid.toRows)
private def box12109_14_gram41_run0 : Option (Grid 12) := box12109_14_gram41_run0Rows.map Grid.ofRows
private theorem box12109_14_gram41_run0_eq : (box12109_14_gram40_left.bind (run row12109Orientation.signs 32 0x72434231431042a7438772a44283843240314310438774a242714031438774a28432428143104210408184a7813281a543a2a832a132513242a7a3874287a285728351a25382a832a1322130)) = box12109_14_gram41_run0 := by decide +kernel

private def box12109_14_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram41_run0.bind (run row12109Orientation.signs 6 0x72434231431042a7438772a4))).map Grid.toRows)
private def box12109_14_gram41_run32 : Option (Grid 12) := box12109_14_gram41_run32Rows.map Grid.ofRows
private theorem box12109_14_gram41_run32_eq : (box12109_14_gram41_run0.bind (run row12109Orientation.signs 6 0x72434231431042a7438772a4)) = box12109_14_gram41_run32 := by decide +kernel

private theorem box12109_14_gram41_run : box12109_14_gram40_left.bind (run row12109Orientation.signs 38 0x72434231431042a7438772a44283843240314310438774a242714031438774a28432428143104210408184a7813281a543a2a832a132513242a7a3874287a285728351a25382a832a1322130) = box12109_14_gram41_run32 :=
  run_from_eq row12109Orientation.signs 32 6 0x72434231431042a7438772a44283843240314310438774a242714031438774a28432428143104210408184a7813281a543a2a832a132513242a7a3874287a285728351a25382a832a1322130 box12109_14_gram41_run0_eq (box12109_14_gram41_run32_eq)

def box12109_14_gram41 : Tree 12 := .close 38 0x72434231431042a7438772a44283843240314310438774a242714031438774a28432428143104210408184a7813281a543a2a832a132513242a7a3874287a285728351a25382a832a1322130
private theorem box12109_14_gram41_checked : box12109_14_gram41.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram40_left = true :=
  Tree.checkToFrom_close_eq box12109_14_gram41_run (by decide +kernel)

private def box12109_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram40_right.bind (run row12109Orientation.signs 8 0x42a34273432142a74297728392712130))).map Grid.toRows)
private def box12109_14_gram42_run0 : Option (Grid 12) := box12109_14_gram42_run0Rows.map Grid.ofRows
private theorem box12109_14_gram42_run0_eq : (box12109_14_gram40_right.bind (run row12109Orientation.signs 8 0x42a34273432142a74297728392712130)) = box12109_14_gram42_run0 := by decide +kernel

private theorem box12109_14_gram42_run : box12109_14_gram40_right.bind (run row12109Orientation.signs 8 0x42a34273432142a74297728392712130) = box12109_14_gram42_run0 :=
  box12109_14_gram42_run0_eq

def box12109_14_gram42 : Tree 12 := .close 8 0x42a34273432142a74297728392712130
private theorem box12109_14_gram42_checked : box12109_14_gram42.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram40_right = true :=
  Tree.checkToFrom_close_eq box12109_14_gram42_run (by decide +kernel)

def box12109_14_gram40 : Tree 12 := .split 4 0xa387a2857283a832 2 3 (44692479982037) box12109_14_gram41 box12109_14_gram42
private theorem box12109_14_gram40_checked : box12109_14_gram40.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram39_left = true :=
  Tree.checkToFrom_split_eq box12109_14_gram40_run box12109_14_gram40_left_eq box12109_14_gram40_right_eq box12109_14_gram41_checked box12109_14_gram42_checked

private def box12109_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram39_right.bind (run row12109Orientation.signs 32 0xb296b983b283b382938292b6b296928393a2a982a8329271b9a7a38792b6a28572a3b28391a2a982b372a832a1329271b9a7b8a7a387a18792b6b285a285819472a3b28391a2a982b372a832b9a7b8a784a7a387a18792b6b285a285819472a3b283a982b372a832a1329271b9a7b8a784a7a987a38792b6b285a28572a3b283b372a832b9a7b8a7a987a387b285a28572a3a832b8a7a387a2857283a832))).map Grid.toRows)
private def box12109_14_gram43_run0 : Option (Grid 12) := box12109_14_gram43_run0Rows.map Grid.ofRows
private theorem box12109_14_gram43_run0_eq : (box12109_14_gram39_right.bind (run row12109Orientation.signs 32 0xb296b983b283b382938292b6b296928393a2a982a8329271b9a7a38792b6a28572a3b28391a2a982b372a832a1329271b9a7b8a7a387a18792b6b285a285819472a3b28391a2a982b372a832b9a7b8a784a7a387a18792b6b285a285819472a3b283a982b372a832a1329271b9a7b8a784a7a987a38792b6b285a28572a3b283b372a832b9a7b8a7a987a387b285a28572a3a832b8a7a387a2857283a832)) = box12109_14_gram43_run0 := by decide +kernel

private def box12109_14_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram43_run0.bind (run row12109Orientation.signs 32 0xb296b983b283b382938292b6b296928393a2a982a8329271b9a7a38792b6a28572a3b28391a2a982b372a832a1329271b9a7b8a7a387a18792b6b285a285819472a3b28391a2a982b372a832b9a7b8a784a7a387a18792b6b285a2858194))).map Grid.toRows)
private def box12109_14_gram43_run32 : Option (Grid 12) := box12109_14_gram43_run32Rows.map Grid.ofRows
private theorem box12109_14_gram43_run32_eq : (box12109_14_gram43_run0.bind (run row12109Orientation.signs 32 0xb296b983b283b382938292b6b296928393a2a982a8329271b9a7a38792b6a28572a3b28391a2a982b372a832a1329271b9a7b8a7a387a18792b6b285a285819472a3b28391a2a982b372a832b9a7b8a784a7a387a18792b6b285a2858194)) = box12109_14_gram43_run32 := by decide +kernel

private def box12109_14_gram43_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram43_run32.bind (run row12109Orientation.signs 15 0xb296b983b283b382938292b6b296928393a2a982a8329271b9a7a38792b6))).map Grid.toRows)
private def box12109_14_gram43_run64 : Option (Grid 12) := box12109_14_gram43_run64Rows.map Grid.ofRows
private theorem box12109_14_gram43_run64_eq : (box12109_14_gram43_run32.bind (run row12109Orientation.signs 15 0xb296b983b283b382938292b6b296928393a2a982a8329271b9a7a38792b6)) = box12109_14_gram43_run64 := by decide +kernel

private theorem box12109_14_gram43_run : box12109_14_gram39_right.bind (run row12109Orientation.signs 79 0xb296b983b283b382938292b6b296928393a2a982a8329271b9a7a38792b6a28572a3b28391a2a982b372a832a1329271b9a7b8a7a387a18792b6b285a285819472a3b28391a2a982b372a832b9a7b8a784a7a387a18792b6b285a285819472a3b283a982b372a832a1329271b9a7b8a784a7a987a38792b6b285a28572a3b283b372a832b9a7b8a7a987a387b285a28572a3a832b8a7a387a2857283a832) = box12109_14_gram43_run64 :=
  run_from_eq row12109Orientation.signs 32 47 0xb296b983b283b382938292b6b296928393a2a982a8329271b9a7a38792b6a28572a3b28391a2a982b372a832a1329271b9a7b8a7a387a18792b6b285a285819472a3b28391a2a982b372a832b9a7b8a784a7a387a18792b6b285a285819472a3b283a982b372a832a1329271b9a7b8a784a7a987a38792b6b285a28572a3b283b372a832b9a7b8a7a987a387b285a28572a3a832b8a7a387a2857283a832 box12109_14_gram43_run0_eq (run_from_eq row12109Orientation.signs 32 15 0xb296b983b283b382938292b6b296928393a2a982a8329271b9a7a38792b6a28572a3b28391a2a982b372a832a1329271b9a7b8a7a387a18792b6b285a285819472a3b28391a2a982b372a832b9a7b8a784a7a387a18792b6b285a2858194 box12109_14_gram43_run32_eq (box12109_14_gram43_run64_eq))

def box12109_14_gram43 : Tree 12 := .close 79 0xb296b983b283b382938292b6b296928393a2a982a8329271b9a7a38792b6a28572a3b28391a2a982b372a832a1329271b9a7b8a7a387a18792b6b285a285819472a3b28391a2a982b372a832b9a7b8a784a7a387a18792b6b285a285819472a3b283a982b372a832a1329271b9a7b8a784a7a987a38792b6b285a28572a3b283b372a832b9a7b8a7a987a387b285a28572a3a832b8a7a387a2857283a832
private theorem box12109_14_gram43_checked : box12109_14_gram43.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box12109_14_gram43_run (by decide +kernel)

def box12109_14_gram39 : Tree 12 := .split 3 0x7285a2532130 2 8 (-96485009565134) box12109_14_gram40 box12109_14_gram43
private theorem box12109_14_gram39_checked : box12109_14_gram39.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram38_left = true :=
  Tree.checkToFrom_split_eq box12109_14_gram39_run box12109_14_gram39_left_eq box12109_14_gram39_right_eq box12109_14_gram40_checked box12109_14_gram43_checked

private def box12109_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram38_right.bind (run row12109Orientation.signs 5 0x51a4a1327283a2532130))).map Grid.toRows)
private def box12109_14_gram44_run0 : Option (Grid 12) := box12109_14_gram44_run0Rows.map Grid.ofRows
private theorem box12109_14_gram44_run0_eq : (box12109_14_gram38_right.bind (run row12109Orientation.signs 5 0x51a4a1327283a2532130)) = box12109_14_gram44_run0 := by decide +kernel

private theorem box12109_14_gram44_run : box12109_14_gram38_right.bind (run row12109Orientation.signs 5 0x51a4a1327283a2532130) = box12109_14_gram44_run0 :=
  box12109_14_gram44_run0_eq

private def box12109_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram44_run0 0 0 2 8 (-96485009565134) false).map Grid.toRows)
private def box12109_14_gram44_left : Option (Grid 12) := box12109_14_gram44_leftRows.map Grid.ofRows
private theorem box12109_14_gram44_left_eq : splitChild? row12109Orientation.signs box12109_14_gram44_run0 0 0 2 8 (-96485009565134) false = box12109_14_gram44_left := by decide +kernel

private def box12109_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram44_run0 0 0 2 8 (-96485009565134) true).map Grid.toRows)
private def box12109_14_gram44_right : Option (Grid 12) := box12109_14_gram44_rightRows.map Grid.ofRows
private theorem box12109_14_gram44_right_eq : splitChild? row12109Orientation.signs box12109_14_gram44_run0 0 0 2 8 (-96485009565134) true = box12109_14_gram44_right := by decide +kernel

private def box12109_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram44_left.bind (run row12109Orientation.signs 2 0xb2857285))).map Grid.toRows)
private def box12109_14_gram45_run0 : Option (Grid 12) := box12109_14_gram45_run0Rows.map Grid.ofRows
private theorem box12109_14_gram45_run0_eq : (box12109_14_gram44_left.bind (run row12109Orientation.signs 2 0xb2857285)) = box12109_14_gram45_run0 := by decide +kernel

private theorem box12109_14_gram45_run : box12109_14_gram44_left.bind (run row12109Orientation.signs 2 0xb2857285) = box12109_14_gram45_run0 :=
  box12109_14_gram45_run0_eq

private def box12109_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram45_run0 0 0 2 3 (76520715428693) false).map Grid.toRows)
private def box12109_14_gram45_left : Option (Grid 12) := box12109_14_gram45_leftRows.map Grid.ofRows
private theorem box12109_14_gram45_left_eq : splitChild? row12109Orientation.signs box12109_14_gram45_run0 0 0 2 3 (76520715428693) false = box12109_14_gram45_left := by decide +kernel

private def box12109_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram45_run0 0 0 2 3 (76520715428693) true).map Grid.toRows)
private def box12109_14_gram45_right : Option (Grid 12) := box12109_14_gram45_rightRows.map Grid.ofRows
private theorem box12109_14_gram45_right_eq : splitChild? row12109Orientation.signs box12109_14_gram45_run0 0 0 2 3 (76520715428693) true = box12109_14_gram45_right := by decide +kernel

private def box12109_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram45_left.bind (run row12109Orientation.signs 6 0x728575a99582927172832130))).map Grid.toRows)
private def box12109_14_gram46_run0 : Option (Grid 12) := box12109_14_gram46_run0Rows.map Grid.ofRows
private theorem box12109_14_gram46_run0_eq : (box12109_14_gram45_left.bind (run row12109Orientation.signs 6 0x728575a99582927172832130)) = box12109_14_gram46_run0 := by decide +kernel

private theorem box12109_14_gram46_run : box12109_14_gram45_left.bind (run row12109Orientation.signs 6 0x728575a99582927172832130) = box12109_14_gram46_run0 :=
  box12109_14_gram46_run0_eq

private def box12109_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram46_run0 0 0 2 8 (-107769450782871) false).map Grid.toRows)
private def box12109_14_gram46_left : Option (Grid 12) := box12109_14_gram46_leftRows.map Grid.ofRows
private theorem box12109_14_gram46_left_eq : splitChild? row12109Orientation.signs box12109_14_gram46_run0 0 0 2 8 (-107769450782871) false = box12109_14_gram46_left := by decide +kernel

private def box12109_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram46_run0 0 0 2 8 (-107769450782871) true).map Grid.toRows)
private def box12109_14_gram46_right : Option (Grid 12) := box12109_14_gram46_rightRows.map Grid.ofRows
private theorem box12109_14_gram46_right_eq : splitChild? row12109Orientation.signs box12109_14_gram46_run0 0 0 2 8 (-107769450782871) true = box12109_14_gram46_right := by decide +kernel

private def box12109_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram46_left.bind (run row12109Orientation.signs 32 0x71427132429792b672b6b98572439582927172417621432142967285619443a2648291728452427175a9429772858692958261525132927175a9b285728395825382))).map Grid.toRows)
private def box12109_14_gram47_run0 : Option (Grid 12) := box12109_14_gram47_run0Rows.map Grid.ofRows
private theorem box12109_14_gram47_run0_eq : (box12109_14_gram46_left.bind (run row12109Orientation.signs 32 0x71427132429792b672b6b98572439582927172417621432142967285619443a2648291728452427175a9429772858692958261525132927175a9b285728395825382)) = box12109_14_gram47_run0 := by decide +kernel

private def box12109_14_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram47_run0.bind (run row12109Orientation.signs 1 0x7142))).map Grid.toRows)
private def box12109_14_gram47_run32 : Option (Grid 12) := box12109_14_gram47_run32Rows.map Grid.ofRows
private theorem box12109_14_gram47_run32_eq : (box12109_14_gram47_run0.bind (run row12109Orientation.signs 1 0x7142)) = box12109_14_gram47_run32 := by decide +kernel

private theorem box12109_14_gram47_run : box12109_14_gram46_left.bind (run row12109Orientation.signs 33 0x71427132429792b672b6b98572439582927172417621432142967285619443a2648291728452427175a9429772858692958261525132927175a9b285728395825382) = box12109_14_gram47_run32 :=
  run_from_eq row12109Orientation.signs 32 1 0x71427132429792b672b6b98572439582927172417621432142967285619443a2648291728452427175a9429772858692958261525132927175a9b285728395825382 box12109_14_gram47_run0_eq (box12109_14_gram47_run32_eq)

def box12109_14_gram47 : Tree 12 := .close 33 0x71427132429792b672b6b98572439582927172417621432142967285619443a2648291728452427175a9429772858692958261525132927175a9b285728395825382
private theorem box12109_14_gram47_checked : box12109_14_gram47.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram46_left = true :=
  Tree.checkToFrom_close_eq box12109_14_gram47_run (by decide +kernel)

private def box12109_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram46_right.bind (run row12109Orientation.signs 6 0x42717241742142a742977283))).map Grid.toRows)
private def box12109_14_gram48_run0 : Option (Grid 12) := box12109_14_gram48_run0Rows.map Grid.ofRows
private theorem box12109_14_gram48_run0_eq : (box12109_14_gram46_right.bind (run row12109Orientation.signs 6 0x42717241742142a742977283)) = box12109_14_gram48_run0 := by decide +kernel

private theorem box12109_14_gram48_run : box12109_14_gram46_right.bind (run row12109Orientation.signs 6 0x42717241742142a742977283) = box12109_14_gram48_run0 :=
  box12109_14_gram48_run0_eq

def box12109_14_gram48 : Tree 12 := .close 6 0x42717241742142a742977283
private theorem box12109_14_gram48_checked : box12109_14_gram48.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box12109_14_gram48_run (by decide +kernel)

def box12109_14_gram46 : Tree 12 := .split 6 0x728575a99582927172832130 2 8 (-107769450782871) box12109_14_gram47 box12109_14_gram48
private theorem box12109_14_gram46_checked : box12109_14_gram46.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram45_left = true :=
  Tree.checkToFrom_split_eq box12109_14_gram46_run box12109_14_gram46_left_eq box12109_14_gram46_right_eq box12109_14_gram47_checked box12109_14_gram48_checked

private def box12109_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram45_right.bind (run row12109Orientation.signs 32 0x7192917297427142713292714271724192b672b6b98542858473958292717241762143214296619443a26482917284524271429772858692927175217283615251322130))).map Grid.toRows)
private def box12109_14_gram49_run0 : Option (Grid 12) := box12109_14_gram49_run0Rows.map Grid.ofRows
private theorem box12109_14_gram49_run0_eq : (box12109_14_gram45_right.bind (run row12109Orientation.signs 32 0x7192917297427142713292714271724192b672b6b98542858473958292717241762143214296619443a26482917284524271429772858692927175217283615251322130)) = box12109_14_gram49_run0 := by decide +kernel

private def box12109_14_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram49_run0.bind (run row12109Orientation.signs 2 0x71929172))).map Grid.toRows)
private def box12109_14_gram49_run32 : Option (Grid 12) := box12109_14_gram49_run32Rows.map Grid.ofRows
private theorem box12109_14_gram49_run32_eq : (box12109_14_gram49_run0.bind (run row12109Orientation.signs 2 0x71929172)) = box12109_14_gram49_run32 := by decide +kernel

private theorem box12109_14_gram49_run : box12109_14_gram45_right.bind (run row12109Orientation.signs 34 0x7192917297427142713292714271724192b672b6b98542858473958292717241762143214296619443a26482917284524271429772858692927175217283615251322130) = box12109_14_gram49_run32 :=
  run_from_eq row12109Orientation.signs 32 2 0x7192917297427142713292714271724192b672b6b98542858473958292717241762143214296619443a26482917284524271429772858692927175217283615251322130 box12109_14_gram49_run0_eq (box12109_14_gram49_run32_eq)

def box12109_14_gram49 : Tree 12 := .close 34 0x7192917297427142713292714271724192b672b6b98542858473958292717241762143214296619443a26482917284524271429772858692927175217283615251322130
private theorem box12109_14_gram49_checked : box12109_14_gram49.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram45_right = true :=
  Tree.checkToFrom_close_eq box12109_14_gram49_run (by decide +kernel)

def box12109_14_gram45 : Tree 12 := .split 2 0xb2857285 2 3 (76520715428693) box12109_14_gram46 box12109_14_gram49
private theorem box12109_14_gram45_checked : box12109_14_gram45.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram44_left = true :=
  Tree.checkToFrom_split_eq box12109_14_gram45_run box12109_14_gram45_left_eq box12109_14_gram45_right_eq box12109_14_gram46_checked box12109_14_gram49_checked

private def box12109_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram44_right.bind (run row12109Orientation.signs 1 0x7285))).map Grid.toRows)
private def box12109_14_gram50_run0 : Option (Grid 12) := box12109_14_gram50_run0Rows.map Grid.ofRows
private theorem box12109_14_gram50_run0_eq : (box12109_14_gram44_right.bind (run row12109Orientation.signs 1 0x7285)) = box12109_14_gram50_run0 := by decide +kernel

private theorem box12109_14_gram50_run : box12109_14_gram44_right.bind (run row12109Orientation.signs 1 0x7285) = box12109_14_gram50_run0 :=
  box12109_14_gram50_run0_eq

private def box12109_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram50_run0 0 0 2 3 (76520715428693) false).map Grid.toRows)
private def box12109_14_gram50_left : Option (Grid 12) := box12109_14_gram50_leftRows.map Grid.ofRows
private theorem box12109_14_gram50_left_eq : splitChild? row12109Orientation.signs box12109_14_gram50_run0 0 0 2 3 (76520715428693) false = box12109_14_gram50_left := by decide +kernel

private def box12109_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram50_run0 0 0 2 3 (76520715428693) true).map Grid.toRows)
private def box12109_14_gram50_right : Option (Grid 12) := box12109_14_gram50_rightRows.map Grid.ofRows
private theorem box12109_14_gram50_right_eq : splitChild? row12109Orientation.signs box12109_14_gram50_run0 0 0 2 3 (76520715428693) true = box12109_14_gram50_right := by decide +kernel

private def box12109_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram50_left.bind (run row12109Orientation.signs 9 0x842184a742a742977283a832813292712130))).map Grid.toRows)
private def box12109_14_gram51_run0 : Option (Grid 12) := box12109_14_gram51_run0Rows.map Grid.ofRows
private theorem box12109_14_gram51_run0_eq : (box12109_14_gram50_left.bind (run row12109Orientation.signs 9 0x842184a742a742977283a832813292712130)) = box12109_14_gram51_run0 := by decide +kernel

private theorem box12109_14_gram51_run : box12109_14_gram50_left.bind (run row12109Orientation.signs 9 0x842184a742a742977283a832813292712130) = box12109_14_gram51_run0 :=
  box12109_14_gram51_run0_eq

def box12109_14_gram51 : Tree 12 := .close 9 0x842184a742a742977283a832813292712130
private theorem box12109_14_gram51_checked : box12109_14_gram51.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram50_left = true :=
  Tree.checkToFrom_close_eq box12109_14_gram51_run (by decide +kernel)

private def box12109_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram50_right.bind (run row12109Orientation.signs 5 0x728575a9958292712130))).map Grid.toRows)
private def box12109_14_gram52_run0 : Option (Grid 12) := box12109_14_gram52_run0Rows.map Grid.ofRows
private theorem box12109_14_gram52_run0_eq : (box12109_14_gram50_right.bind (run row12109Orientation.signs 5 0x728575a9958292712130)) = box12109_14_gram52_run0 := by decide +kernel

private theorem box12109_14_gram52_run : box12109_14_gram50_right.bind (run row12109Orientation.signs 5 0x728575a9958292712130) = box12109_14_gram52_run0 :=
  box12109_14_gram52_run0_eq

private def box12109_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram52_run0 0 0 2 8 (-85200568347397) false).map Grid.toRows)
private def box12109_14_gram52_left : Option (Grid 12) := box12109_14_gram52_leftRows.map Grid.ofRows
private theorem box12109_14_gram52_left_eq : splitChild? row12109Orientation.signs box12109_14_gram52_run0 0 0 2 8 (-85200568347397) false = box12109_14_gram52_left := by decide +kernel

private def box12109_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram52_run0 0 0 2 8 (-85200568347397) true).map Grid.toRows)
private def box12109_14_gram52_right : Option (Grid 12) := box12109_14_gram52_rightRows.map Grid.ofRows
private theorem box12109_14_gram52_right_eq : splitChild? row12109Orientation.signs box12109_14_gram52_run0 0 0 2 8 (-85200568347397) true = box12109_14_gram52_right := by decide +kernel

private def box12109_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram52_left.bind (run row12109Orientation.signs 13 0x724142a742977283718381329271813072857583728353828032))).map Grid.toRows)
private def box12109_14_gram53_run0 : Option (Grid 12) := box12109_14_gram53_run0Rows.map Grid.ofRows
private theorem box12109_14_gram53_run0_eq : (box12109_14_gram52_left.bind (run row12109Orientation.signs 13 0x724142a742977283718381329271813072857583728353828032)) = box12109_14_gram53_run0 := by decide +kernel

private theorem box12109_14_gram53_run : box12109_14_gram52_left.bind (run row12109Orientation.signs 13 0x724142a742977283718381329271813072857583728353828032) = box12109_14_gram53_run0 :=
  box12109_14_gram53_run0_eq

def box12109_14_gram53 : Tree 12 := .close 13 0x724142a742977283718381329271813072857583728353828032
private theorem box12109_14_gram53_checked : box12109_14_gram53.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram52_left = true :=
  Tree.checkToFrom_close_eq box12109_14_gram53_run (by decide +kernel)

private def box12109_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram52_right.bind (run row12109Orientation.signs 6 0x742142a74297728371838132))).map Grid.toRows)
private def box12109_14_gram54_run0 : Option (Grid 12) := box12109_14_gram54_run0Rows.map Grid.ofRows
private theorem box12109_14_gram54_run0_eq : (box12109_14_gram52_right.bind (run row12109Orientation.signs 6 0x742142a74297728371838132)) = box12109_14_gram54_run0 := by decide +kernel

private theorem box12109_14_gram54_run : box12109_14_gram52_right.bind (run row12109Orientation.signs 6 0x742142a74297728371838132) = box12109_14_gram54_run0 :=
  box12109_14_gram54_run0_eq

def box12109_14_gram54 : Tree 12 := .close 6 0x742142a74297728371838132
private theorem box12109_14_gram54_checked : box12109_14_gram54.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box12109_14_gram54_run (by decide +kernel)

def box12109_14_gram52 : Tree 12 := .split 5 0x728575a9958292712130 2 8 (-85200568347397) box12109_14_gram53 box12109_14_gram54
private theorem box12109_14_gram52_checked : box12109_14_gram52.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box12109_14_gram52_run box12109_14_gram52_left_eq box12109_14_gram52_right_eq box12109_14_gram53_checked box12109_14_gram54_checked

def box12109_14_gram50 : Tree 12 := .split 1 0x7285 2 3 (76520715428693) box12109_14_gram51 box12109_14_gram52
private theorem box12109_14_gram50_checked : box12109_14_gram50.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram44_right = true :=
  Tree.checkToFrom_split_eq box12109_14_gram50_run box12109_14_gram50_left_eq box12109_14_gram50_right_eq box12109_14_gram51_checked box12109_14_gram52_checked

def box12109_14_gram44 : Tree 12 := .split 5 0x51a4a1327283a2532130 2 8 (-96485009565134) box12109_14_gram45 box12109_14_gram50
private theorem box12109_14_gram44_checked : box12109_14_gram44.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram38_right = true :=
  Tree.checkToFrom_split_eq box12109_14_gram44_run box12109_14_gram44_left_eq box12109_14_gram44_right_eq box12109_14_gram45_checked box12109_14_gram50_checked

def box12109_14_gram38 : Tree 12 := .split 1 0xa285 2 3 (60606597705365) box12109_14_gram39 box12109_14_gram44
private theorem box12109_14_gram38_checked : box12109_14_gram38.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box12109_14_gram38_run box12109_14_gram38_left_eq box12109_14_gram38_right_eq box12109_14_gram39_checked box12109_14_gram44_checked

private def box12109_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram37_right.bind (run row12109Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12109_14_gram55_run0 : Option (Grid 12) := box12109_14_gram55_run0Rows.map Grid.ofRows
private theorem box12109_14_gram55_run0_eq : (box12109_14_gram37_right.bind (run row12109Orientation.signs 1 0x4285)) = box12109_14_gram55_run0 := by decide +kernel

private theorem box12109_14_gram55_run : box12109_14_gram37_right.bind (run row12109Orientation.signs 1 0x4285) = box12109_14_gram55_run0 :=
  box12109_14_gram55_run0_eq

private def box12109_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram55_run0 0 0 2 3 (60606597705365) false).map Grid.toRows)
private def box12109_14_gram55_left : Option (Grid 12) := box12109_14_gram55_leftRows.map Grid.ofRows
private theorem box12109_14_gram55_left_eq : splitChild? row12109Orientation.signs box12109_14_gram55_run0 0 0 2 3 (60606597705365) false = box12109_14_gram55_left := by decide +kernel

private def box12109_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram55_run0 0 0 2 3 (60606597705365) true).map Grid.toRows)
private def box12109_14_gram55_right : Option (Grid 12) := box12109_14_gram55_rightRows.map Grid.ofRows
private theorem box12109_14_gram55_right_eq : splitChild? row12109Orientation.signs box12109_14_gram55_run0 0 0 2 3 (60606597705365) true = box12109_14_gram55_right := by decide +kernel

private def box12109_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram55_left.bind (run row12109Orientation.signs 22 0x321032b821b8b3a8b296b1a49283a832813281a9b4a893a8b9a7b8a784a7a987a387a187a832a132a2532130))).map Grid.toRows)
private def box12109_14_gram56_run0 : Option (Grid 12) := box12109_14_gram56_run0Rows.map Grid.ofRows
private theorem box12109_14_gram56_run0_eq : (box12109_14_gram55_left.bind (run row12109Orientation.signs 22 0x321032b821b8b3a8b296b1a49283a832813281a9b4a893a8b9a7b8a784a7a987a387a187a832a132a2532130)) = box12109_14_gram56_run0 := by decide +kernel

private theorem box12109_14_gram56_run : box12109_14_gram55_left.bind (run row12109Orientation.signs 22 0x321032b821b8b3a8b296b1a49283a832813281a9b4a893a8b9a7b8a784a7a987a387a187a832a132a2532130) = box12109_14_gram56_run0 :=
  box12109_14_gram56_run0_eq

def box12109_14_gram56 : Tree 12 := .close 22 0x321032b821b8b3a8b296b1a49283a832813281a9b4a893a8b9a7b8a784a7a987a387a187a832a132a2532130
private theorem box12109_14_gram56_checked : box12109_14_gram56.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram55_left = true :=
  Tree.checkToFrom_close_eq box12109_14_gram56_run (by decide +kernel)

private def box12109_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram55_right.bind (run row12109Orientation.signs 14 0x21838142428384538143843243214210428584734031432142102130))).map Grid.toRows)
private def box12109_14_gram57_run0 : Option (Grid 12) := box12109_14_gram57_run0Rows.map Grid.ofRows
private theorem box12109_14_gram57_run0_eq : (box12109_14_gram55_right.bind (run row12109Orientation.signs 14 0x21838142428384538143843243214210428584734031432142102130)) = box12109_14_gram57_run0 := by decide +kernel

private theorem box12109_14_gram57_run : box12109_14_gram55_right.bind (run row12109Orientation.signs 14 0x21838142428384538143843243214210428584734031432142102130) = box12109_14_gram57_run0 :=
  box12109_14_gram57_run0_eq

def box12109_14_gram57 : Tree 12 := .close 14 0x21838142428384538143843243214210428584734031432142102130
private theorem box12109_14_gram57_checked : box12109_14_gram57.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram55_right = true :=
  Tree.checkToFrom_close_eq box12109_14_gram57_run (by decide +kernel)

def box12109_14_gram55 : Tree 12 := .split 1 0x4285 2 3 (60606597705365) box12109_14_gram56 box12109_14_gram57
private theorem box12109_14_gram55_checked : box12109_14_gram55.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box12109_14_gram55_run box12109_14_gram55_left_eq box12109_14_gram55_right_eq box12109_14_gram56_checked box12109_14_gram57_checked

def box12109_14_gram37 : Tree 12 := .split 0 0x0 2 8 (-73916127129659) box12109_14_gram38 box12109_14_gram55
private theorem box12109_14_gram37_checked : box12109_14_gram37.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box12109_14_gram37_run box12109_14_gram37_left_eq box12109_14_gram37_right_eq box12109_14_gram38_checked box12109_14_gram55_checked

private def box12109_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram36_right.bind (run row12109Orientation.signs 11 0x51322130421032102130321021303210425372302130))).map Grid.toRows)
private def box12109_14_gram58_run0 : Option (Grid 12) := box12109_14_gram58_run0Rows.map Grid.ofRows
private theorem box12109_14_gram58_run0_eq : (box12109_14_gram36_right.bind (run row12109Orientation.signs 11 0x51322130421032102130321021303210425372302130)) = box12109_14_gram58_run0 := by decide +kernel

private theorem box12109_14_gram58_run : box12109_14_gram36_right.bind (run row12109Orientation.signs 11 0x51322130421032102130321021303210425372302130) = box12109_14_gram58_run0 :=
  box12109_14_gram58_run0_eq

private def box12109_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram58_run0 0 0 2 8 (-73916127129659) false).map Grid.toRows)
private def box12109_14_gram58_left : Option (Grid 12) := box12109_14_gram58_leftRows.map Grid.ofRows
private theorem box12109_14_gram58_left_eq : splitChild? row12109Orientation.signs box12109_14_gram58_run0 0 0 2 8 (-73916127129659) false = box12109_14_gram58_left := by decide +kernel

private def box12109_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram58_run0 0 0 2 8 (-73916127129659) true).map Grid.toRows)
private def box12109_14_gram58_right : Option (Grid 12) := box12109_14_gram58_rightRows.map Grid.ofRows
private theorem box12109_14_gram58_right_eq : splitChild? row12109Orientation.signs box12109_14_gram58_run0 0 0 2 8 (-73916127129659) true = box12109_14_gram58_right := by decide +kernel

private def box12109_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram58_left.bind (run row12109Orientation.signs 3 0x429792717283))).map Grid.toRows)
private def box12109_14_gram59_run0 : Option (Grid 12) := box12109_14_gram59_run0Rows.map Grid.ofRows
private theorem box12109_14_gram59_run0_eq : (box12109_14_gram58_left.bind (run row12109Orientation.signs 3 0x429792717283)) = box12109_14_gram59_run0 := by decide +kernel

private theorem box12109_14_gram59_run : box12109_14_gram58_left.bind (run row12109Orientation.signs 3 0x429792717283) = box12109_14_gram59_run0 :=
  box12109_14_gram59_run0_eq

private def box12109_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram59_run0 0 0 2 8 (-96485009565134) false).map Grid.toRows)
private def box12109_14_gram59_left : Option (Grid 12) := box12109_14_gram59_leftRows.map Grid.ofRows
private theorem box12109_14_gram59_left_eq : splitChild? row12109Orientation.signs box12109_14_gram59_run0 0 0 2 8 (-96485009565134) false = box12109_14_gram59_left := by decide +kernel

private def box12109_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram59_run0 0 0 2 8 (-96485009565134) true).map Grid.toRows)
private def box12109_14_gram59_right : Option (Grid 12) := box12109_14_gram59_rightRows.map Grid.ofRows
private theorem box12109_14_gram59_right_eq : splitChild? row12109Orientation.signs box12109_14_gram59_run0 0 0 2 8 (-96485009565134) true = box12109_14_gram59_right := by decide +kernel

private def box12109_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram59_left.bind (run row12109Orientation.signs 24 0xb286b27686b5b28586948254847364828652845242717241652143214296619464829172845243525142427172838692))).map Grid.toRows)
private def box12109_14_gram60_run0 : Option (Grid 12) := box12109_14_gram60_run0Rows.map Grid.ofRows
private theorem box12109_14_gram60_run0_eq : (box12109_14_gram59_left.bind (run row12109Orientation.signs 24 0xb286b27686b5b28586948254847364828652845242717241652143214296619464829172845243525142427172838692)) = box12109_14_gram60_run0 := by decide +kernel

private theorem box12109_14_gram60_run : box12109_14_gram59_left.bind (run row12109Orientation.signs 24 0xb286b27686b5b28586948254847364828652845242717241652143214296619464829172845243525142427172838692) = box12109_14_gram60_run0 :=
  box12109_14_gram60_run0_eq

def box12109_14_gram60 : Tree 12 := .close 24 0xb286b27686b5b28586948254847364828652845242717241652143214296619464829172845243525142427172838692
private theorem box12109_14_gram60_checked : box12109_14_gram60.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram59_left = true :=
  Tree.checkToFrom_close_eq box12109_14_gram60_run (by decide +kernel)

private def box12109_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram59_right.bind (run row12109Orientation.signs 1 0x4285))).map Grid.toRows)
private def box12109_14_gram61_run0 : Option (Grid 12) := box12109_14_gram61_run0Rows.map Grid.ofRows
private theorem box12109_14_gram61_run0_eq : (box12109_14_gram59_right.bind (run row12109Orientation.signs 1 0x4285)) = box12109_14_gram61_run0 := by decide +kernel

private theorem box12109_14_gram61_run : box12109_14_gram59_right.bind (run row12109Orientation.signs 1 0x4285) = box12109_14_gram61_run0 :=
  box12109_14_gram61_run0_eq

private def box12109_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram61_run0 0 0 2 8 (-85200568347397) false).map Grid.toRows)
private def box12109_14_gram61_left : Option (Grid 12) := box12109_14_gram61_leftRows.map Grid.ofRows
private theorem box12109_14_gram61_left_eq : splitChild? row12109Orientation.signs box12109_14_gram61_run0 0 0 2 8 (-85200568347397) false = box12109_14_gram61_left := by decide +kernel

private def box12109_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12109Orientation.signs box12109_14_gram61_run0 0 0 2 8 (-85200568347397) true).map Grid.toRows)
private def box12109_14_gram61_right : Option (Grid 12) := box12109_14_gram61_rightRows.map Grid.ofRows
private theorem box12109_14_gram61_right_eq : splitChild? row12109Orientation.signs box12109_14_gram61_run0 0 0 2 8 (-85200568347397) true = box12109_14_gram61_right := by decide +kernel

private def box12109_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram61_left.bind (run row12109Orientation.signs 8 0x32414387429664828452427172838692))).map Grid.toRows)
private def box12109_14_gram62_run0 : Option (Grid 12) := box12109_14_gram62_run0Rows.map Grid.ofRows
private theorem box12109_14_gram62_run0_eq : (box12109_14_gram61_left.bind (run row12109Orientation.signs 8 0x32414387429664828452427172838692)) = box12109_14_gram62_run0 := by decide +kernel

private theorem box12109_14_gram62_run : box12109_14_gram61_left.bind (run row12109Orientation.signs 8 0x32414387429664828452427172838692) = box12109_14_gram62_run0 :=
  box12109_14_gram62_run0_eq

def box12109_14_gram62 : Tree 12 := .close 8 0x32414387429664828452427172838692
private theorem box12109_14_gram62_checked : box12109_14_gram62.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram61_left = true :=
  Tree.checkToFrom_close_eq box12109_14_gram62_run (by decide +kernel)

private def box12109_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram61_right.bind (run row12109Orientation.signs 8 0x42717241723171838132813042858032))).map Grid.toRows)
private def box12109_14_gram63_run0 : Option (Grid 12) := box12109_14_gram63_run0Rows.map Grid.ofRows
private theorem box12109_14_gram63_run0_eq : (box12109_14_gram61_right.bind (run row12109Orientation.signs 8 0x42717241723171838132813042858032)) = box12109_14_gram63_run0 := by decide +kernel

private theorem box12109_14_gram63_run : box12109_14_gram61_right.bind (run row12109Orientation.signs 8 0x42717241723171838132813042858032) = box12109_14_gram63_run0 :=
  box12109_14_gram63_run0_eq

def box12109_14_gram63 : Tree 12 := .close 8 0x42717241723171838132813042858032
private theorem box12109_14_gram63_checked : box12109_14_gram63.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram61_right = true :=
  Tree.checkToFrom_close_eq box12109_14_gram63_run (by decide +kernel)

def box12109_14_gram61 : Tree 12 := .split 1 0x4285 2 8 (-85200568347397) box12109_14_gram62 box12109_14_gram63
private theorem box12109_14_gram61_checked : box12109_14_gram61.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram59_right = true :=
  Tree.checkToFrom_split_eq box12109_14_gram61_run box12109_14_gram61_left_eq box12109_14_gram61_right_eq box12109_14_gram62_checked box12109_14_gram63_checked

def box12109_14_gram59 : Tree 12 := .split 3 0x429792717283 2 8 (-96485009565134) box12109_14_gram60 box12109_14_gram61
private theorem box12109_14_gram59_checked : box12109_14_gram59.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram58_left = true :=
  Tree.checkToFrom_split_eq box12109_14_gram59_run box12109_14_gram59_left_eq box12109_14_gram59_right_eq box12109_14_gram60_checked box12109_14_gram61_checked

private def box12109_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12109_14_gram58_right.bind (run row12109Orientation.signs 8 0x80418431403184214321402142858132))).map Grid.toRows)
private def box12109_14_gram64_run0 : Option (Grid 12) := box12109_14_gram64_run0Rows.map Grid.ofRows
private theorem box12109_14_gram64_run0_eq : (box12109_14_gram58_right.bind (run row12109Orientation.signs 8 0x80418431403184214321402142858132)) = box12109_14_gram64_run0 := by decide +kernel

private theorem box12109_14_gram64_run : box12109_14_gram58_right.bind (run row12109Orientation.signs 8 0x80418431403184214321402142858132) = box12109_14_gram64_run0 :=
  box12109_14_gram64_run0_eq

def box12109_14_gram64 : Tree 12 := .close 8 0x80418431403184214321402142858132
private theorem box12109_14_gram64_checked : box12109_14_gram64.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box12109_14_gram64_run (by decide +kernel)

def box12109_14_gram58 : Tree 12 := .split 11 0x51322130421032102130321021303210425372302130 2 8 (-73916127129659) box12109_14_gram59 box12109_14_gram64
private theorem box12109_14_gram58_checked : box12109_14_gram58.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram36_right = true :=
  Tree.checkToFrom_split_eq box12109_14_gram58_run box12109_14_gram58_left_eq box12109_14_gram58_right_eq box12109_14_gram59_checked box12109_14_gram64_checked

def box12109_14_gram36 : Tree 12 := .split 1 0x4285 2 3 (92434833152021) box12109_14_gram37 box12109_14_gram58
theorem box12109_14_gram36_checked : box12109_14_gram36.checkToFrom row12109Orientation.signs (fun _ => false) box12109_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box12109_14_gram36_run box12109_14_gram36_left_eq box12109_14_gram36_right_eq box12109_14_gram37_checked box12109_14_gram58_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
