module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_8_gram1034_run : box27686_8_gram978_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram978_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram978_right

private def box27686_8_gram1034_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram978_right 0 0 1 7 (-88212139083269) false).map Grid.toRows)
private def box27686_8_gram1034_left : Option (Grid 12) := box27686_8_gram1034_leftRows.map Grid.ofRows
private theorem box27686_8_gram1034_left_eq : splitChild? row27686Orientation.signs box27686_8_gram978_right 0 0 1 7 (-88212139083269) false = box27686_8_gram1034_left := by decide +kernel

private def box27686_8_gram1034_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram978_right 0 0 1 7 (-88212139083269) true).map Grid.toRows)
private def box27686_8_gram1034_right : Option (Grid 12) := box27686_8_gram1034_rightRows.map Grid.ofRows
private theorem box27686_8_gram1034_right_eq : splitChild? row27686Orientation.signs box27686_8_gram978_right 0 0 1 7 (-88212139083269) true = box27686_8_gram1034_right := by decide +kernel

private def box27686_8_gram1035_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1034_left.bind (run row27686Orientation.signs 5 0x71a5a175719491737531))).map Grid.toRows)
private def box27686_8_gram1035_run0 : Option (Grid 12) := box27686_8_gram1035_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1035_run0_eq : (box27686_8_gram1034_left.bind (run row27686Orientation.signs 5 0x71a5a175719491737531)) = box27686_8_gram1035_run0 := by decide +kernel

private theorem box27686_8_gram1035_run : box27686_8_gram1034_left.bind (run row27686Orientation.signs 5 0x71a5a175719491737531) = box27686_8_gram1035_run0 :=
  box27686_8_gram1035_run0_eq

def box27686_8_gram1035 : Tree 12 := .close 5 0x71a5a175719491737531
private theorem box27686_8_gram1035_checked : box27686_8_gram1035.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1034_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram1035_run (by decide +kernel)

private theorem box27686_8_gram1036_run : box27686_8_gram1034_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram1034_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram1034_right

private def box27686_8_gram1036_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1034_right 0 0 3 7 (157253478608355) false).map Grid.toRows)
private def box27686_8_gram1036_left : Option (Grid 12) := box27686_8_gram1036_leftRows.map Grid.ofRows
private theorem box27686_8_gram1036_left_eq : splitChild? row27686Orientation.signs box27686_8_gram1034_right 0 0 3 7 (157253478608355) false = box27686_8_gram1036_left := by decide +kernel

private def box27686_8_gram1036_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1034_right 0 0 3 7 (157253478608355) true).map Grid.toRows)
private def box27686_8_gram1036_right : Option (Grid 12) := box27686_8_gram1036_rightRows.map Grid.ofRows
private theorem box27686_8_gram1036_right_eq : splitChild? row27686Orientation.signs box27686_8_gram1034_right 0 0 3 7 (157253478608355) true = box27686_8_gram1036_right := by decide +kernel

private theorem box27686_8_gram1037_run : box27686_8_gram1036_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram1036_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram1036_left

private def box27686_8_gram1037_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1036_left 0 0 1 10 (158563993521760) false).map Grid.toRows)
private def box27686_8_gram1037_left : Option (Grid 12) := box27686_8_gram1037_leftRows.map Grid.ofRows
private theorem box27686_8_gram1037_left_eq : splitChild? row27686Orientation.signs box27686_8_gram1036_left 0 0 1 10 (158563993521760) false = box27686_8_gram1037_left := by decide +kernel

private def box27686_8_gram1037_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1036_left 0 0 1 10 (158563993521760) true).map Grid.toRows)
private def box27686_8_gram1037_right : Option (Grid 12) := box27686_8_gram1037_rightRows.map Grid.ofRows
private theorem box27686_8_gram1037_right_eq : splitChild? row27686Orientation.signs box27686_8_gram1036_left 0 0 1 10 (158563993521760) true = box27686_8_gram1037_right := by decide +kernel

private theorem box27686_8_gram1038_run : box27686_8_gram1037_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram1037_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram1037_left

private def box27686_8_gram1038_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1037_left 0 0 1 7 (-53058539505590) false).map Grid.toRows)
private def box27686_8_gram1038_left : Option (Grid 12) := box27686_8_gram1038_leftRows.map Grid.ofRows
private theorem box27686_8_gram1038_left_eq : splitChild? row27686Orientation.signs box27686_8_gram1037_left 0 0 1 7 (-53058539505590) false = box27686_8_gram1038_left := by decide +kernel

private def box27686_8_gram1038_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1037_left 0 0 1 7 (-53058539505590) true).map Grid.toRows)
private def box27686_8_gram1038_right : Option (Grid 12) := box27686_8_gram1038_rightRows.map Grid.ofRows
private theorem box27686_8_gram1038_right_eq : splitChild? row27686Orientation.signs box27686_8_gram1037_left 0 0 1 7 (-53058539505590) true = box27686_8_gram1038_right := by decide +kernel

private def box27686_8_gram1039_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1038_left.bind (run row27686Orientation.signs 17 0xa751753171a5753171a5753171a5753171a5753171a575a1753171a5753171a57531))).map Grid.toRows)
private def box27686_8_gram1039_run0 : Option (Grid 12) := box27686_8_gram1039_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1039_run0_eq : (box27686_8_gram1038_left.bind (run row27686Orientation.signs 17 0xa751753171a5753171a5753171a5753171a5753171a575a1753171a5753171a57531)) = box27686_8_gram1039_run0 := by decide +kernel

private theorem box27686_8_gram1039_run : box27686_8_gram1038_left.bind (run row27686Orientation.signs 17 0xa751753171a5753171a5753171a5753171a5753171a575a1753171a5753171a57531) = box27686_8_gram1039_run0 :=
  box27686_8_gram1039_run0_eq

def box27686_8_gram1039 : Tree 12 := .close 17 0xa751753171a5753171a5753171a5753171a5753171a575a1753171a5753171a57531
private theorem box27686_8_gram1039_checked : box27686_8_gram1039.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1038_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram1039_run (by decide +kernel)

private theorem box27686_8_gram1040_run : box27686_8_gram1038_right.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram1038_right :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram1038_right

private def box27686_8_gram1040_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1038_right 0 0 3 7 (133155045552677) false).map Grid.toRows)
private def box27686_8_gram1040_left : Option (Grid 12) := box27686_8_gram1040_leftRows.map Grid.ofRows
private theorem box27686_8_gram1040_left_eq : splitChild? row27686Orientation.signs box27686_8_gram1038_right 0 0 3 7 (133155045552677) false = box27686_8_gram1040_left := by decide +kernel

private def box27686_8_gram1040_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1038_right 0 0 3 7 (133155045552677) true).map Grid.toRows)
private def box27686_8_gram1040_right : Option (Grid 12) := box27686_8_gram1040_rightRows.map Grid.ofRows
private theorem box27686_8_gram1040_right_eq : splitChild? row27686Orientation.signs box27686_8_gram1038_right 0 0 3 7 (133155045552677) true = box27686_8_gram1040_right := by decide +kernel

private theorem box27686_8_gram1041_run : box27686_8_gram1040_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram1040_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram1040_left

private def box27686_8_gram1041_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1040_left 0 0 1 10 (135120817922785) false).map Grid.toRows)
private def box27686_8_gram1041_left : Option (Grid 12) := box27686_8_gram1041_leftRows.map Grid.ofRows
private theorem box27686_8_gram1041_left_eq : splitChild? row27686Orientation.signs box27686_8_gram1040_left 0 0 1 10 (135120817922785) false = box27686_8_gram1041_left := by decide +kernel

private def box27686_8_gram1041_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1040_left 0 0 1 10 (135120817922785) true).map Grid.toRows)
private def box27686_8_gram1041_right : Option (Grid 12) := box27686_8_gram1041_rightRows.map Grid.ofRows
private theorem box27686_8_gram1041_right_eq : splitChild? row27686Orientation.signs box27686_8_gram1040_left 0 0 1 10 (135120817922785) true = box27686_8_gram1041_right := by decide +kernel

private theorem box27686_8_gram1042_run : box27686_8_gram1041_left.bind (run row27686Orientation.signs 0 0x0) = box27686_8_gram1041_left :=
  run_from_zero row27686Orientation.signs 0 box27686_8_gram1041_left

private def box27686_8_gram1042_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1041_left 0 0 1 7 (-35481739716750) false).map Grid.toRows)
private def box27686_8_gram1042_left : Option (Grid 12) := box27686_8_gram1042_leftRows.map Grid.ofRows
private theorem box27686_8_gram1042_left_eq : splitChild? row27686Orientation.signs box27686_8_gram1041_left 0 0 1 7 (-35481739716750) false = box27686_8_gram1042_left := by decide +kernel

private def box27686_8_gram1042_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1041_left 0 0 1 7 (-35481739716750) true).map Grid.toRows)
private def box27686_8_gram1042_right : Option (Grid 12) := box27686_8_gram1042_rightRows.map Grid.ofRows
private theorem box27686_8_gram1042_right_eq : splitChild? row27686Orientation.signs box27686_8_gram1041_left 0 0 1 7 (-35481739716750) true = box27686_8_gram1042_right := by decide +kernel

private def box27686_8_gram1043_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1042_left.bind (run row27686Orientation.signs 9 0x327092307051a273507375a1a471a3717031))).map Grid.toRows)
private def box27686_8_gram1043_run0 : Option (Grid 12) := box27686_8_gram1043_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1043_run0_eq : (box27686_8_gram1042_left.bind (run row27686Orientation.signs 9 0x327092307051a273507375a1a471a3717031)) = box27686_8_gram1043_run0 := by decide +kernel

private theorem box27686_8_gram1043_run : box27686_8_gram1042_left.bind (run row27686Orientation.signs 9 0x327092307051a273507375a1a471a3717031) = box27686_8_gram1043_run0 :=
  box27686_8_gram1043_run0_eq

private def box27686_8_gram1043_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1043_run0 0 0 3 7 (121105829024838) false).map Grid.toRows)
private def box27686_8_gram1043_left : Option (Grid 12) := box27686_8_gram1043_leftRows.map Grid.ofRows
private theorem box27686_8_gram1043_left_eq : splitChild? row27686Orientation.signs box27686_8_gram1043_run0 0 0 3 7 (121105829024838) false = box27686_8_gram1043_left := by decide +kernel

private def box27686_8_gram1043_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1043_run0 0 0 3 7 (121105829024838) true).map Grid.toRows)
private def box27686_8_gram1043_right : Option (Grid 12) := box27686_8_gram1043_rightRows.map Grid.ofRows
private theorem box27686_8_gram1043_right_eq : splitChild? row27686Orientation.signs box27686_8_gram1043_run0 0 0 3 7 (121105829024838) true = box27686_8_gram1043_right := by decide +kernel

private def box27686_8_gram1044_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1043_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031))).map Grid.toRows)
private def box27686_8_gram1044_run0 : Option (Grid 12) := box27686_8_gram1044_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1044_run0_eq : (box27686_8_gram1043_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031)) = box27686_8_gram1044_run0 := by decide +kernel

private theorem box27686_8_gram1044_run : box27686_8_gram1043_left.bind (run row27686Orientation.signs 5 0x2130327032a7a3717031) = box27686_8_gram1044_run0 :=
  box27686_8_gram1044_run0_eq

private def box27686_8_gram1044_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1044_run0 0 0 1 10 (123399230123297) false).map Grid.toRows)
private def box27686_8_gram1044_left : Option (Grid 12) := box27686_8_gram1044_leftRows.map Grid.ofRows
private theorem box27686_8_gram1044_left_eq : splitChild? row27686Orientation.signs box27686_8_gram1044_run0 0 0 1 10 (123399230123297) false = box27686_8_gram1044_left := by decide +kernel

private def box27686_8_gram1044_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1044_run0 0 0 1 10 (123399230123297) true).map Grid.toRows)
private def box27686_8_gram1044_right : Option (Grid 12) := box27686_8_gram1044_rightRows.map Grid.ofRows
private theorem box27686_8_gram1044_right_eq : splitChild? row27686Orientation.signs box27686_8_gram1044_run0 0 0 1 10 (123399230123297) true = box27686_8_gram1044_right := by decide +kernel

private def box27686_8_gram1045_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1044_left.bind (run row27686Orientation.signs 25 0x63206021213098a084a084903270a9408073607287a1705195415431403143a787a3a07375a154a142a1a471a371a271a051))).map Grid.toRows)
private def box27686_8_gram1045_run0 : Option (Grid 12) := box27686_8_gram1045_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1045_run0_eq : (box27686_8_gram1044_left.bind (run row27686Orientation.signs 25 0x63206021213098a084a084903270a9408073607287a1705195415431403143a787a3a07375a154a142a1a471a371a271a051)) = box27686_8_gram1045_run0 := by decide +kernel

private theorem box27686_8_gram1045_run : box27686_8_gram1044_left.bind (run row27686Orientation.signs 25 0x63206021213098a084a084903270a9408073607287a1705195415431403143a787a3a07375a154a142a1a471a371a271a051) = box27686_8_gram1045_run0 :=
  box27686_8_gram1045_run0_eq

private def box27686_8_gram1045_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1045_run0 0 0 1 7 (-44270139611170) false).map Grid.toRows)
private def box27686_8_gram1045_left : Option (Grid 12) := box27686_8_gram1045_leftRows.map Grid.ofRows
private theorem box27686_8_gram1045_left_eq : splitChild? row27686Orientation.signs box27686_8_gram1045_run0 0 0 1 7 (-44270139611170) false = box27686_8_gram1045_left := by decide +kernel

private def box27686_8_gram1045_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1045_run0 0 0 1 7 (-44270139611170) true).map Grid.toRows)
private def box27686_8_gram1045_right : Option (Grid 12) := box27686_8_gram1045_rightRows.map Grid.ofRows
private theorem box27686_8_gram1045_right_eq : splitChild? row27686Orientation.signs box27686_8_gram1045_run0 0 0 1 7 (-44270139611170) true = box27686_8_gram1045_right := by decide +kernel

private def box27686_8_gram1046_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1045_left.bind (run row27686Orientation.signs 32 0x862182a0213086b996b821a7617581939843864380437692649296726472a07263526152764252a1a271527142717051923184a092a0a980327098408230213043a742a732a7917484939783a07380739753645395439143647287a175a1a4715471a371637153714371a271705175317031))).map Grid.toRows)
private def box27686_8_gram1046_run0 : Option (Grid 12) := box27686_8_gram1046_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1046_run0_eq : (box27686_8_gram1045_left.bind (run row27686Orientation.signs 32 0x862182a0213086b996b821a7617581939843864380437692649296726472a07263526152764252a1a271527142717051923184a092a0a980327098408230213043a742a732a7917484939783a07380739753645395439143647287a175a1a4715471a371637153714371a271705175317031)) = box27686_8_gram1046_run0 := by decide +kernel

private def box27686_8_gram1046_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1046_run0.bind (run row27686Orientation.signs 25 0x862182a0213086b996b821a7617581939843864380437692649296726472a07263526152764252a1a2715271427170519231))).map Grid.toRows)
private def box27686_8_gram1046_run32 : Option (Grid 12) := box27686_8_gram1046_run32Rows.map Grid.ofRows
private theorem box27686_8_gram1046_run32_eq : (box27686_8_gram1046_run0.bind (run row27686Orientation.signs 25 0x862182a0213086b996b821a7617581939843864380437692649296726472a07263526152764252a1a2715271427170519231)) = box27686_8_gram1046_run32 := by decide +kernel

private theorem box27686_8_gram1046_run : box27686_8_gram1045_left.bind (run row27686Orientation.signs 57 0x862182a0213086b996b821a7617581939843864380437692649296726472a07263526152764252a1a271527142717051923184a092a0a980327098408230213043a742a732a7917484939783a07380739753645395439143647287a175a1a4715471a371637153714371a271705175317031) = box27686_8_gram1046_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x862182a0213086b996b821a7617581939843864380437692649296726472a07263526152764252a1a271527142717051923184a092a0a980327098408230213043a742a732a7917484939783a07380739753645395439143647287a175a1a4715471a371637153714371a271705175317031 box27686_8_gram1046_run0_eq (box27686_8_gram1046_run32_eq)

def box27686_8_gram1046 : Tree 12 := .close 57 0x862182a0213086b996b821a7617581939843864380437692649296726472a07263526152764252a1a271527142717051923184a092a0a980327098408230213043a742a732a7917484939783a07380739753645395439143647287a175a1a4715471a371637153714371a271705175317031
private theorem box27686_8_gram1046_checked : box27686_8_gram1046.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1045_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram1046_run (by decide +kernel)

private def box27686_8_gram1047_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1045_right.bind (run row27686Orientation.signs 28 0x98b696a586a598a395a385a3a9838573a6539543a372635254715371a27152715231a321a9402130321032a721a775a1a471a3714371a271))).map Grid.toRows)
private def box27686_8_gram1047_run0 : Option (Grid 12) := box27686_8_gram1047_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1047_run0_eq : (box27686_8_gram1045_right.bind (run row27686Orientation.signs 28 0x98b696a586a598a395a385a3a9838573a6539543a372635254715371a27152715231a321a9402130321032a721a775a1a471a3714371a271)) = box27686_8_gram1047_run0 := by decide +kernel

private theorem box27686_8_gram1047_run : box27686_8_gram1045_right.bind (run row27686Orientation.signs 28 0x98b696a586a598a395a385a3a9838573a6539543a372635254715371a27152715231a321a9402130321032a721a775a1a471a3714371a271) = box27686_8_gram1047_run0 :=
  box27686_8_gram1047_run0_eq

def box27686_8_gram1047 : Tree 12 := .close 28 0x98b696a586a598a395a385a3a9838573a6539543a372635254715371a27152715231a321a9402130321032a721a775a1a471a3714371a271
private theorem box27686_8_gram1047_checked : box27686_8_gram1047.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1045_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram1047_run (by decide +kernel)

def box27686_8_gram1045 : Tree 12 := .split 25 0x63206021213098a084a084903270a9408073607287a1705195415431403143a787a3a07375a154a142a1a471a371a271a051 1 7 (-44270139611170) box27686_8_gram1046 box27686_8_gram1047
private theorem box27686_8_gram1045_checked : box27686_8_gram1045.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1044_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram1045_run box27686_8_gram1045_left_eq box27686_8_gram1045_right_eq box27686_8_gram1046_checked box27686_8_gram1047_checked

private def box27686_8_gram1048_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1044_right.bind (run row27686Orientation.signs 13 0xa372a271a3212130321021a7a2712130321032a721a7a371a271))).map Grid.toRows)
private def box27686_8_gram1048_run0 : Option (Grid 12) := box27686_8_gram1048_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1048_run0_eq : (box27686_8_gram1044_right.bind (run row27686Orientation.signs 13 0xa372a271a3212130321021a7a2712130321032a721a7a371a271)) = box27686_8_gram1048_run0 := by decide +kernel

private theorem box27686_8_gram1048_run : box27686_8_gram1044_right.bind (run row27686Orientation.signs 13 0xa372a271a3212130321021a7a2712130321032a721a7a371a271) = box27686_8_gram1048_run0 :=
  box27686_8_gram1048_run0_eq

def box27686_8_gram1048 : Tree 12 := .close 13 0xa372a271a3212130321021a7a2712130321032a721a7a371a271
private theorem box27686_8_gram1048_checked : box27686_8_gram1048.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1044_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram1048_run (by decide +kernel)

def box27686_8_gram1044 : Tree 12 := .split 5 0x2130327032a7a3717031 1 10 (123399230123297) box27686_8_gram1045 box27686_8_gram1048
private theorem box27686_8_gram1044_checked : box27686_8_gram1044.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1043_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram1044_run box27686_8_gram1044_left_eq box27686_8_gram1044_right_eq box27686_8_gram1045_checked box27686_8_gram1048_checked

private def box27686_8_gram1049_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1043_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597539571954154318621762182a098402130321043a761a580739753914387a2a37282a19571a27140515431a62184a082a021306320321043a7a0739753a3726152a2715271a051405195415431523150318490327098308230213084a732a780735471a37153714371873175317031))).map Grid.toRows)
private def box27686_8_gram1049_run0 : Option (Grid 12) := box27686_8_gram1049_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1049_run0_eq : (box27686_8_gram1043_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637597539571954154318621762182a098402130321043a761a580739753914387a2a37282a19571a27140515431a62184a082a021306320321043a7a0739753a3726152a2715271a051405195415431523150318490327098308230213084a732a780735471a37153714371873175317031)) = box27686_8_gram1049_run0 := by decide +kernel

private def box27686_8_gram1049_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1049_run0.bind (run row27686Orientation.signs 30 0x63b996b8b39898b69675637597539571954154318621762182a098402130321043a761a580739753914387a2a37282a19571a27140515431a62184a0))).map Grid.toRows)
private def box27686_8_gram1049_run32 : Option (Grid 12) := box27686_8_gram1049_run32Rows.map Grid.ofRows
private theorem box27686_8_gram1049_run32_eq : (box27686_8_gram1049_run0.bind (run row27686Orientation.signs 30 0x63b996b8b39898b69675637597539571954154318621762182a098402130321043a761a580739753914387a2a37282a19571a27140515431a62184a0)) = box27686_8_gram1049_run32 := by decide +kernel

private theorem box27686_8_gram1049_run : box27686_8_gram1043_right.bind (run row27686Orientation.signs 62 0x63b996b8b39898b69675637597539571954154318621762182a098402130321043a761a580739753914387a2a37282a19571a27140515431a62184a082a021306320321043a7a0739753a3726152a2715271a051405195415431523150318490327098308230213084a732a780735471a37153714371873175317031) = box27686_8_gram1049_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x63b996b8b39898b69675637597539571954154318621762182a098402130321043a761a580739753914387a2a37282a19571a27140515431a62184a082a021306320321043a7a0739753a3726152a2715271a051405195415431523150318490327098308230213084a732a780735471a37153714371873175317031 box27686_8_gram1049_run0_eq (box27686_8_gram1049_run32_eq)

def box27686_8_gram1049 : Tree 12 := .close 62 0x63b996b8b39898b69675637597539571954154318621762182a098402130321043a761a580739753914387a2a37282a19571a27140515431a62184a082a021306320321043a7a0739753a3726152a2715271a051405195415431523150318490327098308230213084a732a780735471a37153714371873175317031
private theorem box27686_8_gram1049_checked : box27686_8_gram1049.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1043_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram1049_run (by decide +kernel)

def box27686_8_gram1043 : Tree 12 := .split 9 0x327092307051a273507375a1a471a3717031 3 7 (121105829024838) box27686_8_gram1044 box27686_8_gram1049
private theorem box27686_8_gram1043_checked : box27686_8_gram1043.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1042_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram1043_run box27686_8_gram1043_left_eq box27686_8_gram1043_right_eq box27686_8_gram1044_checked box27686_8_gram1049_checked

private def box27686_8_gram1050_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1042_right.bind (run row27686Orientation.signs 15 0x321032a7a3212130321021a7a2712130321021a7a271213032a7a273a371))).map Grid.toRows)
private def box27686_8_gram1050_run0 : Option (Grid 12) := box27686_8_gram1050_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1050_run0_eq : (box27686_8_gram1042_right.bind (run row27686Orientation.signs 15 0x321032a7a3212130321021a7a2712130321021a7a271213032a7a273a371)) = box27686_8_gram1050_run0 := by decide +kernel

private theorem box27686_8_gram1050_run : box27686_8_gram1042_right.bind (run row27686Orientation.signs 15 0x321032a7a3212130321021a7a2712130321021a7a271213032a7a273a371) = box27686_8_gram1050_run0 :=
  box27686_8_gram1050_run0_eq

def box27686_8_gram1050 : Tree 12 := .close 15 0x321032a7a3212130321021a7a2712130321021a7a271213032a7a273a371
private theorem box27686_8_gram1050_checked : box27686_8_gram1050.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1042_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram1050_run (by decide +kernel)

def box27686_8_gram1042 : Tree 12 := .split 0 0x0 1 7 (-35481739716750) box27686_8_gram1043 box27686_8_gram1050
private theorem box27686_8_gram1042_checked : box27686_8_gram1042.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1041_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram1042_run box27686_8_gram1042_left_eq box27686_8_gram1042_right_eq box27686_8_gram1043_checked box27686_8_gram1050_checked

private def box27686_8_gram1051_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1041_right.bind (run row27686Orientation.signs 14 0x2130321032a7a351534143a7a37221303210213032a7a27354a1a351))).map Grid.toRows)
private def box27686_8_gram1051_run0 : Option (Grid 12) := box27686_8_gram1051_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1051_run0_eq : (box27686_8_gram1041_right.bind (run row27686Orientation.signs 14 0x2130321032a7a351534143a7a37221303210213032a7a27354a1a351)) = box27686_8_gram1051_run0 := by decide +kernel

private theorem box27686_8_gram1051_run : box27686_8_gram1041_right.bind (run row27686Orientation.signs 14 0x2130321032a7a351534143a7a37221303210213032a7a27354a1a351) = box27686_8_gram1051_run0 :=
  box27686_8_gram1051_run0_eq

private def box27686_8_gram1051_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1051_run0 0 0 1 7 (-35481739716750) false).map Grid.toRows)
private def box27686_8_gram1051_left : Option (Grid 12) := box27686_8_gram1051_leftRows.map Grid.ofRows
private theorem box27686_8_gram1051_left_eq : splitChild? row27686Orientation.signs box27686_8_gram1051_run0 0 0 1 7 (-35481739716750) false = box27686_8_gram1051_left := by decide +kernel

private def box27686_8_gram1051_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1051_run0 0 0 1 7 (-35481739716750) true).map Grid.toRows)
private def box27686_8_gram1051_right : Option (Grid 12) := box27686_8_gram1051_rightRows.map Grid.ofRows
private theorem box27686_8_gram1051_right_eq : splitChild? row27686Orientation.signs box27686_8_gram1051_run0 0 0 1 7 (-35481739716750) true = box27686_8_gram1051_right := by decide +kernel

private def box27686_8_gram1052_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1051_left.bind (run row27686Orientation.signs 7 0x312032a721a7a371a27121303210))).map Grid.toRows)
private def box27686_8_gram1052_run0 : Option (Grid 12) := box27686_8_gram1052_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1052_run0_eq : (box27686_8_gram1051_left.bind (run row27686Orientation.signs 7 0x312032a721a7a371a27121303210)) = box27686_8_gram1052_run0 := by decide +kernel

private theorem box27686_8_gram1052_run : box27686_8_gram1051_left.bind (run row27686Orientation.signs 7 0x312032a721a7a371a27121303210) = box27686_8_gram1052_run0 :=
  box27686_8_gram1052_run0_eq

def box27686_8_gram1052 : Tree 12 := .close 7 0x312032a721a7a371a27121303210
private theorem box27686_8_gram1052_checked : box27686_8_gram1052.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1051_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram1052_run (by decide +kernel)

private def box27686_8_gram1053_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1051_right.bind (run row27686Orientation.signs 3 0x321021a7a271))).map Grid.toRows)
private def box27686_8_gram1053_run0 : Option (Grid 12) := box27686_8_gram1053_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1053_run0_eq : (box27686_8_gram1051_right.bind (run row27686Orientation.signs 3 0x321021a7a271)) = box27686_8_gram1053_run0 := by decide +kernel

private theorem box27686_8_gram1053_run : box27686_8_gram1051_right.bind (run row27686Orientation.signs 3 0x321021a7a271) = box27686_8_gram1053_run0 :=
  box27686_8_gram1053_run0_eq

def box27686_8_gram1053 : Tree 12 := .close 3 0x321021a7a271
private theorem box27686_8_gram1053_checked : box27686_8_gram1053.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1051_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram1053_run (by decide +kernel)

def box27686_8_gram1051 : Tree 12 := .split 14 0x2130321032a7a351534143a7a37221303210213032a7a27354a1a351 1 7 (-35481739716750) box27686_8_gram1052 box27686_8_gram1053
private theorem box27686_8_gram1051_checked : box27686_8_gram1051.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1041_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram1051_run box27686_8_gram1051_left_eq box27686_8_gram1051_right_eq box27686_8_gram1052_checked box27686_8_gram1053_checked

def box27686_8_gram1041 : Tree 12 := .split 0 0x0 1 10 (135120817922785) box27686_8_gram1042 box27686_8_gram1051
private theorem box27686_8_gram1041_checked : box27686_8_gram1041.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1040_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram1041_run box27686_8_gram1041_left_eq box27686_8_gram1041_right_eq box27686_8_gram1042_checked box27686_8_gram1051_checked

private def box27686_8_gram1054_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1040_right.bind (run row27686Orientation.signs 32 0x84a743a732a787a38073a372703252a1a2718721a32182302130321032a7a271a3212130321032a7a2714031a3212130321032a7a27182718721a32182302130321032a75043a271a3212130321043a72130321032a7a372a271a4515431a3212130321043a732a7a271a3212130321032a7a32121303210a27121303210a2732130321032a782732173a3713271))).map Grid.toRows)
private def box27686_8_gram1054_run0 : Option (Grid 12) := box27686_8_gram1054_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1054_run0_eq : (box27686_8_gram1040_right.bind (run row27686Orientation.signs 32 0x84a743a732a787a38073a372703252a1a2718721a32182302130321032a7a271a3212130321032a7a2714031a3212130321032a7a27182718721a32182302130321032a75043a271a3212130321043a72130321032a7a372a271a4515431a3212130321043a732a7a271a3212130321032a7a32121303210a27121303210a2732130321032a782732173a3713271)) = box27686_8_gram1054_run0 := by decide +kernel

private def box27686_8_gram1054_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1054_run0.bind (run row27686Orientation.signs 32 0x84a743a732a787a38073a372703252a1a2718721a32182302130321032a7a271a3212130321032a7a2714031a3212130321032a7a27182718721a32182302130321032a75043a271a32121303210))).map Grid.toRows)
private def box27686_8_gram1054_run32 : Option (Grid 12) := box27686_8_gram1054_run32Rows.map Grid.ofRows
private theorem box27686_8_gram1054_run32_eq : (box27686_8_gram1054_run0.bind (run row27686Orientation.signs 32 0x84a743a732a787a38073a372703252a1a2718721a32182302130321032a7a271a3212130321032a7a2714031a3212130321032a7a27182718721a32182302130321032a75043a271a32121303210)) = box27686_8_gram1054_run32 := by decide +kernel

private def box27686_8_gram1054_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1054_run32.bind (run row27686Orientation.signs 7 0x84a743a732a787a38073a3727032))).map Grid.toRows)
private def box27686_8_gram1054_run64 : Option (Grid 12) := box27686_8_gram1054_run64Rows.map Grid.ofRows
private theorem box27686_8_gram1054_run64_eq : (box27686_8_gram1054_run32.bind (run row27686Orientation.signs 7 0x84a743a732a787a38073a3727032)) = box27686_8_gram1054_run64 := by decide +kernel

private theorem box27686_8_gram1054_run : box27686_8_gram1040_right.bind (run row27686Orientation.signs 71 0x84a743a732a787a38073a372703252a1a2718721a32182302130321032a7a271a3212130321032a7a2714031a3212130321032a7a27182718721a32182302130321032a75043a271a3212130321043a72130321032a7a372a271a4515431a3212130321043a732a7a271a3212130321032a7a32121303210a27121303210a2732130321032a782732173a3713271) = box27686_8_gram1054_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x84a743a732a787a38073a372703252a1a2718721a32182302130321032a7a271a3212130321032a7a2714031a3212130321032a7a27182718721a32182302130321032a75043a271a3212130321043a72130321032a7a372a271a4515431a3212130321043a732a7a271a3212130321032a7a32121303210a27121303210a2732130321032a782732173a3713271 box27686_8_gram1054_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x84a743a732a787a38073a372703252a1a2718721a32182302130321032a7a271a3212130321032a7a2714031a3212130321032a7a27182718721a32182302130321032a75043a271a32121303210 box27686_8_gram1054_run32_eq (box27686_8_gram1054_run64_eq))

private def box27686_8_gram1054_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1054_run64 0 0 1 10 (135120817922785) false).map Grid.toRows)
private def box27686_8_gram1054_left : Option (Grid 12) := box27686_8_gram1054_leftRows.map Grid.ofRows
private theorem box27686_8_gram1054_left_eq : splitChild? row27686Orientation.signs box27686_8_gram1054_run64 0 0 1 10 (135120817922785) false = box27686_8_gram1054_left := by decide +kernel

private def box27686_8_gram1054_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram1054_run64 0 0 1 10 (135120817922785) true).map Grid.toRows)
private def box27686_8_gram1054_right : Option (Grid 12) := box27686_8_gram1054_rightRows.map Grid.ofRows
private theorem box27686_8_gram1054_right_eq : splitChild? row27686Orientation.signs box27686_8_gram1054_run64 0 0 1 10 (135120817922785) true = box27686_8_gram1054_right := by decide +kernel

private def box27686_8_gram1055_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1054_left.bind (run row27686Orientation.signs 32 0x96b898b6967598a3a9839753a372a2719541862176215421a321532198a0a940823042302130321042a732a782a3a98380739143904370a2a3726152a03275a154a152a1a271a451a0515431523150314031a32153214390984021303210))).map Grid.toRows)
private def box27686_8_gram1055_run0 : Option (Grid 12) := box27686_8_gram1055_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1055_run0_eq : (box27686_8_gram1054_left.bind (run row27686Orientation.signs 32 0x96b898b6967598a3a9839753a372a2719541862176215421a321532198a0a940823042302130321042a732a782a3a98380739143904370a2a3726152a03275a154a152a1a271a451a0515431523150314031a32153214390984021303210)) = box27686_8_gram1055_run0 := by decide +kernel

private def box27686_8_gram1055_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1055_run0.bind (run row27686Orientation.signs 15 0x96b898b6967598a3a9839753a372a2719541862176215421a321532198a0))).map Grid.toRows)
private def box27686_8_gram1055_run32 : Option (Grid 12) := box27686_8_gram1055_run32Rows.map Grid.ofRows
private theorem box27686_8_gram1055_run32_eq : (box27686_8_gram1055_run0.bind (run row27686Orientation.signs 15 0x96b898b6967598a3a9839753a372a2719541862176215421a321532198a0)) = box27686_8_gram1055_run32 := by decide +kernel

private theorem box27686_8_gram1055_run : box27686_8_gram1054_left.bind (run row27686Orientation.signs 47 0x96b898b6967598a3a9839753a372a2719541862176215421a321532198a0a940823042302130321042a732a782a3a98380739143904370a2a3726152a03275a154a152a1a271a451a0515431523150314031a32153214390984021303210) = box27686_8_gram1055_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x96b898b6967598a3a9839753a372a2719541862176215421a321532198a0a940823042302130321042a732a782a3a98380739143904370a2a3726152a03275a154a152a1a271a451a0515431523150314031a32153214390984021303210 box27686_8_gram1055_run0_eq (box27686_8_gram1055_run32_eq)

def box27686_8_gram1055 : Tree 12 := .close 47 0x96b898b6967598a3a9839753a372a2719541862176215421a321532198a0a940823042302130321042a732a782a3a98380739143904370a2a3726152a03275a154a152a1a271a451a0515431523150314031a32153214390984021303210
private theorem box27686_8_gram1055_checked : box27686_8_gram1055.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1054_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram1055_run (by decide +kernel)

private def box27686_8_gram1056_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1054_right.bind (run row27686Orientation.signs 1 0xa031))).map Grid.toRows)
private def box27686_8_gram1056_run0 : Option (Grid 12) := box27686_8_gram1056_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1056_run0_eq : (box27686_8_gram1054_right.bind (run row27686Orientation.signs 1 0xa031)) = box27686_8_gram1056_run0 := by decide +kernel

private theorem box27686_8_gram1056_run : box27686_8_gram1054_right.bind (run row27686Orientation.signs 1 0xa031) = box27686_8_gram1056_run0 :=
  box27686_8_gram1056_run0_eq

def box27686_8_gram1056 : Tree 12 := .close 1 0xa031
private theorem box27686_8_gram1056_checked : box27686_8_gram1056.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1054_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram1056_run (by decide +kernel)

def box27686_8_gram1054 : Tree 12 := .split 71 0x84a743a732a787a38073a372703252a1a2718721a32182302130321032a7a271a3212130321032a7a2714031a3212130321032a7a27182718721a32182302130321032a75043a271a3212130321043a72130321032a7a372a271a4515431a3212130321043a732a7a271a3212130321032a7a32121303210a27121303210a2732130321032a782732173a3713271 1 10 (135120817922785) box27686_8_gram1055 box27686_8_gram1056
private theorem box27686_8_gram1054_checked : box27686_8_gram1054.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1040_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram1054_run box27686_8_gram1054_left_eq box27686_8_gram1054_right_eq box27686_8_gram1055_checked box27686_8_gram1056_checked

def box27686_8_gram1040 : Tree 12 := .split 0 0x0 3 7 (133155045552677) box27686_8_gram1041 box27686_8_gram1054
private theorem box27686_8_gram1040_checked : box27686_8_gram1040.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1038_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram1040_run box27686_8_gram1040_left_eq box27686_8_gram1040_right_eq box27686_8_gram1041_checked box27686_8_gram1054_checked

def box27686_8_gram1038 : Tree 12 := .split 0 0x0 1 7 (-53058539505590) box27686_8_gram1039 box27686_8_gram1040
private theorem box27686_8_gram1038_checked : box27686_8_gram1038.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1037_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram1038_run box27686_8_gram1038_left_eq box27686_8_gram1038_right_eq box27686_8_gram1039_checked box27686_8_gram1040_checked

private def box27686_8_gram1057_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1037_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351))).map Grid.toRows)
private def box27686_8_gram1057_run0 : Option (Grid 12) := box27686_8_gram1057_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1057_run0_eq : (box27686_8_gram1037_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351)) = box27686_8_gram1057_run0 := by decide +kernel

private theorem box27686_8_gram1057_run : box27686_8_gram1037_right.bind (run row27686Orientation.signs 11 0xa372a25152312130321032a7a273213032a7a273a351) = box27686_8_gram1057_run0 :=
  box27686_8_gram1057_run0_eq

def box27686_8_gram1057 : Tree 12 := .close 11 0xa372a25152312130321032a7a273213032a7a273a351
private theorem box27686_8_gram1057_checked : box27686_8_gram1057.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1037_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram1057_run (by decide +kernel)

def box27686_8_gram1037 : Tree 12 := .split 0 0x0 1 10 (158563993521760) box27686_8_gram1038 box27686_8_gram1057
private theorem box27686_8_gram1037_checked : box27686_8_gram1037.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1036_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram1037_run box27686_8_gram1037_left_eq box27686_8_gram1037_right_eq box27686_8_gram1038_checked box27686_8_gram1057_checked

private def box27686_8_gram1058_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram1036_right.bind (run row27686Orientation.signs 5 0x71a5a175719397317531))).map Grid.toRows)
private def box27686_8_gram1058_run0 : Option (Grid 12) := box27686_8_gram1058_run0Rows.map Grid.ofRows
private theorem box27686_8_gram1058_run0_eq : (box27686_8_gram1036_right.bind (run row27686Orientation.signs 5 0x71a5a175719397317531)) = box27686_8_gram1058_run0 := by decide +kernel

private theorem box27686_8_gram1058_run : box27686_8_gram1036_right.bind (run row27686Orientation.signs 5 0x71a5a175719397317531) = box27686_8_gram1058_run0 :=
  box27686_8_gram1058_run0_eq

def box27686_8_gram1058 : Tree 12 := .close 5 0x71a5a175719397317531
private theorem box27686_8_gram1058_checked : box27686_8_gram1058.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1036_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram1058_run (by decide +kernel)

def box27686_8_gram1036 : Tree 12 := .split 0 0x0 3 7 (157253478608355) box27686_8_gram1037 box27686_8_gram1058
private theorem box27686_8_gram1036_checked : box27686_8_gram1036.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram1034_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram1036_run box27686_8_gram1036_left_eq box27686_8_gram1036_right_eq box27686_8_gram1037_checked box27686_8_gram1058_checked

def box27686_8_gram1034 : Tree 12 := .split 0 0x0 1 7 (-88212139083269) box27686_8_gram1035 box27686_8_gram1036
theorem box27686_8_gram1034_checked : box27686_8_gram1034.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram978_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram1034_run box27686_8_gram1034_left_eq box27686_8_gram1034_right_eq box27686_8_gram1035_checked box27686_8_gram1036_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
