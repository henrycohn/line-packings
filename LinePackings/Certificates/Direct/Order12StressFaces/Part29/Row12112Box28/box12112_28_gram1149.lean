module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_28_gram1149_run : box12112_28_gram1148_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram1148_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram1148_left

private def box12112_28_gram1149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1148_left 0 0 2 3 (77739480956680) false).map Grid.toRows)
private def box12112_28_gram1149_left : Option (Grid 12) := box12112_28_gram1149_leftRows.map Grid.ofRows
private theorem box12112_28_gram1149_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1148_left 0 0 2 3 (77739480956680) false = box12112_28_gram1149_left := by decide +kernel

private def box12112_28_gram1149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1148_left 0 0 2 3 (77739480956680) true).map Grid.toRows)
private def box12112_28_gram1149_right : Option (Grid 12) := box12112_28_gram1149_rightRows.map Grid.ofRows
private theorem box12112_28_gram1149_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1148_left 0 0 2 3 (77739480956680) true = box12112_28_gram1149_right := by decide +kernel

private theorem box12112_28_gram1150_run : box12112_28_gram1149_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram1149_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram1149_left

private def box12112_28_gram1150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1149_left 0 0 3 6 (162097442982182) false).map Grid.toRows)
private def box12112_28_gram1150_left : Option (Grid 12) := box12112_28_gram1150_leftRows.map Grid.ofRows
private theorem box12112_28_gram1150_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1149_left 0 0 3 6 (162097442982182) false = box12112_28_gram1150_left := by decide +kernel

private def box12112_28_gram1150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1149_left 0 0 3 6 (162097442982182) true).map Grid.toRows)
private def box12112_28_gram1150_right : Option (Grid 12) := box12112_28_gram1150_rightRows.map Grid.ofRows
private theorem box12112_28_gram1150_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1149_left 0 0 3 6 (162097442982182) true = box12112_28_gram1150_right := by decide +kernel

private def box12112_28_gram1151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1150_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b263))).map Grid.toRows)
private def box12112_28_gram1151_run0 : Option (Grid 12) := box12112_28_gram1151_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1151_run0_eq : (box12112_28_gram1150_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b263)) = box12112_28_gram1151_run0 := by decide +kernel

private def box12112_28_gram1151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1151_run0.bind (run row12112Orientation.signs 4 0xb38732b6b873b263))).map Grid.toRows)
private def box12112_28_gram1151_run32 : Option (Grid 12) := box12112_28_gram1151_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1151_run32_eq : (box12112_28_gram1151_run0.bind (run row12112Orientation.signs 4 0xb38732b6b873b263)) = box12112_28_gram1151_run32 := by decide +kernel

private theorem box12112_28_gram1151_run : box12112_28_gram1150_left.bind (run row12112Orientation.signs 36 0xb38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b263) = box12112_28_gram1151_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0xb38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b263 box12112_28_gram1151_run0_eq (box12112_28_gram1151_run32_eq)

private def box12112_28_gram1151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1151_run32 0 0 2 8 (-164053118406457) false).map Grid.toRows)
private def box12112_28_gram1151_left : Option (Grid 12) := box12112_28_gram1151_leftRows.map Grid.ofRows
private theorem box12112_28_gram1151_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1151_run32 0 0 2 8 (-164053118406457) false = box12112_28_gram1151_left := by decide +kernel

private def box12112_28_gram1151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1151_run32 0 0 2 8 (-164053118406457) true).map Grid.toRows)
private def box12112_28_gram1151_right : Option (Grid 12) := box12112_28_gram1151_rightRows.map Grid.ofRows
private theorem box12112_28_gram1151_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1151_run32 0 0 2 8 (-164053118406457) true = box12112_28_gram1151_right := by decide +kernel

private def box12112_28_gram1152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1151_left.bind (run row12112Orientation.signs 6 0x803232b6b387b873b3623280))).map Grid.toRows)
private def box12112_28_gram1152_run0 : Option (Grid 12) := box12112_28_gram1152_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1152_run0_eq : (box12112_28_gram1151_left.bind (run row12112Orientation.signs 6 0x803232b6b387b873b3623280)) = box12112_28_gram1152_run0 := by decide +kernel

private theorem box12112_28_gram1152_run : box12112_28_gram1151_left.bind (run row12112Orientation.signs 6 0x803232b6b387b873b3623280) = box12112_28_gram1152_run0 :=
  box12112_28_gram1152_run0_eq

def box12112_28_gram1152 : Tree 12 := .close 6 0x803232b6b387b873b3623280
private theorem box12112_28_gram1152_checked : box12112_28_gram1152.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1151_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1152_run (by decide +kernel)

private def box12112_28_gram1153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1151_right.bind (run row12112Orientation.signs 32 0xb38732b6b873b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362))).map Grid.toRows)
private def box12112_28_gram1153_run0 : Option (Grid 12) := box12112_28_gram1153_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1153_run0_eq : (box12112_28_gram1151_right.bind (run row12112Orientation.signs 32 0xb38732b6b873b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362)) = box12112_28_gram1153_run0 := by decide +kernel

private def box12112_28_gram1153_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1153_run0.bind (run row12112Orientation.signs 27 0xb38732b6b873b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263))).map Grid.toRows)
private def box12112_28_gram1153_run32 : Option (Grid 12) := box12112_28_gram1153_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1153_run32_eq : (box12112_28_gram1153_run0.bind (run row12112Orientation.signs 27 0xb38732b6b873b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263)) = box12112_28_gram1153_run32 := by decide +kernel

private theorem box12112_28_gram1153_run : box12112_28_gram1151_right.bind (run row12112Orientation.signs 59 0xb38732b6b873b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362) = box12112_28_gram1153_run32 :=
  run_from_eq row12112Orientation.signs 32 27 0xb38732b6b873b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362 box12112_28_gram1153_run0_eq (box12112_28_gram1153_run32_eq)

private def box12112_28_gram1153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1153_run32 0 0 3 6 (138573812578753) false).map Grid.toRows)
private def box12112_28_gram1153_left : Option (Grid 12) := box12112_28_gram1153_leftRows.map Grid.ofRows
private theorem box12112_28_gram1153_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1153_run32 0 0 3 6 (138573812578753) false = box12112_28_gram1153_left := by decide +kernel

private def box12112_28_gram1153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1153_run32 0 0 3 6 (138573812578753) true).map Grid.toRows)
private def box12112_28_gram1153_right : Option (Grid 12) := box12112_28_gram1153_rightRows.map Grid.ofRows
private theorem box12112_28_gram1153_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1153_run32 0 0 3 6 (138573812578753) true = box12112_28_gram1153_right := by decide +kernel

private def box12112_28_gram1154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1153_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b362b387b873b263b3625162763265326132213032b6b3877285b8737563b2637263b3626532b38732b6b873b263b387b873b3627683b2636130))).map Grid.toRows)
private def box12112_28_gram1154_run0 : Option (Grid 12) := box12112_28_gram1154_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1154_run0_eq : (box12112_28_gram1153_left.bind (run row12112Orientation.signs 32 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b362b387b873b263b3625162763265326132213032b6b3877285b8737563b2637263b3626532b38732b6b873b263b387b873b3627683b2636130)) = box12112_28_gram1154_run0 := by decide +kernel

private def box12112_28_gram1154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1154_run0.bind (run row12112Orientation.signs 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b873))).map Grid.toRows)
private def box12112_28_gram1154_run32 : Option (Grid 12) := box12112_28_gram1154_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1154_run32_eq : (box12112_28_gram1154_run0.bind (run row12112Orientation.signs 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b873)) = box12112_28_gram1154_run32 := by decide +kernel

private theorem box12112_28_gram1154_run : box12112_28_gram1153_left.bind (run row12112Orientation.signs 61 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b362b387b873b263b3625162763265326132213032b6b3877285b8737563b2637263b3626532b38732b6b873b263b387b873b3627683b2636130) = box12112_28_gram1154_run32 :=
  run_from_eq row12112Orientation.signs 32 29 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b362b387b873b263b3625162763265326132213032b6b3877285b8737563b2637263b3626532b38732b6b873b263b387b873b3627683b2636130 box12112_28_gram1154_run0_eq (box12112_28_gram1154_run32_eq)

private def box12112_28_gram1154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1154_run32 0 0 2 8 (-141507325715166) false).map Grid.toRows)
private def box12112_28_gram1154_left : Option (Grid 12) := box12112_28_gram1154_leftRows.map Grid.ofRows
private theorem box12112_28_gram1154_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1154_run32 0 0 2 8 (-141507325715166) false = box12112_28_gram1154_left := by decide +kernel

private def box12112_28_gram1154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1154_run32 0 0 2 8 (-141507325715166) true).map Grid.toRows)
private def box12112_28_gram1154_right : Option (Grid 12) := box12112_28_gram1154_rightRows.map Grid.ofRows
private theorem box12112_28_gram1154_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1154_run32 0 0 2 8 (-141507325715166) true = box12112_28_gram1154_right := by decide +kernel

private def box12112_28_gram1155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1154_left.bind (run row12112Orientation.signs 24 0x53b8b38732b672857283b873b263b362b532b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362))).map Grid.toRows)
private def box12112_28_gram1155_run0 : Option (Grid 12) := box12112_28_gram1155_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1155_run0_eq : (box12112_28_gram1154_left.bind (run row12112Orientation.signs 24 0x53b8b38732b672857283b873b263b362b532b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362)) = box12112_28_gram1155_run0 := by decide +kernel

private theorem box12112_28_gram1155_run : box12112_28_gram1154_left.bind (run row12112Orientation.signs 24 0x53b8b38732b672857283b873b263b362b532b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362) = box12112_28_gram1155_run0 :=
  box12112_28_gram1155_run0_eq

private def box12112_28_gram1155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1155_run0 0 0 3 6 (126811997377039) false).map Grid.toRows)
private def box12112_28_gram1155_left : Option (Grid 12) := box12112_28_gram1155_leftRows.map Grid.ofRows
private theorem box12112_28_gram1155_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1155_run0 0 0 3 6 (126811997377039) false = box12112_28_gram1155_left := by decide +kernel

private def box12112_28_gram1155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1155_run0 0 0 3 6 (126811997377039) true).map Grid.toRows)
private def box12112_28_gram1155_right : Option (Grid 12) := box12112_28_gram1155_rightRows.map Grid.ofRows
private theorem box12112_28_gram1155_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1155_run0 0 0 3 6 (126811997377039) true = box12112_28_gram1155_right := by decide +kernel

private def box12112_28_gram1156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1155_left.bind (run row12112Orientation.signs 9 0x803232b6b37272857563b26376b2b3626532))).map Grid.toRows)
private def box12112_28_gram1156_run0 : Option (Grid 12) := box12112_28_gram1156_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1156_run0_eq : (box12112_28_gram1155_left.bind (run row12112Orientation.signs 9 0x803232b6b37272857563b26376b2b3626532)) = box12112_28_gram1156_run0 := by decide +kernel

private theorem box12112_28_gram1156_run : box12112_28_gram1155_left.bind (run row12112Orientation.signs 9 0x803232b6b37272857563b26376b2b3626532) = box12112_28_gram1156_run0 :=
  box12112_28_gram1156_run0_eq

def box12112_28_gram1156 : Tree 12 := .close 9 0x803232b6b37272857563b26376b2b3626532
private theorem box12112_28_gram1156_checked : box12112_28_gram1156.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1155_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1156_run (by decide +kernel)

private def box12112_28_gram1157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1155_right.bind (run row12112Orientation.signs 2 0x803232b6))).map Grid.toRows)
private def box12112_28_gram1157_run0 : Option (Grid 12) := box12112_28_gram1157_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1157_run0_eq : (box12112_28_gram1155_right.bind (run row12112Orientation.signs 2 0x803232b6)) = box12112_28_gram1157_run0 := by decide +kernel

private theorem box12112_28_gram1157_run : box12112_28_gram1155_right.bind (run row12112Orientation.signs 2 0x803232b6) = box12112_28_gram1157_run0 :=
  box12112_28_gram1157_run0_eq

def box12112_28_gram1157 : Tree 12 := .close 2 0x803232b6
private theorem box12112_28_gram1157_checked : box12112_28_gram1157.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1155_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1157_run (by decide +kernel)

def box12112_28_gram1155 : Tree 12 := .split 24 0x53b8b38732b672857283b873b263b362b532b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362 3 6 (126811997377039) box12112_28_gram1156 box12112_28_gram1157
private theorem box12112_28_gram1155_checked : box12112_28_gram1155.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1154_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1155_run box12112_28_gram1155_left_eq box12112_28_gram1155_right_eq box12112_28_gram1156_checked box12112_28_gram1157_checked

private def box12112_28_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1154_right.bind (run row12112Orientation.signs 32 0xb1a4b421b4802130421084ba32b6a8b542a5a194b583b873b263b372b1729172b362b062a152b532b13271325132b03260324031213053b8a2b832b6a8b572b3b583b873b263b372b362b532439153b893b632b6b873b263b063b982b3729172b362b532213032b69286728572b3b263b362))).map Grid.toRows)
private def box12112_28_gram1158_run0 : Option (Grid 12) := box12112_28_gram1158_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1158_run0_eq : (box12112_28_gram1154_right.bind (run row12112Orientation.signs 32 0xb1a4b421b4802130421084ba32b6a8b542a5a194b583b873b263b372b1729172b362b062a152b532b13271325132b03260324031213053b8a2b832b6a8b572b3b583b873b263b372b362b532439153b893b632b6b873b263b063b982b3729172b362b532213032b69286728572b3b263b362)) = box12112_28_gram1158_run0 := by decide +kernel

private def box12112_28_gram1158_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1158_run0.bind (run row12112Orientation.signs 25 0xb1a4b421b4802130421084ba32b6a8b542a5a194b583b873b263b372b1729172b362b062a152b532b13271325132b0326032))).map Grid.toRows)
private def box12112_28_gram1158_run32 : Option (Grid 12) := box12112_28_gram1158_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1158_run32_eq : (box12112_28_gram1158_run0.bind (run row12112Orientation.signs 25 0xb1a4b421b4802130421084ba32b6a8b542a5a194b583b873b263b372b1729172b362b062a152b532b13271325132b0326032)) = box12112_28_gram1158_run32 := by decide +kernel

private theorem box12112_28_gram1158_run : box12112_28_gram1154_right.bind (run row12112Orientation.signs 57 0xb1a4b421b4802130421084ba32b6a8b542a5a194b583b873b263b372b1729172b362b062a152b532b13271325132b03260324031213053b8a2b832b6a8b572b3b583b873b263b372b362b532439153b893b632b6b873b263b063b982b3729172b362b532213032b69286728572b3b263b362) = box12112_28_gram1158_run32 :=
  run_from_eq row12112Orientation.signs 32 25 0xb1a4b421b4802130421084ba32b6a8b542a5a194b583b873b263b372b1729172b362b062a152b532b13271325132b03260324031213053b8a2b832b6a8b572b3b583b873b263b372b362b532439153b893b632b6b873b263b063b982b3729172b362b532213032b69286728572b3b263b362 box12112_28_gram1158_run0_eq (box12112_28_gram1158_run32_eq)

def box12112_28_gram1158 : Tree 12 := .close 57 0xb1a4b421b4802130421084ba32b6a8b542a5a194b583b873b263b372b1729172b362b062a152b532b13271325132b03260324031213053b8a2b832b6a8b572b3b583b873b263b372b362b532439153b893b632b6b873b263b063b982b3729172b362b532213032b69286728572b3b263b362
private theorem box12112_28_gram1158_checked : box12112_28_gram1158.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1154_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1158_run (by decide +kernel)

def box12112_28_gram1154 : Tree 12 := .split 61 0xb38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b65186b8738673b2638163b362b387b873b263b3625162763265326132213032b6b3877285b8737563b2637263b3626532b38732b6b873b263b387b873b3627683b2636130 2 8 (-141507325715166) box12112_28_gram1155 box12112_28_gram1158
private theorem box12112_28_gram1154_checked : box12112_28_gram1154.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1153_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1154_run box12112_28_gram1154_left_eq box12112_28_gram1154_right_eq box12112_28_gram1155_checked box12112_28_gram1158_checked

private def box12112_28_gram1159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1153_right.bind (run row12112Orientation.signs 9 0x865353626352653232b65386658386736532))).map Grid.toRows)
private def box12112_28_gram1159_run0 : Option (Grid 12) := box12112_28_gram1159_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1159_run0_eq : (box12112_28_gram1153_right.bind (run row12112Orientation.signs 9 0x865353626352653232b65386658386736532)) = box12112_28_gram1159_run0 := by decide +kernel

private theorem box12112_28_gram1159_run : box12112_28_gram1153_right.bind (run row12112Orientation.signs 9 0x865353626352653232b65386658386736532) = box12112_28_gram1159_run0 :=
  box12112_28_gram1159_run0_eq

def box12112_28_gram1159 : Tree 12 := .close 9 0x865353626352653232b65386658386736532
private theorem box12112_28_gram1159_checked : box12112_28_gram1159.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1153_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1159_run (by decide +kernel)

def box12112_28_gram1153 : Tree 12 := .split 59 0xb38732b6b873b362b387b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b263b362b38732b6b873b2636582b362 3 6 (138573812578753) box12112_28_gram1154 box12112_28_gram1159
private theorem box12112_28_gram1153_checked : box12112_28_gram1153.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1151_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1153_run box12112_28_gram1153_left_eq box12112_28_gram1153_right_eq box12112_28_gram1154_checked box12112_28_gram1159_checked

def box12112_28_gram1151 : Tree 12 := .split 36 0xb38732b6b873b263b362b38732b6b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b362b387b873b263b3628673b263 2 8 (-164053118406457) box12112_28_gram1152 box12112_28_gram1153
private theorem box12112_28_gram1151_checked : box12112_28_gram1151.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1150_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1151_run box12112_28_gram1151_left_eq box12112_28_gram1151_right_eq box12112_28_gram1152_checked box12112_28_gram1153_checked

private def box12112_28_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1150_right.bind (run row12112Orientation.signs 3 0xb387b386b863))).map Grid.toRows)
private def box12112_28_gram1160_run0 : Option (Grid 12) := box12112_28_gram1160_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1160_run0_eq : (box12112_28_gram1150_right.bind (run row12112Orientation.signs 3 0xb387b386b863)) = box12112_28_gram1160_run0 := by decide +kernel

private theorem box12112_28_gram1160_run : box12112_28_gram1150_right.bind (run row12112Orientation.signs 3 0xb387b386b863) = box12112_28_gram1160_run0 :=
  box12112_28_gram1160_run0_eq

def box12112_28_gram1160 : Tree 12 := .close 3 0xb387b386b863
private theorem box12112_28_gram1160_checked : box12112_28_gram1160.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1150_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1160_run (by decide +kernel)

def box12112_28_gram1150 : Tree 12 := .split 0 0x0 3 6 (162097442982182) box12112_28_gram1151 box12112_28_gram1160
private theorem box12112_28_gram1150_checked : box12112_28_gram1150.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1149_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1150_run box12112_28_gram1150_left_eq box12112_28_gram1150_right_eq box12112_28_gram1151_checked box12112_28_gram1160_checked

private def box12112_28_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1149_right.bind (run row12112Orientation.signs 12 0x813282312130612032107283213032104253813282312130))).map Grid.toRows)
private def box12112_28_gram1161_run0 : Option (Grid 12) := box12112_28_gram1161_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1161_run0_eq : (box12112_28_gram1149_right.bind (run row12112Orientation.signs 12 0x813282312130612032107283213032104253813282312130)) = box12112_28_gram1161_run0 := by decide +kernel

private theorem box12112_28_gram1161_run : box12112_28_gram1149_right.bind (run row12112Orientation.signs 12 0x813282312130612032107283213032104253813282312130) = box12112_28_gram1161_run0 :=
  box12112_28_gram1161_run0_eq

private def box12112_28_gram1161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1161_run0 0 0 3 6 (162097442982182) false).map Grid.toRows)
private def box12112_28_gram1161_left : Option (Grid 12) := box12112_28_gram1161_leftRows.map Grid.ofRows
private theorem box12112_28_gram1161_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1161_run0 0 0 3 6 (162097442982182) false = box12112_28_gram1161_left := by decide +kernel

private def box12112_28_gram1161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1161_run0 0 0 3 6 (162097442982182) true).map Grid.toRows)
private def box12112_28_gram1161_right : Option (Grid 12) := box12112_28_gram1161_rightRows.map Grid.ofRows
private theorem box12112_28_gram1161_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1161_run0 0 0 3 6 (162097442982182) true = box12112_28_gram1161_right := by decide +kernel

private def box12112_28_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1161_left.bind (run row12112Orientation.signs 6 0xb387b8736582b38686736032))).map Grid.toRows)
private def box12112_28_gram1162_run0 : Option (Grid 12) := box12112_28_gram1162_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1162_run0_eq : (box12112_28_gram1161_left.bind (run row12112Orientation.signs 6 0xb387b8736582b38686736032)) = box12112_28_gram1162_run0 := by decide +kernel

private theorem box12112_28_gram1162_run : box12112_28_gram1161_left.bind (run row12112Orientation.signs 6 0xb387b8736582b38686736032) = box12112_28_gram1162_run0 :=
  box12112_28_gram1162_run0_eq

private def box12112_28_gram1162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1162_run0 0 0 3 6 (138573812578753) false).map Grid.toRows)
private def box12112_28_gram1162_left : Option (Grid 12) := box12112_28_gram1162_leftRows.map Grid.ofRows
private theorem box12112_28_gram1162_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1162_run0 0 0 3 6 (138573812578753) false = box12112_28_gram1162_left := by decide +kernel

private def box12112_28_gram1162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1162_run0 0 0 3 6 (138573812578753) true).map Grid.toRows)
private def box12112_28_gram1162_right : Option (Grid 12) := box12112_28_gram1162_rightRows.map Grid.ofRows
private theorem box12112_28_gram1162_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1162_run0 0 0 3 6 (138573812578753) true = box12112_28_gram1162_right := by decide +kernel

private def box12112_28_gram1163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1162_left.bind (run row12112Orientation.signs 13 0x9172518665828673762172857563b1207683b063516265326132))).map Grid.toRows)
private def box12112_28_gram1163_run0 : Option (Grid 12) := box12112_28_gram1163_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1163_run0_eq : (box12112_28_gram1162_left.bind (run row12112Orientation.signs 13 0x9172518665828673762172857563b1207683b063516265326132)) = box12112_28_gram1163_run0 := by decide +kernel

private theorem box12112_28_gram1163_run : box12112_28_gram1162_left.bind (run row12112Orientation.signs 13 0x9172518665828673762172857563b1207683b063516265326132) = box12112_28_gram1163_run0 :=
  box12112_28_gram1163_run0_eq

private def box12112_28_gram1163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1163_run0 0 0 2 3 (93535722564008) false).map Grid.toRows)
private def box12112_28_gram1163_left : Option (Grid 12) := box12112_28_gram1163_leftRows.map Grid.ofRows
private theorem box12112_28_gram1163_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1163_run0 0 0 2 3 (93535722564008) false = box12112_28_gram1163_left := by decide +kernel

private def box12112_28_gram1163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1163_run0 0 0 2 3 (93535722564008) true).map Grid.toRows)
private def box12112_28_gram1163_right : Option (Grid 12) := box12112_28_gram1163_rightRows.map Grid.ofRows
private theorem box12112_28_gram1163_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1163_run0 0 0 2 3 (93535722564008) true = box12112_28_gram1163_right := by decide +kernel

private def box12112_28_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1163_left.bind (run row12112Orientation.signs 32 0x4031b387b87343214210b387b873b263b362403143214210b387b873b263b362439175216521b387a1947283b873b263706393629162b062906261325132603292712130))).map Grid.toRows)
private def box12112_28_gram1164_run0 : Option (Grid 12) := box12112_28_gram1164_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1164_run0_eq : (box12112_28_gram1163_left.bind (run row12112Orientation.signs 32 0x4031b387b87343214210b387b873b263b362403143214210b387b873b263b362439175216521b387a1947283b873b263706393629162b062906261325132603292712130)) = box12112_28_gram1164_run0 := by decide +kernel

private def box12112_28_gram1164_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1164_run0.bind (run row12112Orientation.signs 2 0x4031b387))).map Grid.toRows)
private def box12112_28_gram1164_run32 : Option (Grid 12) := box12112_28_gram1164_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1164_run32_eq : (box12112_28_gram1164_run0.bind (run row12112Orientation.signs 2 0x4031b387)) = box12112_28_gram1164_run32 := by decide +kernel

private theorem box12112_28_gram1164_run : box12112_28_gram1163_left.bind (run row12112Orientation.signs 34 0x4031b387b87343214210b387b873b263b362403143214210b387b873b263b362439175216521b387a1947283b873b263706393629162b062906261325132603292712130) = box12112_28_gram1164_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x4031b387b87343214210b387b873b263b362403143214210b387b873b263b362439175216521b387a1947283b873b263706393629162b062906261325132603292712130 box12112_28_gram1164_run0_eq (box12112_28_gram1164_run32_eq)

private def box12112_28_gram1164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1164_run32 0 0 2 8 (-132803403636553) false).map Grid.toRows)
private def box12112_28_gram1164_left : Option (Grid 12) := box12112_28_gram1164_leftRows.map Grid.ofRows
private theorem box12112_28_gram1164_left_eq : splitChild? row12112Orientation.signs box12112_28_gram1164_run32 0 0 2 8 (-132803403636553) false = box12112_28_gram1164_left := by decide +kernel

private def box12112_28_gram1164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram1164_run32 0 0 2 8 (-132803403636553) true).map Grid.toRows)
private def box12112_28_gram1164_right : Option (Grid 12) := box12112_28_gram1164_rightRows.map Grid.ofRows
private theorem box12112_28_gram1164_right_eq : splitChild? row12112Orientation.signs box12112_28_gram1164_run32 0 0 2 8 (-132803403636553) true = box12112_28_gram1164_right := by decide +kernel

private def box12112_28_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1164_left.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram1165_run0 : Option (Grid 12) := box12112_28_gram1165_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1165_run0_eq : (box12112_28_gram1164_left.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram1165_run0 := by decide +kernel

private theorem box12112_28_gram1165_run : box12112_28_gram1164_left.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram1165_run0 :=
  box12112_28_gram1165_run0_eq

def box12112_28_gram1165 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram1165_checked : box12112_28_gram1165.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1164_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1165_run (by decide +kernel)

private def box12112_28_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1164_right.bind (run row12112Orientation.signs 32 0xb1a4a1545183817371b2b172b142a142a2b142b1b241b4214296b1a4a14242b164514251b42154bab194b263b582b372b172b362b421b98042304296b873b263b063b372b172b362b432b132645140314321423054bab263b582b372b362b43243214230b873b263b372b362403143214230b263b372b362907140314321423072857183b263b3628132403143214230))).map Grid.toRows)
private def box12112_28_gram1166_run0 : Option (Grid 12) := box12112_28_gram1166_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1166_run0_eq : (box12112_28_gram1164_right.bind (run row12112Orientation.signs 32 0xb1a4a1545183817371b2b172b142a142a2b142b1b241b4214296b1a4a14242b164514251b42154bab194b263b582b372b172b362b421b98042304296b873b263b063b372b172b362b432b132645140314321423054bab263b582b372b362b43243214230b873b263b372b362403143214230b263b372b362907140314321423072857183b263b3628132403143214230)) = box12112_28_gram1166_run0 := by decide +kernel

private def box12112_28_gram1166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1166_run0.bind (run row12112Orientation.signs 32 0xb1a4a1545183817371b2b172b142a142a2b142b1b241b4214296b1a4a14242b164514251b42154bab194b263b582b372b172b362b421b98042304296b873b263b063b372b172b362b432b13264514031))).map Grid.toRows)
private def box12112_28_gram1166_run32 : Option (Grid 12) := box12112_28_gram1166_run32Rows.map Grid.ofRows
private theorem box12112_28_gram1166_run32_eq : (box12112_28_gram1166_run0.bind (run row12112Orientation.signs 32 0xb1a4a1545183817371b2b172b142a142a2b142b1b241b4214296b1a4a14242b164514251b42154bab194b263b582b372b172b362b421b98042304296b873b263b063b372b172b362b432b13264514031)) = box12112_28_gram1166_run32 := by decide +kernel

private def box12112_28_gram1166_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1166_run32.bind (run row12112Orientation.signs 8 0xb1a4a1545183817371b2b172b142a142))).map Grid.toRows)
private def box12112_28_gram1166_run64 : Option (Grid 12) := box12112_28_gram1166_run64Rows.map Grid.ofRows
private theorem box12112_28_gram1166_run64_eq : (box12112_28_gram1166_run32.bind (run row12112Orientation.signs 8 0xb1a4a1545183817371b2b172b142a142)) = box12112_28_gram1166_run64 := by decide +kernel

private theorem box12112_28_gram1166_run : box12112_28_gram1164_right.bind (run row12112Orientation.signs 72 0xb1a4a1545183817371b2b172b142a142a2b142b1b241b4214296b1a4a14242b164514251b42154bab194b263b582b372b172b362b421b98042304296b873b263b063b372b172b362b432b132645140314321423054bab263b582b372b362b43243214230b873b263b372b362403143214230b263b372b362907140314321423072857183b263b3628132403143214230) = box12112_28_gram1166_run64 :=
  run_from_eq row12112Orientation.signs 32 40 0xb1a4a1545183817371b2b172b142a142a2b142b1b241b4214296b1a4a14242b164514251b42154bab194b263b582b372b172b362b421b98042304296b873b263b063b372b172b362b432b132645140314321423054bab263b582b372b362b43243214230b873b263b372b362403143214230b263b372b362907140314321423072857183b263b3628132403143214230 box12112_28_gram1166_run0_eq (run_from_eq row12112Orientation.signs 32 8 0xb1a4a1545183817371b2b172b142a142a2b142b1b241b4214296b1a4a14242b164514251b42154bab194b263b582b372b172b362b421b98042304296b873b263b063b372b172b362b432b13264514031 box12112_28_gram1166_run32_eq (box12112_28_gram1166_run64_eq))

def box12112_28_gram1166 : Tree 12 := .close 72 0xb1a4a1545183817371b2b172b142a142a2b142b1b241b4214296b1a4a14242b164514251b42154bab194b263b582b372b172b362b421b98042304296b873b263b063b372b172b362b432b132645140314321423054bab263b582b372b362b43243214230b873b263b372b362403143214230b263b372b362907140314321423072857183b263b3628132403143214230
private theorem box12112_28_gram1166_checked : box12112_28_gram1166.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1164_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1166_run (by decide +kernel)

def box12112_28_gram1164 : Tree 12 := .split 34 0x4031b387b87343214210b387b873b263b362403143214210b387b873b263b362439175216521b387a1947283b873b263706393629162b062906261325132603292712130 2 8 (-132803403636553) box12112_28_gram1165 box12112_28_gram1166
private theorem box12112_28_gram1164_checked : box12112_28_gram1164.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1163_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1164_run box12112_28_gram1164_left_eq box12112_28_gram1164_right_eq box12112_28_gram1165_checked box12112_28_gram1166_checked

private def box12112_28_gram1167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1163_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_28_gram1167_run0 : Option (Grid 12) := box12112_28_gram1167_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1167_run0_eq : (box12112_28_gram1163_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_28_gram1167_run0 := by decide +kernel

private theorem box12112_28_gram1167_run : box12112_28_gram1163_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_28_gram1167_run0 :=
  box12112_28_gram1167_run0_eq

def box12112_28_gram1167 : Tree 12 := .close 1 0x8032
private theorem box12112_28_gram1167_checked : box12112_28_gram1167.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1163_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1167_run (by decide +kernel)

def box12112_28_gram1163 : Tree 12 := .split 13 0x9172518665828673762172857563b1207683b063516265326132 2 3 (93535722564008) box12112_28_gram1164 box12112_28_gram1167
private theorem box12112_28_gram1163_checked : box12112_28_gram1163.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1162_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1163_run box12112_28_gram1163_left_eq box12112_28_gram1163_right_eq box12112_28_gram1164_checked box12112_28_gram1167_checked

private def box12112_28_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1162_right.bind (run row12112Orientation.signs 9 0x628332b6b387b873b387b3868673b8637630))).map Grid.toRows)
private def box12112_28_gram1168_run0 : Option (Grid 12) := box12112_28_gram1168_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1168_run0_eq : (box12112_28_gram1162_right.bind (run row12112Orientation.signs 9 0x628332b6b387b873b387b3868673b8637630)) = box12112_28_gram1168_run0 := by decide +kernel

private theorem box12112_28_gram1168_run : box12112_28_gram1162_right.bind (run row12112Orientation.signs 9 0x628332b6b387b873b387b3868673b8637630) = box12112_28_gram1168_run0 :=
  box12112_28_gram1168_run0_eq

def box12112_28_gram1168 : Tree 12 := .close 9 0x628332b6b387b873b387b3868673b8637630
private theorem box12112_28_gram1168_checked : box12112_28_gram1168.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1162_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1168_run (by decide +kernel)

def box12112_28_gram1162 : Tree 12 := .split 6 0xb387b8736582b38686736032 3 6 (138573812578753) box12112_28_gram1163 box12112_28_gram1168
private theorem box12112_28_gram1162_checked : box12112_28_gram1162.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1161_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1162_run box12112_28_gram1162_left_eq box12112_28_gram1162_right_eq box12112_28_gram1163_checked box12112_28_gram1168_checked

private def box12112_28_gram1169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram1161_right.bind (run row12112Orientation.signs 1 0x6283))).map Grid.toRows)
private def box12112_28_gram1169_run0 : Option (Grid 12) := box12112_28_gram1169_run0Rows.map Grid.ofRows
private theorem box12112_28_gram1169_run0_eq : (box12112_28_gram1161_right.bind (run row12112Orientation.signs 1 0x6283)) = box12112_28_gram1169_run0 := by decide +kernel

private theorem box12112_28_gram1169_run : box12112_28_gram1161_right.bind (run row12112Orientation.signs 1 0x6283) = box12112_28_gram1169_run0 :=
  box12112_28_gram1169_run0_eq

def box12112_28_gram1169 : Tree 12 := .close 1 0x6283
private theorem box12112_28_gram1169_checked : box12112_28_gram1169.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1161_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram1169_run (by decide +kernel)

def box12112_28_gram1161 : Tree 12 := .split 12 0x813282312130612032107283213032104253813282312130 3 6 (162097442982182) box12112_28_gram1162 box12112_28_gram1169
private theorem box12112_28_gram1161_checked : box12112_28_gram1161.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1149_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1161_run box12112_28_gram1161_left_eq box12112_28_gram1161_right_eq box12112_28_gram1162_checked box12112_28_gram1169_checked

def box12112_28_gram1149 : Tree 12 := .split 0 0x0 2 3 (77739480956680) box12112_28_gram1150 box12112_28_gram1161
theorem box12112_28_gram1149_checked : box12112_28_gram1149.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram1148_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram1149_run box12112_28_gram1149_left_eq box12112_28_gram1149_right_eq box12112_28_gram1150_checked box12112_28_gram1161_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
