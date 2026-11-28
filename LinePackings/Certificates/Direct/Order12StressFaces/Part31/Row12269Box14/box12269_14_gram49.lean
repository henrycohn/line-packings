module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12269Box14.Bounds

/-! # Gram checks for row 12269 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12269_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram1_right.bind (run row12269Orientation.signs 17 0xa6713210613221304210321021303210213032102130321061302130321060322130))).map Grid.toRows)
private def box12269_14_gram49_run0 : Option (Grid 12) := box12269_14_gram49_run0Rows.map Grid.ofRows
private theorem box12269_14_gram49_run0_eq : (box12269_14_gram1_right.bind (run row12269Orientation.signs 17 0xa6713210613221304210321021303210213032102130321061302130321060322130)) = box12269_14_gram49_run0 := by decide +kernel

private theorem box12269_14_gram49_run : box12269_14_gram1_right.bind (run row12269Orientation.signs 17 0xa6713210613221304210321021303210213032102130321061302130321060322130) = box12269_14_gram49_run0 :=
  box12269_14_gram49_run0_eq

private def box12269_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram49_run0 0 0 2 8 (-86356749197977) false).map Grid.toRows)
private def box12269_14_gram49_left : Option (Grid 12) := box12269_14_gram49_leftRows.map Grid.ofRows
private theorem box12269_14_gram49_left_eq : splitChild? row12269Orientation.signs box12269_14_gram49_run0 0 0 2 8 (-86356749197977) false = box12269_14_gram49_left := by decide +kernel

private def box12269_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram49_run0 0 0 2 8 (-86356749197977) true).map Grid.toRows)
private def box12269_14_gram49_right : Option (Grid 12) := box12269_14_gram49_rightRows.map Grid.ofRows
private theorem box12269_14_gram49_right_eq : splitChild? row12269Orientation.signs box12269_14_gram49_run0 0 0 2 8 (-86356749197977) true = box12269_14_gram49_right := by decide +kernel

private def box12269_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram49_left.bind (run row12269Orientation.signs 25 0xb65292b1b2856582b18282b5b2858632813282b5b28582b5b28582b5b28582b5b28582b5b285b183b38282b5b28582318120))).map Grid.toRows)
private def box12269_14_gram50_run0 : Option (Grid 12) := box12269_14_gram50_run0Rows.map Grid.ofRows
private theorem box12269_14_gram50_run0_eq : (box12269_14_gram49_left.bind (run row12269Orientation.signs 25 0xb65292b1b2856582b18282b5b2858632813282b5b28582b5b28582b5b28582b5b28582b5b285b183b38282b5b28582318120)) = box12269_14_gram50_run0 := by decide +kernel

private theorem box12269_14_gram50_run : box12269_14_gram49_left.bind (run row12269Orientation.signs 25 0xb65292b1b2856582b18282b5b2858632813282b5b28582b5b28582b5b28582b5b28582b5b285b183b38282b5b28582318120) = box12269_14_gram50_run0 :=
  box12269_14_gram50_run0_eq

private def box12269_14_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram50_run0 0 0 3 6 (73916127129659) false).map Grid.toRows)
private def box12269_14_gram50_left : Option (Grid 12) := box12269_14_gram50_leftRows.map Grid.ofRows
private theorem box12269_14_gram50_left_eq : splitChild? row12269Orientation.signs box12269_14_gram50_run0 0 0 3 6 (73916127129659) false = box12269_14_gram50_left := by decide +kernel

private def box12269_14_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram50_run0 0 0 3 6 (73916127129659) true).map Grid.toRows)
private def box12269_14_gram50_right : Option (Grid 12) := box12269_14_gram50_rightRows.map Grid.ofRows
private theorem box12269_14_gram50_right_eq : splitChild? row12269Orientation.signs box12269_14_gram50_run0 0 0 3 6 (73916127129659) true = box12269_14_gram50_right := by decide +kernel

private def box12269_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram50_left.bind (run row12269Orientation.signs 2 0x64b9b632))).map Grid.toRows)
private def box12269_14_gram51_run0 : Option (Grid 12) := box12269_14_gram51_run0Rows.map Grid.ofRows
private theorem box12269_14_gram51_run0_eq : (box12269_14_gram50_left.bind (run row12269Orientation.signs 2 0x64b9b632)) = box12269_14_gram51_run0 := by decide +kernel

private theorem box12269_14_gram51_run : box12269_14_gram50_left.bind (run row12269Orientation.signs 2 0x64b9b632) = box12269_14_gram51_run0 :=
  box12269_14_gram51_run0_eq

private def box12269_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram51_run0 0 0 3 6 (51347244694184) false).map Grid.toRows)
private def box12269_14_gram51_left : Option (Grid 12) := box12269_14_gram51_leftRows.map Grid.ofRows
private theorem box12269_14_gram51_left_eq : splitChild? row12269Orientation.signs box12269_14_gram51_run0 0 0 3 6 (51347244694184) false = box12269_14_gram51_left := by decide +kernel

private def box12269_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram51_run0 0 0 3 6 (51347244694184) true).map Grid.toRows)
private def box12269_14_gram51_right : Option (Grid 12) := box12269_14_gram51_rightRows.map Grid.ofRows
private theorem box12269_14_gram51_right_eq : splitChild? row12269Orientation.signs box12269_14_gram51_run0 0 0 3 6 (51347244694184) true = box12269_14_gram51_right := by decide +kernel

private def box12269_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram51_left.bind (run row12269Orientation.signs 7 0xa19491b2a6719276976372636132))).map Grid.toRows)
private def box12269_14_gram52_run0 : Option (Grid 12) := box12269_14_gram52_run0Rows.map Grid.ofRows
private theorem box12269_14_gram52_run0_eq : (box12269_14_gram51_left.bind (run row12269Orientation.signs 7 0xa19491b2a6719276976372636132)) = box12269_14_gram52_run0 := by decide +kernel

private theorem box12269_14_gram52_run : box12269_14_gram51_left.bind (run row12269Orientation.signs 7 0xa19491b2a6719276976372636132) = box12269_14_gram52_run0 :=
  box12269_14_gram52_run0_eq

private def box12269_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram52_run0 0 0 3 6 (40062803476447) false).map Grid.toRows)
private def box12269_14_gram52_left : Option (Grid 12) := box12269_14_gram52_leftRows.map Grid.ofRows
private theorem box12269_14_gram52_left_eq : splitChild? row12269Orientation.signs box12269_14_gram52_run0 0 0 3 6 (40062803476447) false = box12269_14_gram52_left := by decide +kernel

private def box12269_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram52_run0 0 0 3 6 (40062803476447) true).map Grid.toRows)
private def box12269_14_gram52_right : Option (Grid 12) := box12269_14_gram52_rightRows.map Grid.ofRows
private theorem box12269_14_gram52_right_eq : splitChild? row12269Orientation.signs box12269_14_gram52_run0 0 0 3 6 (40062803476447) true = box12269_14_gram52_right := by decide +kernel

private def box12269_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram52_left.bind (run row12269Orientation.signs 23 0x619464304031432142104391403142969276976391b2936243919276976391b29362927697637263936261326032))).map Grid.toRows)
private def box12269_14_gram53_run0 : Option (Grid 12) := box12269_14_gram53_run0Rows.map Grid.ofRows
private theorem box12269_14_gram53_run0_eq : (box12269_14_gram52_left.bind (run row12269Orientation.signs 23 0x619464304031432142104391403142969276976391b2936243919276976391b29362927697637263936261326032)) = box12269_14_gram53_run0 := by decide +kernel

private theorem box12269_14_gram53_run : box12269_14_gram52_left.bind (run row12269Orientation.signs 23 0x619464304031432142104391403142969276976391b2936243919276976391b29362927697637263936261326032) = box12269_14_gram53_run0 :=
  box12269_14_gram53_run0_eq

def box12269_14_gram53 : Tree 12 := .close 23 0x619464304031432142104391403142969276976391b2936243919276976391b29362927697637263936261326032
private theorem box12269_14_gram53_checked : box12269_14_gram53.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram52_left = true :=
  Tree.checkToFrom_close_eq box12269_14_gram53_run (by decide +kernel)

private def box12269_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram52_right.bind (run row12269Orientation.signs 24 0x61946430403143214210429664304391403191b2b1a24391a276936292b1a671a1b291b2b1a2a2769276726361326032))).map Grid.toRows)
private def box12269_14_gram54_run0 : Option (Grid 12) := box12269_14_gram54_run0Rows.map Grid.ofRows
private theorem box12269_14_gram54_run0_eq : (box12269_14_gram52_right.bind (run row12269Orientation.signs 24 0x61946430403143214210429664304391403191b2b1a24391a276936292b1a671a1b291b2b1a2a2769276726361326032)) = box12269_14_gram54_run0 := by decide +kernel

private theorem box12269_14_gram54_run : box12269_14_gram52_right.bind (run row12269Orientation.signs 24 0x61946430403143214210429664304391403191b2b1a24391a276936292b1a671a1b291b2b1a2a2769276726361326032) = box12269_14_gram54_run0 :=
  box12269_14_gram54_run0_eq

def box12269_14_gram54 : Tree 12 := .close 24 0x61946430403143214210429664304391403191b2b1a24391a276936292b1a671a1b291b2b1a2a2769276726361326032
private theorem box12269_14_gram54_checked : box12269_14_gram54.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box12269_14_gram54_run (by decide +kernel)

def box12269_14_gram52 : Tree 12 := .split 7 0xa19491b2a6719276976372636132 3 6 (40062803476447) box12269_14_gram53 box12269_14_gram54
private theorem box12269_14_gram52_checked : box12269_14_gram52.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram51_left = true :=
  Tree.checkToFrom_split_eq box12269_14_gram52_run box12269_14_gram52_left_eq box12269_14_gram52_right_eq box12269_14_gram53_checked box12269_14_gram54_checked

private def box12269_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram51_right.bind (run row12269Orientation.signs 16 0xb6a7a1b2b721a276b132a671a1b2b362b6a7a2767132a671a271b72172636132))).map Grid.toRows)
private def box12269_14_gram55_run0 : Option (Grid 12) := box12269_14_gram55_run0Rows.map Grid.ofRows
private theorem box12269_14_gram55_run0_eq : (box12269_14_gram51_right.bind (run row12269Orientation.signs 16 0xb6a7a1b2b721a276b132a671a1b2b362b6a7a2767132a671a271b72172636132)) = box12269_14_gram55_run0 := by decide +kernel

private theorem box12269_14_gram55_run : box12269_14_gram51_right.bind (run row12269Orientation.signs 16 0xb6a7a1b2b721a276b132a671a1b2b362b6a7a2767132a671a271b72172636132) = box12269_14_gram55_run0 :=
  box12269_14_gram55_run0_eq

private def box12269_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram55_run0 0 0 3 6 (62631685911921) false).map Grid.toRows)
private def box12269_14_gram55_left : Option (Grid 12) := box12269_14_gram55_leftRows.map Grid.ofRows
private theorem box12269_14_gram55_left_eq : splitChild? row12269Orientation.signs box12269_14_gram55_run0 0 0 3 6 (62631685911921) false = box12269_14_gram55_left := by decide +kernel

private def box12269_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram55_run0 0 0 3 6 (62631685911921) true).map Grid.toRows)
private def box12269_14_gram55_right : Option (Grid 12) := box12269_14_gram55_rightRows.map Grid.ofRows
private theorem box12269_14_gram55_right_eq : splitChild? row12269Orientation.signs box12269_14_gram55_run0 0 0 3 6 (62631685911921) true = box12269_14_gram55_right := by decide +kernel

private def box12269_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram55_left.bind (run row12269Orientation.signs 32 0x91a4a9b2a1b291b2b1a2b98292b192b6a276a285a19491b2b1a2a671a941a5b8b6a7a276a194a8b2a5b2a1b291b2b1a2a671a271a941b721a276a194a1b291b2b1327132a671a27692767263b3626132a671))).map Grid.toRows)
private def box12269_14_gram56_run0 : Option (Grid 12) := box12269_14_gram56_run0Rows.map Grid.ofRows
private theorem box12269_14_gram56_run0_eq : (box12269_14_gram55_left.bind (run row12269Orientation.signs 32 0x91a4a9b2a1b291b2b1a2b98292b192b6a276a285a19491b2b1a2a671a941a5b8b6a7a276a194a8b2a5b2a1b291b2b1a2a671a271a941b721a276a194a1b291b2b1327132a671a27692767263b3626132a671)) = box12269_14_gram56_run0 := by decide +kernel

private def box12269_14_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram56_run0.bind (run row12269Orientation.signs 9 0x91a4a9b2a1b291b2b1a2b98292b192b6a276))).map Grid.toRows)
private def box12269_14_gram56_run32 : Option (Grid 12) := box12269_14_gram56_run32Rows.map Grid.ofRows
private theorem box12269_14_gram56_run32_eq : (box12269_14_gram56_run0.bind (run row12269Orientation.signs 9 0x91a4a9b2a1b291b2b1a2b98292b192b6a276)) = box12269_14_gram56_run32 := by decide +kernel

private theorem box12269_14_gram56_run : box12269_14_gram55_left.bind (run row12269Orientation.signs 41 0x91a4a9b2a1b291b2b1a2b98292b192b6a276a285a19491b2b1a2a671a941a5b8b6a7a276a194a8b2a5b2a1b291b2b1a2a671a271a941b721a276a194a1b291b2b1327132a671a27692767263b3626132a671) = box12269_14_gram56_run32 :=
  run_from_eq row12269Orientation.signs 32 9 0x91a4a9b2a1b291b2b1a2b98292b192b6a276a285a19491b2b1a2a671a941a5b8b6a7a276a194a8b2a5b2a1b291b2b1a2a671a271a941b721a276a194a1b291b2b1327132a671a27692767263b3626132a671 box12269_14_gram56_run0_eq (box12269_14_gram56_run32_eq)

def box12269_14_gram56 : Tree 12 := .close 41 0x91a4a9b2a1b291b2b1a2b98292b192b6a276a285a19491b2b1a2a671a941a5b8b6a7a276a194a8b2a5b2a1b291b2b1a2a671a271a941b721a276a194a1b291b2b1327132a671a27692767263b3626132a671
private theorem box12269_14_gram56_checked : box12269_14_gram56.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram55_left = true :=
  Tree.checkToFrom_close_eq box12269_14_gram56_run (by decide +kernel)

private def box12269_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram55_right.bind (run row12269Orientation.signs 32 0xb196b183918381b2b172b3629362b13292b172b1b6a792b6b183816386b2b362a671b721b6a7a1b2b1327132a671a271b7217130a276a19472637063a1b291b2b362b162b63261326032a671a271))).map Grid.toRows)
private def box12269_14_gram57_run0 : Option (Grid 12) := box12269_14_gram57_run0Rows.map Grid.ofRows
private theorem box12269_14_gram57_run0_eq : (box12269_14_gram55_right.bind (run row12269Orientation.signs 32 0xb196b183918381b2b172b3629362b13292b172b1b6a792b6b183816386b2b362a671b721b6a7a1b2b1327132a671a271b7217130a276a19472637063a1b291b2b362b162b63261326032a671a271)) = box12269_14_gram57_run0 := by decide +kernel

private def box12269_14_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram57_run0.bind (run row12269Orientation.signs 7 0xb196b183918381b2b172b3629362))).map Grid.toRows)
private def box12269_14_gram57_run32 : Option (Grid 12) := box12269_14_gram57_run32Rows.map Grid.ofRows
private theorem box12269_14_gram57_run32_eq : (box12269_14_gram57_run0.bind (run row12269Orientation.signs 7 0xb196b183918381b2b172b3629362)) = box12269_14_gram57_run32 := by decide +kernel

private theorem box12269_14_gram57_run : box12269_14_gram55_right.bind (run row12269Orientation.signs 39 0xb196b183918381b2b172b3629362b13292b172b1b6a792b6b183816386b2b362a671b721b6a7a1b2b1327132a671a271b7217130a276a19472637063a1b291b2b362b162b63261326032a671a271) = box12269_14_gram57_run32 :=
  run_from_eq row12269Orientation.signs 32 7 0xb196b183918381b2b172b3629362b13292b172b1b6a792b6b183816386b2b362a671b721b6a7a1b2b1327132a671a271b7217130a276a19472637063a1b291b2b362b162b63261326032a671a271 box12269_14_gram57_run0_eq (box12269_14_gram57_run32_eq)

def box12269_14_gram57 : Tree 12 := .close 39 0xb196b183918381b2b172b3629362b13292b172b1b6a792b6b183816386b2b362a671b721b6a7a1b2b1327132a671a271b7217130a276a19472637063a1b291b2b362b162b63261326032a671a271
private theorem box12269_14_gram57_checked : box12269_14_gram57.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram55_right = true :=
  Tree.checkToFrom_close_eq box12269_14_gram57_run (by decide +kernel)

def box12269_14_gram55 : Tree 12 := .split 16 0xb6a7a1b2b721a276b132a671a1b2b362b6a7a2767132a671a271b72172636132 3 6 (62631685911921) box12269_14_gram56 box12269_14_gram57
private theorem box12269_14_gram55_checked : box12269_14_gram55.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram51_right = true :=
  Tree.checkToFrom_split_eq box12269_14_gram55_run box12269_14_gram55_left_eq box12269_14_gram55_right_eq box12269_14_gram56_checked box12269_14_gram57_checked

def box12269_14_gram51 : Tree 12 := .split 2 0x64b9b632 3 6 (51347244694184) box12269_14_gram52 box12269_14_gram55
private theorem box12269_14_gram51_checked : box12269_14_gram51.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram50_left = true :=
  Tree.checkToFrom_split_eq box12269_14_gram51_run box12269_14_gram51_left_eq box12269_14_gram51_right_eq box12269_14_gram52_checked box12269_14_gram55_checked

private def box12269_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram50_right.bind (run row12269Orientation.signs 5 0xb6a7b721b62172636132))).map Grid.toRows)
private def box12269_14_gram58_run0 : Option (Grid 12) := box12269_14_gram58_run0Rows.map Grid.ofRows
private theorem box12269_14_gram58_run0_eq : (box12269_14_gram50_right.bind (run row12269Orientation.signs 5 0xb6a7b721b62172636132)) = box12269_14_gram58_run0 := by decide +kernel

private theorem box12269_14_gram58_run : box12269_14_gram50_right.bind (run row12269Orientation.signs 5 0xb6a7b721b62172636132) = box12269_14_gram58_run0 :=
  box12269_14_gram58_run0_eq

private def box12269_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram58_run0 0 0 3 6 (96485009565133) false).map Grid.toRows)
private def box12269_14_gram58_left : Option (Grid 12) := box12269_14_gram58_leftRows.map Grid.ofRows
private theorem box12269_14_gram58_left_eq : splitChild? row12269Orientation.signs box12269_14_gram58_run0 0 0 3 6 (96485009565133) false = box12269_14_gram58_left := by decide +kernel

private def box12269_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram58_run0 0 0 3 6 (96485009565133) true).map Grid.toRows)
private def box12269_14_gram58_right : Option (Grid 12) := box12269_14_gram58_rightRows.map Grid.ofRows
private theorem box12269_14_gram58_right_eq : splitChild? row12269Orientation.signs box12269_14_gram58_run0 0 0 3 6 (96485009565133) true = box12269_14_gram58_right := by decide +kernel

private def box12269_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram58_left.bind (run row12269Orientation.signs 11 0x107371b2b162b6a77132a671b7217263706361326032))).map Grid.toRows)
private def box12269_14_gram59_run0 : Option (Grid 12) := box12269_14_gram59_run0Rows.map Grid.ofRows
private theorem box12269_14_gram59_run0_eq : (box12269_14_gram58_left.bind (run row12269Orientation.signs 11 0x107371b2b162b6a77132a671b7217263706361326032)) = box12269_14_gram59_run0 := by decide +kernel

private theorem box12269_14_gram59_run : box12269_14_gram58_left.bind (run row12269Orientation.signs 11 0x107371b2b162b6a77132a671b7217263706361326032) = box12269_14_gram59_run0 :=
  box12269_14_gram59_run0_eq

def box12269_14_gram59 : Tree 12 := .close 11 0x107371b2b162b6a77132a671b7217263706361326032
private theorem box12269_14_gram59_checked : box12269_14_gram59.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram58_left = true :=
  Tree.checkToFrom_close_eq box12269_14_gram59_run (by decide +kernel)

private def box12269_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram58_right.bind (run row12269Orientation.signs 4 0x21b77263b1626132))).map Grid.toRows)
private def box12269_14_gram60_run0 : Option (Grid 12) := box12269_14_gram60_run0Rows.map Grid.ofRows
private theorem box12269_14_gram60_run0_eq : (box12269_14_gram58_right.bind (run row12269Orientation.signs 4 0x21b77263b1626132)) = box12269_14_gram60_run0 := by decide +kernel

private theorem box12269_14_gram60_run : box12269_14_gram58_right.bind (run row12269Orientation.signs 4 0x21b77263b1626132) = box12269_14_gram60_run0 :=
  box12269_14_gram60_run0_eq

def box12269_14_gram60 : Tree 12 := .close 4 0x21b77263b1626132
private theorem box12269_14_gram60_checked : box12269_14_gram60.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box12269_14_gram60_run (by decide +kernel)

def box12269_14_gram58 : Tree 12 := .split 5 0xb6a7b721b62172636132 3 6 (96485009565133) box12269_14_gram59 box12269_14_gram60
private theorem box12269_14_gram58_checked : box12269_14_gram58.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram50_right = true :=
  Tree.checkToFrom_split_eq box12269_14_gram58_run box12269_14_gram58_left_eq box12269_14_gram58_right_eq box12269_14_gram59_checked box12269_14_gram60_checked

def box12269_14_gram50 : Tree 12 := .split 25 0xb65292b1b2856582b18282b5b2858632813282b5b28582b5b28582b5b28582b5b28582b5b285b183b38282b5b28582318120 3 6 (73916127129659) box12269_14_gram51 box12269_14_gram58
private theorem box12269_14_gram50_checked : box12269_14_gram50.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram49_left = true :=
  Tree.checkToFrom_split_eq box12269_14_gram50_run box12269_14_gram50_left_eq box12269_14_gram50_right_eq box12269_14_gram51_checked box12269_14_gram58_checked

private theorem box12269_14_gram61_run : box12269_14_gram49_right.bind (run row12269Orientation.signs 0 0x0) = box12269_14_gram49_right :=
  run_from_zero row12269Orientation.signs 0 box12269_14_gram49_right

private def box12269_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram49_right 0 0 3 6 (73916127129659) false).map Grid.toRows)
private def box12269_14_gram61_left : Option (Grid 12) := box12269_14_gram61_leftRows.map Grid.ofRows
private theorem box12269_14_gram61_left_eq : splitChild? row12269Orientation.signs box12269_14_gram49_right 0 0 3 6 (73916127129659) false = box12269_14_gram61_left := by decide +kernel

private def box12269_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram49_right 0 0 3 6 (73916127129659) true).map Grid.toRows)
private def box12269_14_gram61_right : Option (Grid 12) := box12269_14_gram61_rightRows.map Grid.ofRows
private theorem box12269_14_gram61_right_eq : splitChild? row12269Orientation.signs box12269_14_gram49_right 0 0 3 6 (73916127129659) true = box12269_14_gram61_right := by decide +kernel

private def box12269_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram61_left.bind (run row12269Orientation.signs 2 0x61326032))).map Grid.toRows)
private def box12269_14_gram62_run0 : Option (Grid 12) := box12269_14_gram62_run0Rows.map Grid.ofRows
private theorem box12269_14_gram62_run0_eq : (box12269_14_gram61_left.bind (run row12269Orientation.signs 2 0x61326032)) = box12269_14_gram62_run0 := by decide +kernel

private theorem box12269_14_gram62_run : box12269_14_gram61_left.bind (run row12269Orientation.signs 2 0x61326032) = box12269_14_gram62_run0 :=
  box12269_14_gram62_run0_eq

private def box12269_14_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram62_run0 0 0 2 8 (-57567555728344) false).map Grid.toRows)
private def box12269_14_gram62_left : Option (Grid 12) := box12269_14_gram62_leftRows.map Grid.ofRows
private theorem box12269_14_gram62_left_eq : splitChild? row12269Orientation.signs box12269_14_gram62_run0 0 0 2 8 (-57567555728344) false = box12269_14_gram62_left := by decide +kernel

private def box12269_14_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram62_run0 0 0 2 8 (-57567555728344) true).map Grid.toRows)
private def box12269_14_gram62_right : Option (Grid 12) := box12269_14_gram62_rightRows.map Grid.ofRows
private theorem box12269_14_gram62_right_eq : splitChild? row12269Orientation.signs box12269_14_gram62_run0 0 0 2 8 (-57567555728344) true = box12269_14_gram62_right := by decide +kernel

private def box12269_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram62_left.bind (run row12269Orientation.signs 1 0xb285))).map Grid.toRows)
private def box12269_14_gram63_run0 : Option (Grid 12) := box12269_14_gram63_run0Rows.map Grid.ofRows
private theorem box12269_14_gram63_run0_eq : (box12269_14_gram62_left.bind (run row12269Orientation.signs 1 0xb285)) = box12269_14_gram63_run0 := by decide +kernel

private theorem box12269_14_gram63_run : box12269_14_gram62_left.bind (run row12269Orientation.signs 1 0xb285) = box12269_14_gram63_run0 :=
  box12269_14_gram63_run0_eq

private def box12269_14_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram63_run0 0 0 3 6 (51347244694184) false).map Grid.toRows)
private def box12269_14_gram63_left : Option (Grid 12) := box12269_14_gram63_leftRows.map Grid.ofRows
private theorem box12269_14_gram63_left_eq : splitChild? row12269Orientation.signs box12269_14_gram63_run0 0 0 3 6 (51347244694184) false = box12269_14_gram63_left := by decide +kernel

private def box12269_14_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram63_run0 0 0 3 6 (51347244694184) true).map Grid.toRows)
private def box12269_14_gram63_right : Option (Grid 12) := box12269_14_gram63_rightRows.map Grid.ofRows
private theorem box12269_14_gram63_right_eq : splitChild? row12269Orientation.signs box12269_14_gram63_run0 0 0 3 6 (51347244694184) true = box12269_14_gram63_right := by decide +kernel

private def box12269_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram63_left.bind (run row12269Orientation.signs 11 0xa276b0525132a6719276726350635162b65265326132))).map Grid.toRows)
private def box12269_14_gram64_run0 : Option (Grid 12) := box12269_14_gram64_run0Rows.map Grid.ofRows
private theorem box12269_14_gram64_run0_eq : (box12269_14_gram63_left.bind (run row12269Orientation.signs 11 0xa276b0525132a6719276726350635162b65265326132)) = box12269_14_gram64_run0 := by decide +kernel

private theorem box12269_14_gram64_run : box12269_14_gram63_left.bind (run row12269Orientation.signs 11 0xa276b0525132a6719276726350635162b65265326132) = box12269_14_gram64_run0 :=
  box12269_14_gram64_run0_eq

private def box12269_14_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram64_run0 0 0 2 8 (-71962152463161) false).map Grid.toRows)
private def box12269_14_gram64_left : Option (Grid 12) := box12269_14_gram64_leftRows.map Grid.ofRows
private theorem box12269_14_gram64_left_eq : splitChild? row12269Orientation.signs box12269_14_gram64_run0 0 0 2 8 (-71962152463161) false = box12269_14_gram64_left := by decide +kernel

private def box12269_14_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram64_run0 0 0 2 8 (-71962152463161) true).map Grid.toRows)
private def box12269_14_gram64_right : Option (Grid 12) := box12269_14_gram64_rightRows.map Grid.ofRows
private theorem box12269_14_gram64_right_eq : splitChild? row12269Orientation.signs box12269_14_gram64_run0 0 0 2 8 (-71962152463161) true = box12269_14_gram64_right := by decide +kernel

private def box12269_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram64_left.bind (run row12269Orientation.signs 29 0xa673a3b2a241a3214296a1b2b182813264b992b6a276a6b381b2b632b132a321b6a7a194a1b291b2b382b721b320b120b285b182b08281328032))).map Grid.toRows)
private def box12269_14_gram65_run0 : Option (Grid 12) := box12269_14_gram65_run0Rows.map Grid.ofRows
private theorem box12269_14_gram65_run0_eq : (box12269_14_gram64_left.bind (run row12269Orientation.signs 29 0xa673a3b2a241a3214296a1b2b182813264b992b6a276a6b381b2b632b132a321b6a7a194a1b291b2b382b721b320b120b285b182b08281328032)) = box12269_14_gram65_run0 := by decide +kernel

private theorem box12269_14_gram65_run : box12269_14_gram64_left.bind (run row12269Orientation.signs 29 0xa673a3b2a241a3214296a1b2b182813264b992b6a276a6b381b2b632b132a321b6a7a194a1b291b2b382b721b320b120b285b182b08281328032) = box12269_14_gram65_run0 :=
  box12269_14_gram65_run0_eq

def box12269_14_gram65 : Tree 12 := .close 29 0xa673a3b2a241a3214296a1b2b182813264b992b6a276a6b381b2b632b132a321b6a7a194a1b291b2b382b721b320b120b285b182b08281328032
private theorem box12269_14_gram65_checked : box12269_14_gram65.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram64_left = true :=
  Tree.checkToFrom_close_eq box12269_14_gram65_run (by decide +kernel)

private def box12269_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram64_right.bind (run row12269Orientation.signs 30 0x8142849142818461425154215496429695869286927697837263816365826382918261828762936286329281862164b98163b6826182518286528132))).map Grid.toRows)
private def box12269_14_gram66_run0 : Option (Grid 12) := box12269_14_gram66_run0Rows.map Grid.ofRows
private theorem box12269_14_gram66_run0_eq : (box12269_14_gram64_right.bind (run row12269Orientation.signs 30 0x8142849142818461425154215496429695869286927697837263816365826382918261828762936286329281862164b98163b6826182518286528132)) = box12269_14_gram66_run0 := by decide +kernel

private theorem box12269_14_gram66_run : box12269_14_gram64_right.bind (run row12269Orientation.signs 30 0x8142849142818461425154215496429695869286927697837263816365826382918261828762936286329281862164b98163b6826182518286528132) = box12269_14_gram66_run0 :=
  box12269_14_gram66_run0_eq

def box12269_14_gram66 : Tree 12 := .close 30 0x8142849142818461425154215496429695869286927697837263816365826382918261828762936286329281862164b98163b6826182518286528132
private theorem box12269_14_gram66_checked : box12269_14_gram66.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram64_right = true :=
  Tree.checkToFrom_close_eq box12269_14_gram66_run (by decide +kernel)

def box12269_14_gram64 : Tree 12 := .split 11 0xa276b0525132a6719276726350635162b65265326132 2 8 (-71962152463161) box12269_14_gram65 box12269_14_gram66
private theorem box12269_14_gram64_checked : box12269_14_gram64.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram63_left = true :=
  Tree.checkToFrom_split_eq box12269_14_gram64_run box12269_14_gram64_left_eq box12269_14_gram64_right_eq box12269_14_gram65_checked box12269_14_gram66_checked

private def box12269_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram63_right.bind (run row12269Orientation.signs 23 0xa276a671a1b2a276a671a1b2b182b152b05251325120a276506365327132a6717263816370636582613260328630))).map Grid.toRows)
private def box12269_14_gram67_run0 : Option (Grid 12) := box12269_14_gram67_run0Rows.map Grid.ofRows
private theorem box12269_14_gram67_run0_eq : (box12269_14_gram63_right.bind (run row12269Orientation.signs 23 0xa276a671a1b2a276a671a1b2b182b152b05251325120a276506365327132a6717263816370636582613260328630)) = box12269_14_gram67_run0 := by decide +kernel

private theorem box12269_14_gram67_run : box12269_14_gram63_right.bind (run row12269Orientation.signs 23 0xa276a671a1b2a276a671a1b2b182b152b05251325120a276506365327132a6717263816370636582613260328630) = box12269_14_gram67_run0 :=
  box12269_14_gram67_run0_eq

private def box12269_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram67_run0 0 0 2 8 (-71962152463161) false).map Grid.toRows)
private def box12269_14_gram67_left : Option (Grid 12) := box12269_14_gram67_leftRows.map Grid.ofRows
private theorem box12269_14_gram67_left_eq : splitChild? row12269Orientation.signs box12269_14_gram67_run0 0 0 2 8 (-71962152463161) false = box12269_14_gram67_left := by decide +kernel

private def box12269_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram67_run0 0 0 2 8 (-71962152463161) true).map Grid.toRows)
private def box12269_14_gram67_right : Option (Grid 12) := box12269_14_gram67_rightRows.map Grid.ofRows
private theorem box12269_14_gram67_right_eq : splitChild? row12269Orientation.signs box12269_14_gram67_run0 0 0 2 8 (-71962152463161) true = box12269_14_gram67_right := by decide +kernel

private def box12269_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram67_left.bind (run row12269Orientation.signs 18 0xb2a3a273a263a3b2b382b362a321a2b0b320b6a7a076b285a1b2a0b2b182b0828032b721))).map Grid.toRows)
private def box12269_14_gram68_run0 : Option (Grid 12) := box12269_14_gram68_run0Rows.map Grid.ofRows
private theorem box12269_14_gram68_run0_eq : (box12269_14_gram67_left.bind (run row12269Orientation.signs 18 0xb2a3a273a263a3b2b382b362a321a2b0b320b6a7a076b285a1b2a0b2b182b0828032b721)) = box12269_14_gram68_run0 := by decide +kernel

private theorem box12269_14_gram68_run : box12269_14_gram67_left.bind (run row12269Orientation.signs 18 0xb2a3a273a263a3b2b382b362a321a2b0b320b6a7a076b285a1b2a0b2b182b0828032b721) = box12269_14_gram68_run0 :=
  box12269_14_gram68_run0_eq

def box12269_14_gram68 : Tree 12 := .close 18 0xb2a3a273a263a3b2b382b362a321a2b0b320b6a7a076b285a1b2a0b2b182b0828032b721
private theorem box12269_14_gram68_checked : box12269_14_gram68.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram67_left = true :=
  Tree.checkToFrom_close_eq box12269_14_gram68_run (by decide +kernel)

private def box12269_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram67_right.bind (run row12269Orientation.signs 2 0x86528632))).map Grid.toRows)
private def box12269_14_gram69_run0 : Option (Grid 12) := box12269_14_gram69_run0Rows.map Grid.ofRows
private theorem box12269_14_gram69_run0_eq : (box12269_14_gram67_right.bind (run row12269Orientation.signs 2 0x86528632)) = box12269_14_gram69_run0 := by decide +kernel

private theorem box12269_14_gram69_run : box12269_14_gram67_right.bind (run row12269Orientation.signs 2 0x86528632) = box12269_14_gram69_run0 :=
  box12269_14_gram69_run0_eq

def box12269_14_gram69 : Tree 12 := .close 2 0x86528632
private theorem box12269_14_gram69_checked : box12269_14_gram69.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram67_right = true :=
  Tree.checkToFrom_close_eq box12269_14_gram69_run (by decide +kernel)

def box12269_14_gram67 : Tree 12 := .split 23 0xa276a671a1b2a276a671a1b2b182b152b05251325120a276506365327132a6717263816370636582613260328630 2 8 (-71962152463161) box12269_14_gram68 box12269_14_gram69
private theorem box12269_14_gram67_checked : box12269_14_gram67.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram63_right = true :=
  Tree.checkToFrom_split_eq box12269_14_gram67_run box12269_14_gram67_left_eq box12269_14_gram67_right_eq box12269_14_gram68_checked box12269_14_gram69_checked

def box12269_14_gram63 : Tree 12 := .split 1 0xb285 3 6 (51347244694184) box12269_14_gram64 box12269_14_gram67
private theorem box12269_14_gram63_checked : box12269_14_gram63.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram62_left = true :=
  Tree.checkToFrom_split_eq box12269_14_gram63_run box12269_14_gram63_left_eq box12269_14_gram63_right_eq box12269_14_gram64_checked box12269_14_gram67_checked

private def box12269_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram62_right.bind (run row12269Orientation.signs 8 0x81608630631061838163863281328032))).map Grid.toRows)
private def box12269_14_gram70_run0 : Option (Grid 12) := box12269_14_gram70_run0Rows.map Grid.ofRows
private theorem box12269_14_gram70_run0_eq : (box12269_14_gram62_right.bind (run row12269Orientation.signs 8 0x81608630631061838163863281328032)) = box12269_14_gram70_run0 := by decide +kernel

private theorem box12269_14_gram70_run : box12269_14_gram62_right.bind (run row12269Orientation.signs 8 0x81608630631061838163863281328032) = box12269_14_gram70_run0 :=
  box12269_14_gram70_run0_eq

def box12269_14_gram70 : Tree 12 := .close 8 0x81608630631061838163863281328032
private theorem box12269_14_gram70_checked : box12269_14_gram70.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram62_right = true :=
  Tree.checkToFrom_close_eq box12269_14_gram70_run (by decide +kernel)

def box12269_14_gram62 : Tree 12 := .split 2 0x61326032 2 8 (-57567555728344) box12269_14_gram63 box12269_14_gram70
private theorem box12269_14_gram62_checked : box12269_14_gram62.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram61_left = true :=
  Tree.checkToFrom_split_eq box12269_14_gram62_run box12269_14_gram62_left_eq box12269_14_gram62_right_eq box12269_14_gram63_checked box12269_14_gram70_checked

private def box12269_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram61_right.bind (run row12269Orientation.signs 2 0x61326032))).map Grid.toRows)
private def box12269_14_gram71_run0 : Option (Grid 12) := box12269_14_gram71_run0Rows.map Grid.ofRows
private theorem box12269_14_gram71_run0_eq : (box12269_14_gram61_right.bind (run row12269Orientation.signs 2 0x61326032)) = box12269_14_gram71_run0 := by decide +kernel

private theorem box12269_14_gram71_run : box12269_14_gram61_right.bind (run row12269Orientation.signs 2 0x61326032) = box12269_14_gram71_run0 :=
  box12269_14_gram71_run0_eq

private def box12269_14_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram71_run0 0 0 2 8 (-57567555728344) false).map Grid.toRows)
private def box12269_14_gram71_left : Option (Grid 12) := box12269_14_gram71_leftRows.map Grid.ofRows
private theorem box12269_14_gram71_left_eq : splitChild? row12269Orientation.signs box12269_14_gram71_run0 0 0 2 8 (-57567555728344) false = box12269_14_gram71_left := by decide +kernel

private def box12269_14_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram71_run0 0 0 2 8 (-57567555728344) true).map Grid.toRows)
private def box12269_14_gram71_right : Option (Grid 12) := box12269_14_gram71_rightRows.map Grid.ofRows
private theorem box12269_14_gram71_right_eq : splitChild? row12269Orientation.signs box12269_14_gram71_run0 0 0 2 8 (-57567555728344) true = box12269_14_gram71_right := by decide +kernel

private def box12269_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram71_left.bind (run row12269Orientation.signs 6 0xb1836582b38281628630b285))).map Grid.toRows)
private def box12269_14_gram72_run0 : Option (Grid 12) := box12269_14_gram72_run0Rows.map Grid.ofRows
private theorem box12269_14_gram72_run0_eq : (box12269_14_gram71_left.bind (run row12269Orientation.signs 6 0xb1836582b38281628630b285)) = box12269_14_gram72_run0 := by decide +kernel

private theorem box12269_14_gram72_run : box12269_14_gram71_left.bind (run row12269Orientation.signs 6 0xb1836582b38281628630b285) = box12269_14_gram72_run0 :=
  box12269_14_gram72_run0_eq

private def box12269_14_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram72_run0 0 0 3 6 (96485009565133) false).map Grid.toRows)
private def box12269_14_gram72_left : Option (Grid 12) := box12269_14_gram72_leftRows.map Grid.ofRows
private theorem box12269_14_gram72_left_eq : splitChild? row12269Orientation.signs box12269_14_gram72_run0 0 0 3 6 (96485009565133) false = box12269_14_gram72_left := by decide +kernel

private def box12269_14_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12269Orientation.signs box12269_14_gram72_run0 0 0 3 6 (96485009565133) true).map Grid.toRows)
private def box12269_14_gram72_right : Option (Grid 12) := box12269_14_gram72_rightRows.map Grid.ofRows
private theorem box12269_14_gram72_right_eq : splitChild? row12269Orientation.signs box12269_14_gram72_run0 0 0 3 6 (96485009565133) true = box12269_14_gram72_right := by decide +kernel

private def box12269_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram72_left.bind (run row12269Orientation.signs 32 0xb172b152b1325132b271b183b382b362b6a7a671b721a1b2b162713272b1a271b6a7a276a194a1b291b2b162713292b172b1a671a271b721b6a7a194a1b291b2b162a671a271b6a7a276a194a1b291b2a671a271b721a276a1b292b1a671a271a276b685a194a1b291b2b18281627132a671a27151209286a27672635063865265326132))).map Grid.toRows)
private def box12269_14_gram73_run0 : Option (Grid 12) := box12269_14_gram73_run0Rows.map Grid.ofRows
private theorem box12269_14_gram73_run0_eq : (box12269_14_gram72_left.bind (run row12269Orientation.signs 32 0xb172b152b1325132b271b183b382b362b6a7a671b721a1b2b162713272b1a271b6a7a276a194a1b291b2b162713292b172b1a671a271b721b6a7a194a1b291b2b162a671a271b6a7a276a194a1b291b2a671a271b721a276a1b292b1a671a271a276b685a194a1b291b2b18281627132a671a27151209286a27672635063865265326132)) = box12269_14_gram73_run0 := by decide +kernel

private def box12269_14_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram73_run0.bind (run row12269Orientation.signs 32 0xb172b152b1325132b271b183b382b362b6a7a671b721a1b2b162713272b1a271b6a7a276a194a1b291b2b162713292b172b1a671a271b721b6a7a194a1b291b2b162a671))).map Grid.toRows)
private def box12269_14_gram73_run32 : Option (Grid 12) := box12269_14_gram73_run32Rows.map Grid.ofRows
private theorem box12269_14_gram73_run32_eq : (box12269_14_gram73_run0.bind (run row12269Orientation.signs 32 0xb172b152b1325132b271b183b382b362b6a7a671b721a1b2b162713272b1a271b6a7a276a194a1b291b2b162713292b172b1a671a271b721b6a7a194a1b291b2b162a671)) = box12269_14_gram73_run32 := by decide +kernel

private def box12269_14_gram73_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram73_run32.bind (run row12269Orientation.signs 2 0xb172b152))).map Grid.toRows)
private def box12269_14_gram73_run64 : Option (Grid 12) := box12269_14_gram73_run64Rows.map Grid.ofRows
private theorem box12269_14_gram73_run64_eq : (box12269_14_gram73_run32.bind (run row12269Orientation.signs 2 0xb172b152)) = box12269_14_gram73_run64 := by decide +kernel

private theorem box12269_14_gram73_run : box12269_14_gram72_left.bind (run row12269Orientation.signs 66 0xb172b152b1325132b271b183b382b362b6a7a671b721a1b2b162713272b1a271b6a7a276a194a1b291b2b162713292b172b1a671a271b721b6a7a194a1b291b2b162a671a271b6a7a276a194a1b291b2a671a271b721a276a1b292b1a671a271a276b685a194a1b291b2b18281627132a671a27151209286a27672635063865265326132) = box12269_14_gram73_run64 :=
  run_from_eq row12269Orientation.signs 32 34 0xb172b152b1325132b271b183b382b362b6a7a671b721a1b2b162713272b1a271b6a7a276a194a1b291b2b162713292b172b1a671a271b721b6a7a194a1b291b2b162a671a271b6a7a276a194a1b291b2a671a271b721a276a1b292b1a671a271a276b685a194a1b291b2b18281627132a671a27151209286a27672635063865265326132 box12269_14_gram73_run0_eq (run_from_eq row12269Orientation.signs 32 2 0xb172b152b1325132b271b183b382b362b6a7a671b721a1b2b162713272b1a271b6a7a276a194a1b291b2b162713292b172b1a671a271b721b6a7a194a1b291b2b162a671 box12269_14_gram73_run32_eq (box12269_14_gram73_run64_eq))

def box12269_14_gram73 : Tree 12 := .close 66 0xb172b152b1325132b271b183b382b362b6a7a671b721a1b2b162713272b1a271b6a7a276a194a1b291b2b162713292b172b1a671a271b721b6a7a194a1b291b2b162a671a271b6a7a276a194a1b291b2a671a271b721a276a1b292b1a671a271a276b685a194a1b291b2b18281627132a671a27151209286a27672635063865265326132
private theorem box12269_14_gram73_checked : box12269_14_gram73.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram72_left = true :=
  Tree.checkToFrom_close_eq box12269_14_gram73_run (by decide +kernel)

private def box12269_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram72_right.bind (run row12269Orientation.signs 10 0xb172713272b17263b18281626132862186306130))).map Grid.toRows)
private def box12269_14_gram74_run0 : Option (Grid 12) := box12269_14_gram74_run0Rows.map Grid.ofRows
private theorem box12269_14_gram74_run0_eq : (box12269_14_gram72_right.bind (run row12269Orientation.signs 10 0xb172713272b17263b18281626132862186306130)) = box12269_14_gram74_run0 := by decide +kernel

private theorem box12269_14_gram74_run : box12269_14_gram72_right.bind (run row12269Orientation.signs 10 0xb172713272b17263b18281626132862186306130) = box12269_14_gram74_run0 :=
  box12269_14_gram74_run0_eq

def box12269_14_gram74 : Tree 12 := .close 10 0xb172713272b17263b18281626132862186306130
private theorem box12269_14_gram74_checked : box12269_14_gram74.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram72_right = true :=
  Tree.checkToFrom_close_eq box12269_14_gram74_run (by decide +kernel)

def box12269_14_gram72 : Tree 12 := .split 6 0xb1836582b38281628630b285 3 6 (96485009565133) box12269_14_gram73 box12269_14_gram74
private theorem box12269_14_gram72_checked : box12269_14_gram72.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram71_left = true :=
  Tree.checkToFrom_split_eq box12269_14_gram72_run box12269_14_gram72_left_eq box12269_14_gram72_right_eq box12269_14_gram73_checked box12269_14_gram74_checked

private def box12269_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12269_14_gram71_right.bind (run row12269Orientation.signs 3 0x816286328132))).map Grid.toRows)
private def box12269_14_gram75_run0 : Option (Grid 12) := box12269_14_gram75_run0Rows.map Grid.ofRows
private theorem box12269_14_gram75_run0_eq : (box12269_14_gram71_right.bind (run row12269Orientation.signs 3 0x816286328132)) = box12269_14_gram75_run0 := by decide +kernel

private theorem box12269_14_gram75_run : box12269_14_gram71_right.bind (run row12269Orientation.signs 3 0x816286328132) = box12269_14_gram75_run0 :=
  box12269_14_gram75_run0_eq

def box12269_14_gram75 : Tree 12 := .close 3 0x816286328132
private theorem box12269_14_gram75_checked : box12269_14_gram75.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram71_right = true :=
  Tree.checkToFrom_close_eq box12269_14_gram75_run (by decide +kernel)

def box12269_14_gram71 : Tree 12 := .split 2 0x61326032 2 8 (-57567555728344) box12269_14_gram72 box12269_14_gram75
private theorem box12269_14_gram71_checked : box12269_14_gram71.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram61_right = true :=
  Tree.checkToFrom_split_eq box12269_14_gram71_run box12269_14_gram71_left_eq box12269_14_gram71_right_eq box12269_14_gram72_checked box12269_14_gram75_checked

def box12269_14_gram61 : Tree 12 := .split 0 0x0 3 6 (73916127129659) box12269_14_gram62 box12269_14_gram71
private theorem box12269_14_gram61_checked : box12269_14_gram61.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram49_right = true :=
  Tree.checkToFrom_split_eq box12269_14_gram61_run box12269_14_gram61_left_eq box12269_14_gram61_right_eq box12269_14_gram62_checked box12269_14_gram71_checked

def box12269_14_gram49 : Tree 12 := .split 17 0xa6713210613221304210321021303210213032102130321061302130321060322130 2 8 (-86356749197977) box12269_14_gram50 box12269_14_gram61
theorem box12269_14_gram49_checked : box12269_14_gram49.checkToFrom row12269Orientation.signs (fun _ => false) box12269_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box12269_14_gram49_run box12269_14_gram49_left_eq box12269_14_gram49_right_eq box12269_14_gram50_checked box12269_14_gram61_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
