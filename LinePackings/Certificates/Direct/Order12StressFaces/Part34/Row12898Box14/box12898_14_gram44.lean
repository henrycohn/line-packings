module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part34.Row12898Box14.Bounds

/-! # Gram checks for row 12898 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12898_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram43_left.bind (run row12898Orientation.signs 2 0x61a77263))).map Grid.toRows)
private def box12898_14_gram44_run0 : Option (Grid 12) := box12898_14_gram44_run0Rows.map Grid.ofRows
private theorem box12898_14_gram44_run0_eq : (box12898_14_gram43_left.bind (run row12898Orientation.signs 2 0x61a77263)) = box12898_14_gram44_run0 := by decide +kernel

private theorem box12898_14_gram44_run : box12898_14_gram43_left.bind (run row12898Orientation.signs 2 0x61a77263) = box12898_14_gram44_run0 :=
  box12898_14_gram44_run0_eq

private def box12898_14_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram44_run0 0 0 7 8 (138382848598305) false).map Grid.toRows)
private def box12898_14_gram44_left : Option (Grid 12) := box12898_14_gram44_leftRows.map Grid.ofRows
private theorem box12898_14_gram44_left_eq : splitChild? row12898Orientation.signs box12898_14_gram44_run0 0 0 7 8 (138382848598305) false = box12898_14_gram44_left := by decide +kernel

private def box12898_14_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram44_run0 0 0 7 8 (138382848598305) true).map Grid.toRows)
private def box12898_14_gram44_right : Option (Grid 12) := box12898_14_gram44_rightRows.map Grid.ofRows
private theorem box12898_14_gram44_right_eq : splitChild? row12898Orientation.signs box12898_14_gram44_run0 0 0 7 8 (138382848598305) true = box12898_14_gram44_right := by decide +kernel

private def box12898_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram44_left.bind (run row12898Orientation.signs 3 0x978393b8b387))).map Grid.toRows)
private def box12898_14_gram45_run0 : Option (Grid 12) := box12898_14_gram45_run0Rows.map Grid.ofRows
private theorem box12898_14_gram45_run0_eq : (box12898_14_gram44_left.bind (run row12898Orientation.signs 3 0x978393b8b387)) = box12898_14_gram45_run0 := by decide +kernel

private theorem box12898_14_gram45_run : box12898_14_gram44_left.bind (run row12898Orientation.signs 3 0x978393b8b387) = box12898_14_gram45_run0 :=
  box12898_14_gram45_run0_eq

private def box12898_14_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram45_run0 0 0 6 7 (40062803476447) false).map Grid.toRows)
private def box12898_14_gram45_left : Option (Grid 12) := box12898_14_gram45_leftRows.map Grid.ofRows
private theorem box12898_14_gram45_left_eq : splitChild? row12898Orientation.signs box12898_14_gram45_run0 0 0 6 7 (40062803476447) false = box12898_14_gram45_left := by decide +kernel

private def box12898_14_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram45_run0 0 0 6 7 (40062803476447) true).map Grid.toRows)
private def box12898_14_gram45_right : Option (Grid 12) := box12898_14_gram45_rightRows.map Grid.ofRows
private theorem box12898_14_gram45_right_eq : splitChild? row12898Orientation.signs box12898_14_gram45_run0 0 0 6 7 (40062803476447) true = box12898_14_gram45_right := by decide +kernel

private def box12898_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram45_left.bind (run row12898Orientation.signs 31 0x60988496917690767063903164986197849691766194649884969176619464a3917264988496a376937664a375b972b963b861a7b68772a69786a376b673))).map Grid.toRows)
private def box12898_14_gram46_run0 : Option (Grid 12) := box12898_14_gram46_run0Rows.map Grid.ofRows
private theorem box12898_14_gram46_run0_eq : (box12898_14_gram45_left.bind (run row12898Orientation.signs 31 0x60988496917690767063903164986197849691766194649884969176619464a3917264988496a376937664a375b972b963b861a7b68772a69786a376b673)) = box12898_14_gram46_run0 := by decide +kernel

private theorem box12898_14_gram46_run : box12898_14_gram45_left.bind (run row12898Orientation.signs 31 0x60988496917690767063903164986197849691766194649884969176619464a3917264988496a376937664a375b972b963b861a7b68772a69786a376b673) = box12898_14_gram46_run0 :=
  box12898_14_gram46_run0_eq

private def box12898_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram46_run0 0 0 7 8 (127816315621542) false).map Grid.toRows)
private def box12898_14_gram46_left : Option (Grid 12) := box12898_14_gram46_leftRows.map Grid.ofRows
private theorem box12898_14_gram46_left_eq : splitChild? row12898Orientation.signs box12898_14_gram46_run0 0 0 7 8 (127816315621542) false = box12898_14_gram46_left := by decide +kernel

private def box12898_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram46_run0 0 0 7 8 (127816315621542) true).map Grid.toRows)
private def box12898_14_gram46_right : Option (Grid 12) := box12898_14_gram46_rightRows.map Grid.ofRows
private theorem box12898_14_gram46_right_eq : splitChild? row12898Orientation.signs box12898_14_gram46_run0 0 0 7 8 (127816315621542) true = box12898_14_gram46_right := by decide +kernel

private def box12898_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram46_left.bind (run row12898Orientation.signs 32 0xb632b271726121307210321072b96197b9862176729597a46194a964b183b67374637263b16381637163706332606130213063b8609864976197b687b387749697867483603290313260))).map Grid.toRows)
private def box12898_14_gram47_run0 : Option (Grid 12) := box12898_14_gram47_run0Rows.map Grid.ofRows
private theorem box12898_14_gram47_run0_eq : (box12898_14_gram46_left.bind (run row12898Orientation.signs 32 0xb632b271726121307210321072b96197b9862176729597a46194a964b183b67374637263b16381637163706332606130213063b8609864976197b687b387749697867483603290313260)) = box12898_14_gram47_run0 := by decide +kernel

private def box12898_14_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram47_run0.bind (run row12898Orientation.signs 5 0xb632b271726121307210))).map Grid.toRows)
private def box12898_14_gram47_run32 : Option (Grid 12) := box12898_14_gram47_run32Rows.map Grid.ofRows
private theorem box12898_14_gram47_run32_eq : (box12898_14_gram47_run0.bind (run row12898Orientation.signs 5 0xb632b271726121307210)) = box12898_14_gram47_run32 := by decide +kernel

private theorem box12898_14_gram47_run : box12898_14_gram46_left.bind (run row12898Orientation.signs 37 0xb632b271726121307210321072b96197b9862176729597a46194a964b183b67374637263b16381637163706332606130213063b8609864976197b687b387749697867483603290313260) = box12898_14_gram47_run32 :=
  run_from_eq row12898Orientation.signs 32 5 0xb632b271726121307210321072b96197b9862176729597a46194a964b183b67374637263b16381637163706332606130213063b8609864976197b687b387749697867483603290313260 box12898_14_gram47_run0_eq (box12898_14_gram47_run32_eq)

def box12898_14_gram47 : Tree 12 := .close 37 0xb632b271726121307210321072b96197b9862176729597a46194a964b183b67374637263b16381637163706332606130213063b8609864976197b687b387749697867483603290313260
private theorem box12898_14_gram47_checked : box12898_14_gram47.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram46_left = true :=
  Tree.checkToFrom_close_eq box12898_14_gram47_run (by decide +kernel)

private def box12898_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram46_right.bind (run row12898Orientation.signs 32 0x907690b5976570b3b0737063b06270625062653260326031613053207210321075b953b972b965976197b9869376927621767295b67372637163706350626032603132606130213075b963b8609853b765976197b687b38797869076603290313260))).map Grid.toRows)
private def box12898_14_gram48_run0 : Option (Grid 12) := box12898_14_gram48_run0Rows.map Grid.ofRows
private theorem box12898_14_gram48_run0_eq : (box12898_14_gram46_right.bind (run row12898Orientation.signs 32 0x907690b5976570b3b0737063b06270625062653260326031613053207210321075b953b972b965976197b9869376927621767295b67372637163706350626032603132606130213075b963b8609853b765976197b687b38797869076603290313260)) = box12898_14_gram48_run0 := by decide +kernel

private def box12898_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram48_run0.bind (run row12898Orientation.signs 17 0x907690b5976570b3b0737063b06270625062653260326031613053207210321075b9))).map Grid.toRows)
private def box12898_14_gram48_run32 : Option (Grid 12) := box12898_14_gram48_run32Rows.map Grid.ofRows
private theorem box12898_14_gram48_run32_eq : (box12898_14_gram48_run0.bind (run row12898Orientation.signs 17 0x907690b5976570b3b0737063b06270625062653260326031613053207210321075b9)) = box12898_14_gram48_run32 := by decide +kernel

private theorem box12898_14_gram48_run : box12898_14_gram46_right.bind (run row12898Orientation.signs 49 0x907690b5976570b3b0737063b06270625062653260326031613053207210321075b953b972b965976197b9869376927621767295b67372637163706350626032603132606130213075b963b8609853b765976197b687b38797869076603290313260) = box12898_14_gram48_run32 :=
  run_from_eq row12898Orientation.signs 32 17 0x907690b5976570b3b0737063b06270625062653260326031613053207210321075b953b972b965976197b9869376927621767295b67372637163706350626032603132606130213075b963b8609853b765976197b687b38797869076603290313260 box12898_14_gram48_run0_eq (box12898_14_gram48_run32_eq)

def box12898_14_gram48 : Tree 12 := .close 49 0x907690b5976570b3b0737063b06270625062653260326031613053207210321075b953b972b965976197b9869376927621767295b67372637163706350626032603132606130213075b963b8609853b765976197b687b38797869076603290313260
private theorem box12898_14_gram48_checked : box12898_14_gram48.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram46_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram48_run (by decide +kernel)

def box12898_14_gram46 : Tree 12 := .split 31 0x60988496917690767063903164986197849691766194649884969176619464a3917264988496a376937664a375b972b963b861a7b68772a69786a376b673 7 8 (127816315621542) box12898_14_gram47 box12898_14_gram48
private theorem box12898_14_gram46_checked : box12898_14_gram46.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram45_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram46_run box12898_14_gram46_left_eq box12898_14_gram46_right_eq box12898_14_gram47_checked box12898_14_gram48_checked

private theorem box12898_14_gram49_run : box12898_14_gram45_right.bind (run row12898Orientation.signs 0 0x0) = box12898_14_gram45_right :=
  run_from_zero row12898Orientation.signs 0 box12898_14_gram45_right

private def box12898_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram45_right 0 0 7 8 (127816315621542) false).map Grid.toRows)
private def box12898_14_gram49_left : Option (Grid 12) := box12898_14_gram49_leftRows.map Grid.ofRows
private theorem box12898_14_gram49_left_eq : splitChild? row12898Orientation.signs box12898_14_gram45_right 0 0 7 8 (127816315621542) false = box12898_14_gram49_left := by decide +kernel

private def box12898_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram45_right 0 0 7 8 (127816315621542) true).map Grid.toRows)
private def box12898_14_gram49_right : Option (Grid 12) := box12898_14_gram49_rightRows.map Grid.ofRows
private theorem box12898_14_gram49_right_eq : splitChild? row12898Orientation.signs box12898_14_gram45_right 0 0 7 8 (127816315621542) true = box12898_14_gram49_right := by decide +kernel

private def box12898_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram49_left.bind (run row12898Orientation.signs 21 0x312021979276327672957263321075b92197b9869276726372b963b8b68797a6a976b673b38797869783))).map Grid.toRows)
private def box12898_14_gram50_run0 : Option (Grid 12) := box12898_14_gram50_run0Rows.map Grid.ofRows
private theorem box12898_14_gram50_run0_eq : (box12898_14_gram49_left.bind (run row12898Orientation.signs 21 0x312021979276327672957263321075b92197b9869276726372b963b8b68797a6a976b673b38797869783)) = box12898_14_gram50_run0 := by decide +kernel

private theorem box12898_14_gram50_run : box12898_14_gram49_left.bind (run row12898Orientation.signs 21 0x312021979276327672957263321075b92197b9869276726372b963b8b68797a6a976b673b38797869783) = box12898_14_gram50_run0 :=
  box12898_14_gram50_run0_eq

def box12898_14_gram50 : Tree 12 := .close 21 0x312021979276327672957263321075b92197b9869276726372b963b8b68797a6a976b673b38797869783
private theorem box12898_14_gram50_checked : box12898_14_gram50.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram49_left = true :=
  Tree.checkToFrom_close_eq box12898_14_gram50_run (by decide +kernel)

private def box12898_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram49_right.bind (run row12898Orientation.signs 15 0x72b9b29553b7b986726375b963b8b68797869783b67393b7b38763879786))).map Grid.toRows)
private def box12898_14_gram51_run0 : Option (Grid 12) := box12898_14_gram51_run0Rows.map Grid.ofRows
private theorem box12898_14_gram51_run0_eq : (box12898_14_gram49_right.bind (run row12898Orientation.signs 15 0x72b9b29553b7b986726375b963b8b68797869783b67393b7b38763879786)) = box12898_14_gram51_run0 := by decide +kernel

private theorem box12898_14_gram51_run : box12898_14_gram49_right.bind (run row12898Orientation.signs 15 0x72b9b29553b7b986726375b963b8b68797869783b67393b7b38763879786) = box12898_14_gram51_run0 :=
  box12898_14_gram51_run0_eq

private def box12898_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram51_run0 0 0 6 7 (45705024085315) false).map Grid.toRows)
private def box12898_14_gram51_left : Option (Grid 12) := box12898_14_gram51_leftRows.map Grid.ofRows
private theorem box12898_14_gram51_left_eq : splitChild? row12898Orientation.signs box12898_14_gram51_run0 0 0 6 7 (45705024085315) false = box12898_14_gram51_left := by decide +kernel

private def box12898_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram51_run0 0 0 6 7 (45705024085315) true).map Grid.toRows)
private def box12898_14_gram51_right : Option (Grid 12) := box12898_14_gram51_rightRows.map Grid.ofRows
private theorem box12898_14_gram51_right_eq : splitChild? row12898Orientation.signs box12898_14_gram51_run0 0 0 6 7 (45705024085315) true = box12898_14_gram51_right := by decide +kernel

private def box12898_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram51_left.bind (run row12898Orientation.signs 19 0xb263b2535362321053b9659721979276729572632130321075b963b893b72197b68797867263))).map Grid.toRows)
private def box12898_14_gram52_run0 : Option (Grid 12) := box12898_14_gram52_run0Rows.map Grid.ofRows
private theorem box12898_14_gram52_run0_eq : (box12898_14_gram51_left.bind (run row12898Orientation.signs 19 0xb263b2535362321053b9659721979276729572632130321075b963b893b72197b68797867263)) = box12898_14_gram52_run0 := by decide +kernel

private theorem box12898_14_gram52_run : box12898_14_gram51_left.bind (run row12898Orientation.signs 19 0xb263b2535362321053b9659721979276729572632130321075b963b893b72197b68797867263) = box12898_14_gram52_run0 :=
  box12898_14_gram52_run0_eq

def box12898_14_gram52 : Tree 12 := .close 19 0xb263b2535362321053b9659721979276729572632130321075b963b893b72197b68797867263
private theorem box12898_14_gram52_checked : box12898_14_gram52.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box12898_14_gram52_run (by decide +kernel)

private def box12898_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram51_right.bind (run row12898Orientation.signs 20 0xb263b2535362321053b965972197b98693769276729572632130321075b963b893b72197b6879786))).map Grid.toRows)
private def box12898_14_gram53_run0 : Option (Grid 12) := box12898_14_gram53_run0Rows.map Grid.ofRows
private theorem box12898_14_gram53_run0_eq : (box12898_14_gram51_right.bind (run row12898Orientation.signs 20 0xb263b2535362321053b965972197b98693769276729572632130321075b963b893b72197b6879786)) = box12898_14_gram53_run0 := by decide +kernel

private theorem box12898_14_gram53_run : box12898_14_gram51_right.bind (run row12898Orientation.signs 20 0xb263b2535362321053b965972197b98693769276729572632130321075b963b893b72197b6879786) = box12898_14_gram53_run0 :=
  box12898_14_gram53_run0_eq

def box12898_14_gram53 : Tree 12 := .close 20 0xb263b2535362321053b965972197b98693769276729572632130321075b963b893b72197b6879786
private theorem box12898_14_gram53_checked : box12898_14_gram53.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram53_run (by decide +kernel)

def box12898_14_gram51 : Tree 12 := .split 15 0x72b9b29553b7b986726375b963b8b68797869783b67393b7b38763879786 6 7 (45705024085315) box12898_14_gram52 box12898_14_gram53
private theorem box12898_14_gram51_checked : box12898_14_gram51.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram49_right = true :=
  Tree.checkToFrom_split_eq box12898_14_gram51_run box12898_14_gram51_left_eq box12898_14_gram51_right_eq box12898_14_gram52_checked box12898_14_gram53_checked

def box12898_14_gram49 : Tree 12 := .split 0 0x0 7 8 (127816315621542) box12898_14_gram50 box12898_14_gram51
private theorem box12898_14_gram49_checked : box12898_14_gram49.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram45_right = true :=
  Tree.checkToFrom_split_eq box12898_14_gram49_run box12898_14_gram49_left_eq box12898_14_gram49_right_eq box12898_14_gram50_checked box12898_14_gram51_checked

def box12898_14_gram45 : Tree 12 := .split 3 0x978393b8b387 6 7 (40062803476447) box12898_14_gram46 box12898_14_gram49
private theorem box12898_14_gram45_checked : box12898_14_gram45.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram44_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram45_run box12898_14_gram45_left_eq box12898_14_gram45_right_eq box12898_14_gram46_checked box12898_14_gram49_checked

private def box12898_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram44_right.bind (run row12898Orientation.signs 2 0x93b8b387))).map Grid.toRows)
private def box12898_14_gram54_run0 : Option (Grid 12) := box12898_14_gram54_run0Rows.map Grid.ofRows
private theorem box12898_14_gram54_run0_eq : (box12898_14_gram44_right.bind (run row12898Orientation.signs 2 0x93b8b387)) = box12898_14_gram54_run0 := by decide +kernel

private theorem box12898_14_gram54_run : box12898_14_gram44_right.bind (run row12898Orientation.signs 2 0x93b8b387) = box12898_14_gram54_run0 :=
  box12898_14_gram54_run0_eq

private def box12898_14_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram54_run0 0 0 6 7 (40062803476447) false).map Grid.toRows)
private def box12898_14_gram54_left : Option (Grid 12) := box12898_14_gram54_leftRows.map Grid.ofRows
private theorem box12898_14_gram54_left_eq : splitChild? row12898Orientation.signs box12898_14_gram54_run0 0 0 6 7 (40062803476447) false = box12898_14_gram54_left := by decide +kernel

private def box12898_14_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram54_run0 0 0 6 7 (40062803476447) true).map Grid.toRows)
private def box12898_14_gram54_right : Option (Grid 12) := box12898_14_gram54_rightRows.map Grid.ofRows
private theorem box12898_14_gram54_right_eq : splitChild? row12898Orientation.signs box12898_14_gram54_run0 0 0 6 7 (40062803476447) true = box12898_14_gram54_right := by decide +kernel

private def box12898_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram54_left.bind (run row12898Orientation.signs 5 0x849664a361a772a6a376))).map Grid.toRows)
private def box12898_14_gram55_run0 : Option (Grid 12) := box12898_14_gram55_run0Rows.map Grid.ofRows
private theorem box12898_14_gram55_run0_eq : (box12898_14_gram54_left.bind (run row12898Orientation.signs 5 0x849664a361a772a6a376)) = box12898_14_gram55_run0 := by decide +kernel

private theorem box12898_14_gram55_run : box12898_14_gram54_left.bind (run row12898Orientation.signs 5 0x849664a361a772a6a376) = box12898_14_gram55_run0 :=
  box12898_14_gram55_run0_eq

private def box12898_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram55_run0 0 0 7 8 (148949381575068) false).map Grid.toRows)
private def box12898_14_gram55_left : Option (Grid 12) := box12898_14_gram55_leftRows.map Grid.ofRows
private theorem box12898_14_gram55_left_eq : splitChild? row12898Orientation.signs box12898_14_gram55_run0 0 0 7 8 (148949381575068) false = box12898_14_gram55_left := by decide +kernel

private def box12898_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram55_run0 0 0 7 8 (148949381575068) true).map Grid.toRows)
private def box12898_14_gram55_right : Option (Grid 12) := box12898_14_gram55_rightRows.map Grid.ofRows
private theorem box12898_14_gram55_right_eq : splitChild? row12898Orientation.signs box12898_14_gram55_run0 0 0 7 8 (148949381575068) true = box12898_14_gram55_right := by decide +kernel

private def box12898_14_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram55_left.bind (run row12898Orientation.signs 28 0xb263b2535362321053b953b6217672632130321063b853b765a7659761972197b68791766194917275b972b9649893b7b697b38797869783))).map Grid.toRows)
private def box12898_14_gram56_run0 : Option (Grid 12) := box12898_14_gram56_run0Rows.map Grid.ofRows
private theorem box12898_14_gram56_run0_eq : (box12898_14_gram55_left.bind (run row12898Orientation.signs 28 0xb263b2535362321053b953b6217672632130321063b853b765a7659761972197b68791766194917275b972b9649893b7b697b38797869783)) = box12898_14_gram56_run0 := by decide +kernel

private theorem box12898_14_gram56_run : box12898_14_gram55_left.bind (run row12898Orientation.signs 28 0xb263b2535362321053b953b6217672632130321063b853b765a7659761972197b68791766194917275b972b9649893b7b697b38797869783) = box12898_14_gram56_run0 :=
  box12898_14_gram56_run0_eq

def box12898_14_gram56 : Tree 12 := .close 28 0xb263b2535362321053b953b6217672632130321063b853b765a7659761972197b68791766194917275b972b9649893b7b697b38797869783
private theorem box12898_14_gram56_checked : box12898_14_gram56.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram55_left = true :=
  Tree.checkToFrom_close_eq box12898_14_gram56_run (by decide +kernel)

private def box12898_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram55_right.bind (run row12898Orientation.signs 32 0x917297627162927172612130321072b99276217672632130321021a6a276213072b96197619497839376917661949783917272b9649893b764a7b387978697837483))).map Grid.toRows)
private def box12898_14_gram57_run0 : Option (Grid 12) := box12898_14_gram57_run0Rows.map Grid.ofRows
private theorem box12898_14_gram57_run0_eq : (box12898_14_gram55_right.bind (run row12898Orientation.signs 32 0x917297627162927172612130321072b99276217672632130321021a6a276213072b96197619497839376917661949783917272b9649893b764a7b387978697837483)) = box12898_14_gram57_run0 := by decide +kernel

private def box12898_14_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram57_run0.bind (run row12898Orientation.signs 1 0x9172))).map Grid.toRows)
private def box12898_14_gram57_run32 : Option (Grid 12) := box12898_14_gram57_run32Rows.map Grid.ofRows
private theorem box12898_14_gram57_run32_eq : (box12898_14_gram57_run0.bind (run row12898Orientation.signs 1 0x9172)) = box12898_14_gram57_run32 := by decide +kernel

private theorem box12898_14_gram57_run : box12898_14_gram55_right.bind (run row12898Orientation.signs 33 0x917297627162927172612130321072b99276217672632130321021a6a276213072b96197619497839376917661949783917272b9649893b764a7b387978697837483) = box12898_14_gram57_run32 :=
  run_from_eq row12898Orientation.signs 32 1 0x917297627162927172612130321072b99276217672632130321021a6a276213072b96197619497839376917661949783917272b9649893b764a7b387978697837483 box12898_14_gram57_run0_eq (box12898_14_gram57_run32_eq)

def box12898_14_gram57 : Tree 12 := .close 33 0x917297627162927172612130321072b99276217672632130321021a6a276213072b96197619497839376917661949783917272b9649893b764a7b387978697837483
private theorem box12898_14_gram57_checked : box12898_14_gram57.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram55_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram57_run (by decide +kernel)

def box12898_14_gram55 : Tree 12 := .split 5 0x849664a361a772a6a376 7 8 (148949381575068) box12898_14_gram56 box12898_14_gram57
private theorem box12898_14_gram55_checked : box12898_14_gram55.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram54_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram55_run box12898_14_gram55_left_eq box12898_14_gram55_right_eq box12898_14_gram56_checked box12898_14_gram57_checked

private def box12898_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram54_right.bind (run row12898Orientation.signs 1 0x9786))).map Grid.toRows)
private def box12898_14_gram58_run0 : Option (Grid 12) := box12898_14_gram58_run0Rows.map Grid.ofRows
private theorem box12898_14_gram58_run0_eq : (box12898_14_gram54_right.bind (run row12898Orientation.signs 1 0x9786)) = box12898_14_gram58_run0 := by decide +kernel

private theorem box12898_14_gram58_run : box12898_14_gram54_right.bind (run row12898Orientation.signs 1 0x9786) = box12898_14_gram58_run0 :=
  box12898_14_gram58_run0_eq

private def box12898_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram58_run0 0 0 7 8 (148949381575068) false).map Grid.toRows)
private def box12898_14_gram58_left : Option (Grid 12) := box12898_14_gram58_leftRows.map Grid.ofRows
private theorem box12898_14_gram58_left_eq : splitChild? row12898Orientation.signs box12898_14_gram58_run0 0 0 7 8 (148949381575068) false = box12898_14_gram58_left := by decide +kernel

private def box12898_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram58_run0 0 0 7 8 (148949381575068) true).map Grid.toRows)
private def box12898_14_gram58_right : Option (Grid 12) := box12898_14_gram58_rightRows.map Grid.ofRows
private theorem box12898_14_gram58_right_eq : splitChild? row12898Orientation.signs box12898_14_gram58_run0 0 0 7 8 (148949381575068) true = box12898_14_gram58_right := by decide +kernel

private def box12898_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram58_left.bind (run row12898Orientation.signs 15 0x213072b9978393769783937697839376326063b893b7b687b38797838173))).map Grid.toRows)
private def box12898_14_gram59_run0 : Option (Grid 12) := box12898_14_gram59_run0Rows.map Grid.ofRows
private theorem box12898_14_gram59_run0_eq : (box12898_14_gram58_left.bind (run row12898Orientation.signs 15 0x213072b9978393769783937697839376326063b893b7b687b38797838173)) = box12898_14_gram59_run0 := by decide +kernel

private theorem box12898_14_gram59_run : box12898_14_gram58_left.bind (run row12898Orientation.signs 15 0x213072b9978393769783937697839376326063b893b7b687b38797838173) = box12898_14_gram59_run0 :=
  box12898_14_gram59_run0_eq

private def box12898_14_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram59_run0 0 0 6 7 (45705024085315) false).map Grid.toRows)
private def box12898_14_gram59_left : Option (Grid 12) := box12898_14_gram59_leftRows.map Grid.ofRows
private theorem box12898_14_gram59_left_eq : splitChild? row12898Orientation.signs box12898_14_gram59_run0 0 0 6 7 (45705024085315) false = box12898_14_gram59_left := by decide +kernel

private def box12898_14_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram59_run0 0 0 6 7 (45705024085315) true).map Grid.toRows)
private def box12898_14_gram59_right : Option (Grid 12) := box12898_14_gram59_rightRows.map Grid.ofRows
private theorem box12898_14_gram59_right_eq : splitChild? row12898Orientation.signs box12898_14_gram59_run0 0 0 6 7 (45705024085315) true = box12898_14_gram59_right := by decide +kernel

private def box12898_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram59_left.bind (run row12898Orientation.signs 32 0x76212130321072b9b297619721979276b2957295619464a3726391722130321063982197a3769376927672632130321075b972b9639893b7219772a697869376))).map Grid.toRows)
private def box12898_14_gram60_run0 : Option (Grid 12) := box12898_14_gram60_run0Rows.map Grid.ofRows
private theorem box12898_14_gram60_run0_eq : (box12898_14_gram59_left.bind (run row12898Orientation.signs 32 0x76212130321072b9b297619721979276b2957295619464a3726391722130321063982197a3769376927672632130321075b972b9639893b7219772a697869376)) = box12898_14_gram60_run0 := by decide +kernel

private theorem box12898_14_gram60_run : box12898_14_gram59_left.bind (run row12898Orientation.signs 32 0x76212130321072b9b297619721979276b2957295619464a3726391722130321063982197a3769376927672632130321075b972b9639893b7219772a697869376) = box12898_14_gram60_run0 :=
  box12898_14_gram60_run0_eq

def box12898_14_gram60 : Tree 12 := .close 32 0x76212130321072b9b297619721979276b2957295619464a3726391722130321063982197a3769376927672632130321075b972b9639893b7219772a697869376
private theorem box12898_14_gram60_checked : box12898_14_gram60.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram59_left = true :=
  Tree.checkToFrom_close_eq box12898_14_gram60_run (by decide +kernel)

private def box12898_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram59_right.bind (run row12898Orientation.signs 29 0x619891766198917661989176619891766198917661989176619464a884969176619481a3918364a88496a3769376729563b864a8b6879786a876))).map Grid.toRows)
private def box12898_14_gram61_run0 : Option (Grid 12) := box12898_14_gram61_run0Rows.map Grid.ofRows
private theorem box12898_14_gram61_run0_eq : (box12898_14_gram59_right.bind (run row12898Orientation.signs 29 0x619891766198917661989176619891766198917661989176619464a884969176619481a3918364a88496a3769376729563b864a8b6879786a876)) = box12898_14_gram61_run0 := by decide +kernel

private theorem box12898_14_gram61_run : box12898_14_gram59_right.bind (run row12898Orientation.signs 29 0x619891766198917661989176619891766198917661989176619464a884969176619481a3918364a88496a3769376729563b864a8b6879786a876) = box12898_14_gram61_run0 :=
  box12898_14_gram61_run0_eq

private def box12898_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram61_run0 0 0 7 8 (143666115086686) false).map Grid.toRows)
private def box12898_14_gram61_left : Option (Grid 12) := box12898_14_gram61_leftRows.map Grid.ofRows
private theorem box12898_14_gram61_left_eq : splitChild? row12898Orientation.signs box12898_14_gram61_run0 0 0 7 8 (143666115086686) false = box12898_14_gram61_left := by decide +kernel

private def box12898_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12898Orientation.signs box12898_14_gram61_run0 0 0 7 8 (143666115086686) true).map Grid.toRows)
private def box12898_14_gram61_right : Option (Grid 12) := box12898_14_gram61_rightRows.map Grid.ofRows
private theorem box12898_14_gram61_right_eq : splitChild? row12898Orientation.signs box12898_14_gram61_run0 0 0 7 8 (143666115086686) true = box12898_14_gram61_right := by decide +kernel

private def box12898_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram61_left.bind (run row12898Orientation.signs 22 0x6321213061203210217672957263603260312130321075b963b8639893b761972197b987b687978691769783))).map Grid.toRows)
private def box12898_14_gram62_run0 : Option (Grid 12) := box12898_14_gram62_run0Rows.map Grid.ofRows
private theorem box12898_14_gram62_run0_eq : (box12898_14_gram61_left.bind (run row12898Orientation.signs 22 0x6321213061203210217672957263603260312130321075b963b8639893b761972197b987b687978691769783)) = box12898_14_gram62_run0 := by decide +kernel

private theorem box12898_14_gram62_run : box12898_14_gram61_left.bind (run row12898Orientation.signs 22 0x6321213061203210217672957263603260312130321075b963b8639893b761972197b987b687978691769783) = box12898_14_gram62_run0 :=
  box12898_14_gram62_run0_eq

def box12898_14_gram62 : Tree 12 := .close 22 0x6321213061203210217672957263603260312130321075b963b8639893b761972197b987b687978691769783
private theorem box12898_14_gram62_checked : box12898_14_gram62.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram61_left = true :=
  Tree.checkToFrom_close_eq box12898_14_gram62_run (by decide +kernel)

private def box12898_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram61_right.bind (run row12898Orientation.signs 26 0x32616321213061203210217672636032213032102176603121303210619721979187729581a372b963b8b687b3879786a8769783))).map Grid.toRows)
private def box12898_14_gram63_run0 : Option (Grid 12) := box12898_14_gram63_run0Rows.map Grid.ofRows
private theorem box12898_14_gram63_run0_eq : (box12898_14_gram61_right.bind (run row12898Orientation.signs 26 0x32616321213061203210217672636032213032102176603121303210619721979187729581a372b963b8b687b3879786a8769783)) = box12898_14_gram63_run0 := by decide +kernel

private theorem box12898_14_gram63_run : box12898_14_gram61_right.bind (run row12898Orientation.signs 26 0x32616321213061203210217672636032213032102176603121303210619721979187729581a372b963b8b687b3879786a8769783) = box12898_14_gram63_run0 :=
  box12898_14_gram63_run0_eq

def box12898_14_gram63 : Tree 12 := .close 26 0x32616321213061203210217672636032213032102176603121303210619721979187729581a372b963b8b687b3879786a8769783
private theorem box12898_14_gram63_checked : box12898_14_gram63.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram61_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram63_run (by decide +kernel)

def box12898_14_gram61 : Tree 12 := .split 29 0x619891766198917661989176619891766198917661989176619464a884969176619481a3918364a88496a3769376729563b864a8b6879786a876 7 8 (143666115086686) box12898_14_gram62 box12898_14_gram63
private theorem box12898_14_gram61_checked : box12898_14_gram61.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram59_right = true :=
  Tree.checkToFrom_split_eq box12898_14_gram61_run box12898_14_gram61_left_eq box12898_14_gram61_right_eq box12898_14_gram62_checked box12898_14_gram63_checked

def box12898_14_gram59 : Tree 12 := .split 15 0x213072b9978393769783937697839376326063b893b7b687b38797838173 6 7 (45705024085315) box12898_14_gram60 box12898_14_gram61
private theorem box12898_14_gram59_checked : box12898_14_gram59.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram58_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram59_run box12898_14_gram59_left_eq box12898_14_gram59_right_eq box12898_14_gram60_checked box12898_14_gram61_checked

private def box12898_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12898_14_gram58_right.bind (run row12898Orientation.signs 31 0x3120219792868273726332102176726321303210217661979176619464988496917661949783917272b964a86498849693767295978364a893b79786a876))).map Grid.toRows)
private def box12898_14_gram64_run0 : Option (Grid 12) := box12898_14_gram64_run0Rows.map Grid.ofRows
private theorem box12898_14_gram64_run0_eq : (box12898_14_gram58_right.bind (run row12898Orientation.signs 31 0x3120219792868273726332102176726321303210217661979176619464988496917661949783917272b964a86498849693767295978364a893b79786a876)) = box12898_14_gram64_run0 := by decide +kernel

private theorem box12898_14_gram64_run : box12898_14_gram58_right.bind (run row12898Orientation.signs 31 0x3120219792868273726332102176726321303210217661979176619464988496917661949783917272b964a86498849693767295978364a893b79786a876) = box12898_14_gram64_run0 :=
  box12898_14_gram64_run0_eq

def box12898_14_gram64 : Tree 12 := .close 31 0x3120219792868273726332102176726321303210217661979176619464988496917661949783917272b964a86498849693767295978364a893b79786a876
private theorem box12898_14_gram64_checked : box12898_14_gram64.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box12898_14_gram64_run (by decide +kernel)

def box12898_14_gram58 : Tree 12 := .split 1 0x9786 7 8 (148949381575068) box12898_14_gram59 box12898_14_gram64
private theorem box12898_14_gram58_checked : box12898_14_gram58.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram54_right = true :=
  Tree.checkToFrom_split_eq box12898_14_gram58_run box12898_14_gram58_left_eq box12898_14_gram58_right_eq box12898_14_gram59_checked box12898_14_gram64_checked

def box12898_14_gram54 : Tree 12 := .split 2 0x93b8b387 6 7 (40062803476447) box12898_14_gram55 box12898_14_gram58
private theorem box12898_14_gram54_checked : box12898_14_gram54.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram44_right = true :=
  Tree.checkToFrom_split_eq box12898_14_gram54_run box12898_14_gram54_left_eq box12898_14_gram54_right_eq box12898_14_gram55_checked box12898_14_gram58_checked

def box12898_14_gram44 : Tree 12 := .split 2 0x61a77263 7 8 (138382848598305) box12898_14_gram45 box12898_14_gram54
theorem box12898_14_gram44_checked : box12898_14_gram44.checkToFrom row12898Orientation.signs (fun _ => false) box12898_14_gram43_left = true :=
  Tree.checkToFrom_split_eq box12898_14_gram44_run box12898_14_gram44_left_eq box12898_14_gram44_right_eq box12898_14_gram45_checked box12898_14_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
