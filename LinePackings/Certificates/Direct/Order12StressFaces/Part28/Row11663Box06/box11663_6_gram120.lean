module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box06.Bounds

/-! # Gram checks for row 11663 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11663_6_gram120_run : box11663_6_gram114_right.bind (run row11663Orientation.signs 0 0x0) = box11663_6_gram114_right :=
  run_from_zero row11663Orientation.signs 0 box11663_6_gram114_right

private def box11663_6_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram114_right 0 0 8 11 (-70590650531283) false).map Grid.toRows)
private def box11663_6_gram120_left : Option (Grid 12) := box11663_6_gram120_leftRows.map Grid.ofRows
private theorem box11663_6_gram120_left_eq : splitChild? row11663Orientation.signs box11663_6_gram114_right 0 0 8 11 (-70590650531283) false = box11663_6_gram120_left := by decide +kernel

private def box11663_6_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram114_right 0 0 8 11 (-70590650531283) true).map Grid.toRows)
private def box11663_6_gram120_right : Option (Grid 12) := box11663_6_gram120_rightRows.map Grid.ofRows
private theorem box11663_6_gram120_right_eq : splitChild? row11663Orientation.signs box11663_6_gram114_right 0 0 8 11 (-70590650531283) true = box11663_6_gram120_right := by decide +kernel

private def box11663_6_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram120_left.bind (run row11663Orientation.signs 1 0x82b6))).map Grid.toRows)
private def box11663_6_gram121_run0 : Option (Grid 12) := box11663_6_gram121_run0Rows.map Grid.ofRows
private theorem box11663_6_gram121_run0_eq : (box11663_6_gram120_left.bind (run row11663Orientation.signs 1 0x82b6)) = box11663_6_gram121_run0 := by decide +kernel

private theorem box11663_6_gram121_run : box11663_6_gram120_left.bind (run row11663Orientation.signs 1 0x82b6) = box11663_6_gram121_run0 :=
  box11663_6_gram121_run0_eq

private def box11663_6_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram121_run0 0 0 0 11 (169125404029472) false).map Grid.toRows)
private def box11663_6_gram121_left : Option (Grid 12) := box11663_6_gram121_leftRows.map Grid.ofRows
private theorem box11663_6_gram121_left_eq : splitChild? row11663Orientation.signs box11663_6_gram121_run0 0 0 0 11 (169125404029472) false = box11663_6_gram121_left := by decide +kernel

private def box11663_6_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram121_run0 0 0 0 11 (169125404029472) true).map Grid.toRows)
private def box11663_6_gram121_right : Option (Grid 12) := box11663_6_gram121_rightRows.map Grid.ofRows
private theorem box11663_6_gram121_right_eq : splitChild? row11663Orientation.signs box11663_6_gram121_run0 0 0 0 11 (169125404029472) true = box11663_6_gram121_right := by decide +kernel

private theorem box11663_6_gram122_run : box11663_6_gram121_left.bind (run row11663Orientation.signs 0 0x0) = box11663_6_gram121_left :=
  run_from_zero row11663Orientation.signs 0 box11663_6_gram121_left

private def box11663_6_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram121_left 0 0 3 11 (138587578113040) false).map Grid.toRows)
private def box11663_6_gram122_left : Option (Grid 12) := box11663_6_gram122_leftRows.map Grid.ofRows
private theorem box11663_6_gram122_left_eq : splitChild? row11663Orientation.signs box11663_6_gram121_left 0 0 3 11 (138587578113040) false = box11663_6_gram122_left := by decide +kernel

private def box11663_6_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram121_left 0 0 3 11 (138587578113040) true).map Grid.toRows)
private def box11663_6_gram122_right : Option (Grid 12) := box11663_6_gram122_rightRows.map Grid.ofRows
private theorem box11663_6_gram122_right_eq : splitChild? row11663Orientation.signs box11663_6_gram121_left 0 0 3 11 (138587578113040) true = box11663_6_gram122_right := by decide +kernel

private def box11663_6_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram122_left.bind (run row11663Orientation.signs 2 0x76b360b3))).map Grid.toRows)
private def box11663_6_gram123_run0 : Option (Grid 12) := box11663_6_gram123_run0Rows.map Grid.ofRows
private theorem box11663_6_gram123_run0_eq : (box11663_6_gram122_left.bind (run row11663Orientation.signs 2 0x76b360b3)) = box11663_6_gram123_run0 := by decide +kernel

private theorem box11663_6_gram123_run : box11663_6_gram122_left.bind (run row11663Orientation.signs 2 0x76b360b3) = box11663_6_gram123_run0 :=
  box11663_6_gram123_run0_eq

private def box11663_6_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram123_run0 0 0 8 11 (-92382837492658) false).map Grid.toRows)
private def box11663_6_gram123_left : Option (Grid 12) := box11663_6_gram123_leftRows.map Grid.ofRows
private theorem box11663_6_gram123_left_eq : splitChild? row11663Orientation.signs box11663_6_gram123_run0 0 0 8 11 (-92382837492658) false = box11663_6_gram123_left := by decide +kernel

private def box11663_6_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram123_run0 0 0 8 11 (-92382837492658) true).map Grid.toRows)
private def box11663_6_gram123_right : Option (Grid 12) := box11663_6_gram123_rightRows.map Grid.ofRows
private theorem box11663_6_gram123_right_eq : splitChild? row11663Orientation.signs box11663_6_gram123_run0 0 0 8 11 (-92382837492658) true = box11663_6_gram123_right := by decide +kernel

private def box11663_6_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram123_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_6_gram124_run0 : Option (Grid 12) := box11663_6_gram124_run0Rows.map Grid.ofRows
private theorem box11663_6_gram124_run0_eq : (box11663_6_gram123_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_6_gram124_run0 := by decide +kernel

private theorem box11663_6_gram124_run : box11663_6_gram123_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_6_gram124_run0 :=
  box11663_6_gram124_run0_eq

def box11663_6_gram124 : Tree 12 := .close 1 0xb083
private theorem box11663_6_gram124_checked : box11663_6_gram124.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram123_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram124_run (by decide +kernel)

private def box11663_6_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram123_right.bind (run row11663Orientation.signs 32 0x649343919132603232b02130b26382b032b0b263926332b0b26332b060b880b6b26332b060b8b26332b0b26332b092b6b26332b064b996b8a3b893b8b263603232b0))).map Grid.toRows)
private def box11663_6_gram125_run0 : Option (Grid 12) := box11663_6_gram125_run0Rows.map Grid.ofRows
private theorem box11663_6_gram125_run0_eq : (box11663_6_gram123_right.bind (run row11663Orientation.signs 32 0x649343919132603232b02130b26382b032b0b263926332b0b26332b060b880b6b26332b060b8b26332b0b26332b092b6b26332b064b996b8a3b893b8b263603232b0)) = box11663_6_gram125_run0 := by decide +kernel

private def box11663_6_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram125_run0.bind (run row11663Orientation.signs 1 0x6493))).map Grid.toRows)
private def box11663_6_gram125_run32 : Option (Grid 12) := box11663_6_gram125_run32Rows.map Grid.ofRows
private theorem box11663_6_gram125_run32_eq : (box11663_6_gram125_run0.bind (run row11663Orientation.signs 1 0x6493)) = box11663_6_gram125_run32 := by decide +kernel

private theorem box11663_6_gram125_run : box11663_6_gram123_right.bind (run row11663Orientation.signs 33 0x649343919132603232b02130b26382b032b0b263926332b0b26332b060b880b6b26332b060b8b26332b0b26332b092b6b26332b064b996b8a3b893b8b263603232b0) = box11663_6_gram125_run32 :=
  run_from_eq row11663Orientation.signs 32 1 0x649343919132603232b02130b26382b032b0b263926332b0b26332b060b880b6b26332b060b8b26332b0b26332b092b6b26332b064b996b8a3b893b8b263603232b0 box11663_6_gram125_run0_eq (box11663_6_gram125_run32_eq)

private def box11663_6_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram125_run32 0 0 0 11 (150501138800687) false).map Grid.toRows)
private def box11663_6_gram125_left : Option (Grid 12) := box11663_6_gram125_leftRows.map Grid.ofRows
private theorem box11663_6_gram125_left_eq : splitChild? row11663Orientation.signs box11663_6_gram125_run32 0 0 0 11 (150501138800687) false = box11663_6_gram125_left := by decide +kernel

private def box11663_6_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram125_run32 0 0 0 11 (150501138800687) true).map Grid.toRows)
private def box11663_6_gram125_right : Option (Grid 12) := box11663_6_gram125_rightRows.map Grid.ofRows
private theorem box11663_6_gram125_right_eq : splitChild? row11663Orientation.signs box11663_6_gram125_run32 0 0 0 11 (150501138800687) true = box11663_6_gram125_right := by decide +kernel

private def box11663_6_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram125_left.bind (run row11663Orientation.signs 32 0x916491546154649395635163645365435342653243619321532132b0643021304320421091b860b8619853a751a7b28692866493429353418231403175214321402132b08130213080b6b28642a5519472b3a2934293a18392637163216361326032439182b032b09380213091b861b890b8619890b680b6b28681b37263603282b032b0b280b260b130))).map Grid.toRows)
private def box11663_6_gram126_run0 : Option (Grid 12) := box11663_6_gram126_run0Rows.map Grid.ofRows
private theorem box11663_6_gram126_run0_eq : (box11663_6_gram125_left.bind (run row11663Orientation.signs 32 0x916491546154649395635163645365435342653243619321532132b0643021304320421091b860b8619853a751a7b28692866493429353418231403175214321402132b08130213080b6b28642a5519472b3a2934293a18392637163216361326032439182b032b09380213091b861b890b8619890b680b6b28681b37263603282b032b0b280b260b130)) = box11663_6_gram126_run0 := by decide +kernel

private def box11663_6_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram126_run0.bind (run row11663Orientation.signs 32 0x916491546154649395635163645365435342653243619321532132b0643021304320421091b860b8619853a751a7b28692866493429353418231403175214321402132b08130213080b6))).map Grid.toRows)
private def box11663_6_gram126_run32 : Option (Grid 12) := box11663_6_gram126_run32Rows.map Grid.ofRows
private theorem box11663_6_gram126_run32_eq : (box11663_6_gram126_run0.bind (run row11663Orientation.signs 32 0x916491546154649395635163645365435342653243619321532132b0643021304320421091b860b8619853a751a7b28692866493429353418231403175214321402132b08130213080b6)) = box11663_6_gram126_run32 := by decide +kernel

private def box11663_6_gram126_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram126_run32.bind (run row11663Orientation.signs 5 0x91649154615464939563))).map Grid.toRows)
private def box11663_6_gram126_run64 : Option (Grid 12) := box11663_6_gram126_run64Rows.map Grid.ofRows
private theorem box11663_6_gram126_run64_eq : (box11663_6_gram126_run32.bind (run row11663Orientation.signs 5 0x91649154615464939563)) = box11663_6_gram126_run64 := by decide +kernel

private theorem box11663_6_gram126_run : box11663_6_gram125_left.bind (run row11663Orientation.signs 69 0x916491546154649395635163645365435342653243619321532132b0643021304320421091b860b8619853a751a7b28692866493429353418231403175214321402132b08130213080b6b28642a5519472b3a2934293a18392637163216361326032439182b032b09380213091b861b890b8619890b680b6b28681b37263603282b032b0b280b260b130) = box11663_6_gram126_run64 :=
  run_from_eq row11663Orientation.signs 32 37 0x916491546154649395635163645365435342653243619321532132b0643021304320421091b860b8619853a751a7b28692866493429353418231403175214321402132b08130213080b6b28642a5519472b3a2934293a18392637163216361326032439182b032b09380213091b861b890b8619890b680b6b28681b37263603282b032b0b280b260b130 box11663_6_gram126_run0_eq (run_from_eq row11663Orientation.signs 32 5 0x916491546154649395635163645365435342653243619321532132b0643021304320421091b860b8619853a751a7b28692866493429353418231403175214321402132b08130213080b6 box11663_6_gram126_run32_eq (box11663_6_gram126_run64_eq))

def box11663_6_gram126 : Tree 12 := .close 69 0x916491546154649395635163645365435342653243619321532132b0643021304320421091b860b8619853a751a7b28692866493429353418231403175214321402132b08130213080b6b28642a5519472b3a2934293a18392637163216361326032439182b032b09380213091b861b890b8619890b680b6b28681b37263603282b032b0b280b260b130
private theorem box11663_6_gram126_checked : box11663_6_gram126.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram125_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram126_run (by decide +kernel)

private def box11663_6_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram125_right.bind (run row11663Orientation.signs 32 0x439243529241932153a792b6b28642a5a495a49342939382a2b1ba71823175219321432132b02130321092b6b28642a551944293a283a18321837263716391328132613276b14361823132b0b28081306130213061b821b860b8619892b682b680b681b3b263603232b0b280b230b130))).map Grid.toRows)
private def box11663_6_gram127_run0 : Option (Grid 12) := box11663_6_gram127_run0Rows.map Grid.ofRows
private theorem box11663_6_gram127_run0_eq : (box11663_6_gram125_right.bind (run row11663Orientation.signs 32 0x439243529241932153a792b6b28642a5a495a49342939382a2b1ba71823175219321432132b02130321092b6b28642a551944293a283a18321837263716391328132613276b14361823132b0b28081306130213061b821b860b8619892b682b680b681b3b263603232b0b280b230b130)) = box11663_6_gram127_run0 := by decide +kernel

private def box11663_6_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram127_run0.bind (run row11663Orientation.signs 24 0x439243529241932153a792b6b28642a5a495a49342939382a2b1ba71823175219321432132b02130321092b6b28642a5))).map Grid.toRows)
private def box11663_6_gram127_run32 : Option (Grid 12) := box11663_6_gram127_run32Rows.map Grid.ofRows
private theorem box11663_6_gram127_run32_eq : (box11663_6_gram127_run0.bind (run row11663Orientation.signs 24 0x439243529241932153a792b6b28642a5a495a49342939382a2b1ba71823175219321432132b02130321092b6b28642a5)) = box11663_6_gram127_run32 := by decide +kernel

private theorem box11663_6_gram127_run : box11663_6_gram125_right.bind (run row11663Orientation.signs 56 0x439243529241932153a792b6b28642a5a495a49342939382a2b1ba71823175219321432132b02130321092b6b28642a551944293a283a18321837263716391328132613276b14361823132b0b28081306130213061b821b860b8619892b682b680b681b3b263603232b0b280b230b130) = box11663_6_gram127_run32 :=
  run_from_eq row11663Orientation.signs 32 24 0x439243529241932153a792b6b28642a5a495a49342939382a2b1ba71823175219321432132b02130321092b6b28642a551944293a283a18321837263716391328132613276b14361823132b0b28081306130213061b821b860b8619892b682b680b681b3b263603232b0b280b230b130 box11663_6_gram127_run0_eq (box11663_6_gram127_run32_eq)

def box11663_6_gram127 : Tree 12 := .close 56 0x439243529241932153a792b6b28642a5a495a49342939382a2b1ba71823175219321432132b02130321092b6b28642a551944293a283a18321837263716391328132613276b14361823132b0b28081306130213061b821b860b8619892b682b680b681b3b263603232b0b280b230b130
private theorem box11663_6_gram127_checked : box11663_6_gram127.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram125_right = true :=
  Tree.checkToFrom_close_eq box11663_6_gram127_run (by decide +kernel)

def box11663_6_gram125 : Tree 12 := .split 33 0x649343919132603232b02130b26382b032b0b263926332b0b26332b060b880b6b26332b060b8b26332b0b26332b092b6b26332b064b996b8a3b893b8b263603232b0 0 11 (150501138800687) box11663_6_gram126 box11663_6_gram127
private theorem box11663_6_gram125_checked : box11663_6_gram125.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram123_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram125_run box11663_6_gram125_left_eq box11663_6_gram125_right_eq box11663_6_gram126_checked box11663_6_gram127_checked

def box11663_6_gram123 : Tree 12 := .split 2 0x76b360b3 8 11 (-92382837492658) box11663_6_gram124 box11663_6_gram125
private theorem box11663_6_gram123_checked : box11663_6_gram123.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram122_left = true :=
  Tree.checkToFrom_split_eq box11663_6_gram123_run box11663_6_gram123_left_eq box11663_6_gram123_right_eq box11663_6_gram124_checked box11663_6_gram125_checked

private def box11663_6_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram122_right.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_6_gram128_run0 : Option (Grid 12) := box11663_6_gram128_run0Rows.map Grid.ofRows
private theorem box11663_6_gram128_run0_eq : (box11663_6_gram122_right.bind (run row11663Orientation.signs 1 0xb083)) = box11663_6_gram128_run0 := by decide +kernel

private theorem box11663_6_gram128_run : box11663_6_gram122_right.bind (run row11663Orientation.signs 1 0xb083) = box11663_6_gram128_run0 :=
  box11663_6_gram128_run0_eq

def box11663_6_gram128 : Tree 12 := .close 1 0xb083
private theorem box11663_6_gram128_checked : box11663_6_gram128.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram122_right = true :=
  Tree.checkToFrom_close_eq box11663_6_gram128_run (by decide +kernel)

def box11663_6_gram122 : Tree 12 := .split 0 0x0 3 11 (138587578113040) box11663_6_gram123 box11663_6_gram128
private theorem box11663_6_gram122_checked : box11663_6_gram122.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram121_left = true :=
  Tree.checkToFrom_split_eq box11663_6_gram122_run box11663_6_gram122_left_eq box11663_6_gram122_right_eq box11663_6_gram123_checked box11663_6_gram128_checked

private theorem box11663_6_gram129_run : box11663_6_gram121_right.bind (run row11663Orientation.signs 0 0x0) = box11663_6_gram121_right :=
  run_from_zero row11663Orientation.signs 0 box11663_6_gram121_right

private def box11663_6_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram121_right 0 0 3 11 (138587578113040) false).map Grid.toRows)
private def box11663_6_gram129_left : Option (Grid 12) := box11663_6_gram129_leftRows.map Grid.ofRows
private theorem box11663_6_gram129_left_eq : splitChild? row11663Orientation.signs box11663_6_gram121_right 0 0 3 11 (138587578113040) false = box11663_6_gram129_left := by decide +kernel

private def box11663_6_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram121_right 0 0 3 11 (138587578113040) true).map Grid.toRows)
private def box11663_6_gram129_right : Option (Grid 12) := box11663_6_gram129_rightRows.map Grid.ofRows
private theorem box11663_6_gram129_right_eq : splitChild? row11663Orientation.signs box11663_6_gram121_right 0 0 3 11 (138587578113040) true = box11663_6_gram129_right := by decide +kernel

private def box11663_6_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram129_left.bind (run row11663Orientation.signs 16 0x8321213032102183813221303210218332b0213082b681b3b26332b0b230b130))).map Grid.toRows)
private def box11663_6_gram130_run0 : Option (Grid 12) := box11663_6_gram130_run0Rows.map Grid.ofRows
private theorem box11663_6_gram130_run0_eq : (box11663_6_gram129_left.bind (run row11663Orientation.signs 16 0x8321213032102183813221303210218332b0213082b681b3b26332b0b230b130)) = box11663_6_gram130_run0 := by decide +kernel

private theorem box11663_6_gram130_run : box11663_6_gram129_left.bind (run row11663Orientation.signs 16 0x8321213032102183813221303210218332b0213082b681b3b26332b0b230b130) = box11663_6_gram130_run0 :=
  box11663_6_gram130_run0_eq

def box11663_6_gram130 : Tree 12 := .close 16 0x8321213032102183813221303210218332b0213082b681b3b26332b0b230b130
private theorem box11663_6_gram130_checked : box11663_6_gram130.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram129_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram130_run (by decide +kernel)

private def box11663_6_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram129_right.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_6_gram131_run0 : Option (Grid 12) := box11663_6_gram131_run0Rows.map Grid.ofRows
private theorem box11663_6_gram131_run0_eq : (box11663_6_gram129_right.bind (run row11663Orientation.signs 1 0xb083)) = box11663_6_gram131_run0 := by decide +kernel

private theorem box11663_6_gram131_run : box11663_6_gram129_right.bind (run row11663Orientation.signs 1 0xb083) = box11663_6_gram131_run0 :=
  box11663_6_gram131_run0_eq

def box11663_6_gram131 : Tree 12 := .close 1 0xb083
private theorem box11663_6_gram131_checked : box11663_6_gram131.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram129_right = true :=
  Tree.checkToFrom_close_eq box11663_6_gram131_run (by decide +kernel)

def box11663_6_gram129 : Tree 12 := .split 0 0x0 3 11 (138587578113040) box11663_6_gram130 box11663_6_gram131
private theorem box11663_6_gram129_checked : box11663_6_gram129.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram121_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram129_run box11663_6_gram129_left_eq box11663_6_gram129_right_eq box11663_6_gram130_checked box11663_6_gram131_checked

def box11663_6_gram121 : Tree 12 := .split 1 0x82b6 0 11 (169125404029472) box11663_6_gram122 box11663_6_gram129
private theorem box11663_6_gram121_checked : box11663_6_gram121.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram120_left = true :=
  Tree.checkToFrom_split_eq box11663_6_gram121_run box11663_6_gram121_left_eq box11663_6_gram121_right_eq box11663_6_gram122_checked box11663_6_gram129_checked

private def box11663_6_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram120_right.bind (run row11663Orientation.signs 11 0x96b8b89696b8b89696b8b89696b8b89696b8b89696b8))).map Grid.toRows)
private def box11663_6_gram132_run0 : Option (Grid 12) := box11663_6_gram132_run0Rows.map Grid.ofRows
private theorem box11663_6_gram132_run0_eq : (box11663_6_gram120_right.bind (run row11663Orientation.signs 11 0x96b8b89696b8b89696b8b89696b8b89696b8b89696b8)) = box11663_6_gram132_run0 := by decide +kernel

private theorem box11663_6_gram132_run : box11663_6_gram120_right.bind (run row11663Orientation.signs 11 0x96b8b89696b8b89696b8b89696b8b89696b8b89696b8) = box11663_6_gram132_run0 :=
  box11663_6_gram132_run0_eq

private def box11663_6_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram132_run0 0 0 0 11 (169125404029472) false).map Grid.toRows)
private def box11663_6_gram132_left : Option (Grid 12) := box11663_6_gram132_leftRows.map Grid.ofRows
private theorem box11663_6_gram132_left_eq : splitChild? row11663Orientation.signs box11663_6_gram132_run0 0 0 0 11 (169125404029472) false = box11663_6_gram132_left := by decide +kernel

private def box11663_6_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram132_run0 0 0 0 11 (169125404029472) true).map Grid.toRows)
private def box11663_6_gram132_right : Option (Grid 12) := box11663_6_gram132_rightRows.map Grid.ofRows
private theorem box11663_6_gram132_right_eq : splitChild? row11663Orientation.signs box11663_6_gram132_run0 0 0 0 11 (169125404029472) true = box11663_6_gram132_right := by decide +kernel

private def box11663_6_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram132_left.bind (run row11663Orientation.signs 17 0x609890b660323260609890b6a3b8609893b692b682b6b896603296b890b890b6b896))).map Grid.toRows)
private def box11663_6_gram133_run0 : Option (Grid 12) := box11663_6_gram133_run0Rows.map Grid.ofRows
private theorem box11663_6_gram133_run0_eq : (box11663_6_gram132_left.bind (run row11663Orientation.signs 17 0x609890b660323260609890b6a3b8609893b692b682b6b896603296b890b890b6b896)) = box11663_6_gram133_run0 := by decide +kernel

private theorem box11663_6_gram133_run : box11663_6_gram132_left.bind (run row11663Orientation.signs 17 0x609890b660323260609890b6a3b8609893b692b682b6b896603296b890b890b6b896) = box11663_6_gram133_run0 :=
  box11663_6_gram133_run0_eq

private def box11663_6_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram133_run0 0 0 3 11 (150030180126251) false).map Grid.toRows)
private def box11663_6_gram133_left : Option (Grid 12) := box11663_6_gram133_leftRows.map Grid.ofRows
private theorem box11663_6_gram133_left_eq : splitChild? row11663Orientation.signs box11663_6_gram133_run0 0 0 3 11 (150030180126251) false = box11663_6_gram133_left := by decide +kernel

private def box11663_6_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram133_run0 0 0 3 11 (150030180126251) true).map Grid.toRows)
private def box11663_6_gram133_right : Option (Grid 12) := box11663_6_gram133_rightRows.map Grid.ofRows
private theorem box11663_6_gram133_right_eq : splitChild? row11663Orientation.signs box11663_6_gram133_run0 0 0 3 11 (150030180126251) true = box11663_6_gram133_right := by decide +kernel

private def box11663_6_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram133_left.bind (run row11663Orientation.signs 1 0x7263))).map Grid.toRows)
private def box11663_6_gram134_run0 : Option (Grid 12) := box11663_6_gram134_run0Rows.map Grid.ofRows
private theorem box11663_6_gram134_run0_eq : (box11663_6_gram133_left.bind (run row11663Orientation.signs 1 0x7263)) = box11663_6_gram134_run0 := by decide +kernel

private theorem box11663_6_gram134_run : box11663_6_gram133_left.bind (run row11663Orientation.signs 1 0x7263) = box11663_6_gram134_run0 :=
  box11663_6_gram134_run0_eq

private def box11663_6_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram134_run0 0 0 0 11 (150501138800687) false).map Grid.toRows)
private def box11663_6_gram134_left : Option (Grid 12) := box11663_6_gram134_leftRows.map Grid.ofRows
private theorem box11663_6_gram134_left_eq : splitChild? row11663Orientation.signs box11663_6_gram134_run0 0 0 0 11 (150501138800687) false = box11663_6_gram134_left := by decide +kernel

private def box11663_6_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram134_run0 0 0 0 11 (150501138800687) true).map Grid.toRows)
private def box11663_6_gram134_right : Option (Grid 12) := box11663_6_gram134_rightRows.map Grid.ofRows
private theorem box11663_6_gram134_right_eq : splitChild? row11663Orientation.signs box11663_6_gram134_run0 0 0 0 11 (150501138800687) true = box11663_6_gram134_right := by decide +kernel

private def box11663_6_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram134_left.bind (run row11663Orientation.signs 32 0x90b8609890b680b6b28692866032439182b032b09380913090b8609890b680b6b286b376603276b082b032b0938090b8609890b680b6b286b37670b3a2937063603276b082b032b090b8609880b6b286b3767063603276b082b032b06098b28670b3706390b8609890b680b6603282b032b090b880b6b286603282b0b28682b032b06130a0b8b28682b0b260))).map Grid.toRows)
private def box11663_6_gram135_run0 : Option (Grid 12) := box11663_6_gram135_run0Rows.map Grid.ofRows
private theorem box11663_6_gram135_run0_eq : (box11663_6_gram134_left.bind (run row11663Orientation.signs 32 0x90b8609890b680b6b28692866032439182b032b09380913090b8609890b680b6b286b376603276b082b032b0938090b8609890b680b6b286b37670b3a2937063603276b082b032b090b8609880b6b286b3767063603276b082b032b06098b28670b3706390b8609890b680b6603282b032b090b880b6b286603282b0b28682b032b06130a0b8b28682b0b260)) = box11663_6_gram135_run0 := by decide +kernel

private def box11663_6_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram135_run0.bind (run row11663Orientation.signs 32 0x90b8609890b680b6b28692866032439182b032b09380913090b8609890b680b6b286b376603276b082b032b0938090b8609890b680b6b286b37670b3a2937063603276b082b032b090b86098))).map Grid.toRows)
private def box11663_6_gram135_run32 : Option (Grid 12) := box11663_6_gram135_run32Rows.map Grid.ofRows
private theorem box11663_6_gram135_run32_eq : (box11663_6_gram135_run0.bind (run row11663Orientation.signs 32 0x90b8609890b680b6b28692866032439182b032b09380913090b8609890b680b6b286b376603276b082b032b0938090b8609890b680b6b286b37670b3a2937063603276b082b032b090b86098)) = box11663_6_gram135_run32 := by decide +kernel

private def box11663_6_gram135_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram135_run32.bind (run row11663Orientation.signs 6 0x90b8609890b680b6b2869286))).map Grid.toRows)
private def box11663_6_gram135_run64 : Option (Grid 12) := box11663_6_gram135_run64Rows.map Grid.ofRows
private theorem box11663_6_gram135_run64_eq : (box11663_6_gram135_run32.bind (run row11663Orientation.signs 6 0x90b8609890b680b6b2869286)) = box11663_6_gram135_run64 := by decide +kernel

private theorem box11663_6_gram135_run : box11663_6_gram134_left.bind (run row11663Orientation.signs 70 0x90b8609890b680b6b28692866032439182b032b09380913090b8609890b680b6b286b376603276b082b032b0938090b8609890b680b6b286b37670b3a2937063603276b082b032b090b8609880b6b286b3767063603276b082b032b06098b28670b3706390b8609890b680b6603282b032b090b880b6b286603282b0b28682b032b06130a0b8b28682b0b260) = box11663_6_gram135_run64 :=
  run_from_eq row11663Orientation.signs 32 38 0x90b8609890b680b6b28692866032439182b032b09380913090b8609890b680b6b286b376603276b082b032b0938090b8609890b680b6b286b37670b3a2937063603276b082b032b090b8609880b6b286b3767063603276b082b032b06098b28670b3706390b8609890b680b6603282b032b090b880b6b286603282b0b28682b032b06130a0b8b28682b0b260 box11663_6_gram135_run0_eq (run_from_eq row11663Orientation.signs 32 6 0x90b8609890b680b6b28692866032439182b032b09380913090b8609890b680b6b286b376603276b082b032b0938090b8609890b680b6b286b37670b3a2937063603276b082b032b090b86098 box11663_6_gram135_run32_eq (box11663_6_gram135_run64_eq))

private def box11663_6_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram135_run64 0 0 3 11 (131542332914239) false).map Grid.toRows)
private def box11663_6_gram135_left : Option (Grid 12) := box11663_6_gram135_leftRows.map Grid.ofRows
private theorem box11663_6_gram135_left_eq : splitChild? row11663Orientation.signs box11663_6_gram135_run64 0 0 3 11 (131542332914239) false = box11663_6_gram135_left := by decide +kernel

private def box11663_6_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram135_run64 0 0 3 11 (131542332914239) true).map Grid.toRows)
private def box11663_6_gram135_right : Option (Grid 12) := box11663_6_gram135_rightRows.map Grid.ofRows
private theorem box11663_6_gram135_right_eq : splitChild? row11663Orientation.signs box11663_6_gram135_run64 0 0 3 11 (131542332914239) true = box11663_6_gram135_right := by decide +kernel

private def box11663_6_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram135_left.bind (run row11663Orientation.signs 32 0x21a5a1945164a254a4936493a2934293a18392636543a3924392a45293425342514265326432613253419321432132b02130619853a7928642a56493a2934293b26392632163a392913275219321432182b032b0a4909380213090b8619892b690b680b6928642a5519472b3a293a073b26392637163a392a092643291326132603240319321402182b032b0a4909380213090b86198609892b690b680b6928676b381b3a0b370b34293ba73b2639263a09260324391403182b072b032b09380b1309130))).map Grid.toRows)
private def box11663_6_gram136_run0 : Option (Grid 12) := box11663_6_gram136_run0Rows.map Grid.ofRows
private theorem box11663_6_gram136_run0_eq : (box11663_6_gram135_left.bind (run row11663Orientation.signs 32 0x21a5a1945164a254a4936493a2934293a18392636543a3924392a45293425342514265326432613253419321432132b02130619853a7928642a56493a2934293b26392632163a392913275219321432182b032b0a4909380213090b8619892b690b680b6928642a5519472b3a293a073b26392637163a392a092643291326132603240319321402182b032b0a4909380213090b86198609892b690b680b6928676b381b3a0b370b34293ba73b2639263a09260324391403182b072b032b09380b1309130)) = box11663_6_gram136_run0 := by decide +kernel

private def box11663_6_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram136_run0.bind (run row11663Orientation.signs 32 0x21a5a1945164a254a4936493a2934293a18392636543a3924392a45293425342514265326432613253419321432132b02130619853a7928642a56493a2934293b26392632163a392913275219321432182b032b0a4909380213090b8619892b690b680b6928642a5519472b3a293a073b26392637163a392a09264329132613260324031))).map Grid.toRows)
private def box11663_6_gram136_run32 : Option (Grid 12) := box11663_6_gram136_run32Rows.map Grid.ofRows
private theorem box11663_6_gram136_run32_eq : (box11663_6_gram136_run0.bind (run row11663Orientation.signs 32 0x21a5a1945164a254a4936493a2934293a18392636543a3924392a45293425342514265326432613253419321432132b02130619853a7928642a56493a2934293b26392632163a392913275219321432182b032b0a4909380213090b8619892b690b680b6928642a5519472b3a293a073b26392637163a392a09264329132613260324031)) = box11663_6_gram136_run32 := by decide +kernel

private def box11663_6_gram136_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram136_run32.bind (run row11663Orientation.signs 32 0x21a5a1945164a254a4936493a2934293a18392636543a3924392a45293425342514265326432613253419321432132b02130619853a7928642a56493a2934293b2639263))).map Grid.toRows)
private def box11663_6_gram136_run64 : Option (Grid 12) := box11663_6_gram136_run64Rows.map Grid.ofRows
private theorem box11663_6_gram136_run64_eq : (box11663_6_gram136_run32.bind (run row11663Orientation.signs 32 0x21a5a1945164a254a4936493a2934293a18392636543a3924392a45293425342514265326432613253419321432132b02130619853a7928642a56493a2934293b2639263)) = box11663_6_gram136_run64 := by decide +kernel

private def box11663_6_gram136_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram136_run64.bind (run row11663Orientation.signs 2 0x21a5a194))).map Grid.toRows)
private def box11663_6_gram136_run96 : Option (Grid 12) := box11663_6_gram136_run96Rows.map Grid.ofRows
private theorem box11663_6_gram136_run96_eq : (box11663_6_gram136_run64.bind (run row11663Orientation.signs 2 0x21a5a194)) = box11663_6_gram136_run96 := by decide +kernel

private theorem box11663_6_gram136_run : box11663_6_gram135_left.bind (run row11663Orientation.signs 98 0x21a5a1945164a254a4936493a2934293a18392636543a3924392a45293425342514265326432613253419321432132b02130619853a7928642a56493a2934293b26392632163a392913275219321432182b032b0a4909380213090b8619892b690b680b6928642a5519472b3a293a073b26392637163a392a092643291326132603240319321402182b032b0a4909380213090b86198609892b690b680b6928676b381b3a0b370b34293ba73b2639263a09260324391403182b072b032b09380b1309130) = box11663_6_gram136_run96 :=
  run_from_eq row11663Orientation.signs 32 66 0x21a5a1945164a254a4936493a2934293a18392636543a3924392a45293425342514265326432613253419321432132b02130619853a7928642a56493a2934293b26392632163a392913275219321432182b032b0a4909380213090b8619892b690b680b6928642a5519472b3a293a073b26392637163a392a092643291326132603240319321402182b032b0a4909380213090b86198609892b690b680b6928676b381b3a0b370b34293ba73b2639263a09260324391403182b072b032b09380b1309130 box11663_6_gram136_run0_eq (run_from_eq row11663Orientation.signs 32 34 0x21a5a1945164a254a4936493a2934293a18392636543a3924392a45293425342514265326432613253419321432132b02130619853a7928642a56493a2934293b26392632163a392913275219321432182b032b0a4909380213090b8619892b690b680b6928642a5519472b3a293a073b26392637163a392a09264329132613260324031 box11663_6_gram136_run32_eq (run_from_eq row11663Orientation.signs 32 2 0x21a5a1945164a254a4936493a2934293a18392636543a3924392a45293425342514265326432613253419321432132b02130619853a7928642a56493a2934293b2639263 box11663_6_gram136_run64_eq (box11663_6_gram136_run96_eq)))

def box11663_6_gram136 : Tree 12 := .close 98 0x21a5a1945164a254a4936493a2934293a18392636543a3924392a45293425342514265326432613253419321432132b02130619853a7928642a56493a2934293b26392632163a392913275219321432182b032b0a4909380213090b8619892b690b680b6928642a5519472b3a293a073b26392637163a392a092643291326132603240319321402182b032b0a4909380213090b86198609892b690b680b6928676b381b3a0b370b34293ba73b2639263a09260324391403182b072b032b09380b1309130
private theorem box11663_6_gram136_checked : box11663_6_gram136.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram135_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram136_run (by decide +kernel)

private def box11663_6_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram135_right.bind (run row11663Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11663_6_gram137_run0 : Option (Grid 12) := box11663_6_gram137_run0Rows.map Grid.ofRows
private theorem box11663_6_gram137_run0_eq : (box11663_6_gram135_right.bind (run row11663Orientation.signs 1 0x63b7)) = box11663_6_gram137_run0 := by decide +kernel

private theorem box11663_6_gram137_run : box11663_6_gram135_right.bind (run row11663Orientation.signs 1 0x63b7) = box11663_6_gram137_run0 :=
  box11663_6_gram137_run0_eq

def box11663_6_gram137 : Tree 12 := .close 1 0x63b7
private theorem box11663_6_gram137_checked : box11663_6_gram137.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram135_right = true :=
  Tree.checkToFrom_close_eq box11663_6_gram137_run (by decide +kernel)

def box11663_6_gram135 : Tree 12 := .split 70 0x90b8609890b680b6b28692866032439182b032b09380913090b8609890b680b6b286b376603276b082b032b0938090b8609890b680b6b286b37670b3a2937063603276b082b032b090b8609880b6b286b3767063603276b082b032b06098b28670b3706390b8609890b680b6603282b032b090b880b6b286603282b0b28682b032b06130a0b8b28682b0b260 3 11 (131542332914239) box11663_6_gram136 box11663_6_gram137
private theorem box11663_6_gram135_checked : box11663_6_gram135.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram134_left = true :=
  Tree.checkToFrom_split_eq box11663_6_gram135_run box11663_6_gram135_left_eq box11663_6_gram135_right_eq box11663_6_gram136_checked box11663_6_gram137_checked

private def box11663_6_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram134_right.bind (run row11663Orientation.signs 32 0x64b9609890b680b66132213090b8609890b680b66032439132b0b26090b8609890b680b6913232b0b26061302130a0b890b860b880b681b39263603232b0b260b130))).map Grid.toRows)
private def box11663_6_gram138_run0 : Option (Grid 12) := box11663_6_gram138_run0Rows.map Grid.ofRows
private theorem box11663_6_gram138_run0_eq : (box11663_6_gram134_right.bind (run row11663Orientation.signs 32 0x64b9609890b680b66132213090b8609890b680b66032439132b0b26090b8609890b680b6913232b0b26061302130a0b890b860b880b681b39263603232b0b260b130)) = box11663_6_gram138_run0 := by decide +kernel

private def box11663_6_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram138_run0.bind (run row11663Orientation.signs 1 0x64b9))).map Grid.toRows)
private def box11663_6_gram138_run32 : Option (Grid 12) := box11663_6_gram138_run32Rows.map Grid.ofRows
private theorem box11663_6_gram138_run32_eq : (box11663_6_gram138_run0.bind (run row11663Orientation.signs 1 0x64b9)) = box11663_6_gram138_run32 := by decide +kernel

private theorem box11663_6_gram138_run : box11663_6_gram134_right.bind (run row11663Orientation.signs 33 0x64b9609890b680b66132213090b8609890b680b66032439132b0b26090b8609890b680b6913232b0b26061302130a0b890b860b880b681b39263603232b0b260b130) = box11663_6_gram138_run32 :=
  run_from_eq row11663Orientation.signs 32 1 0x64b9609890b680b66132213090b8609890b680b66032439132b0b26090b8609890b680b6913232b0b26061302130a0b890b860b880b681b39263603232b0b260b130 box11663_6_gram138_run0_eq (box11663_6_gram138_run32_eq)

private def box11663_6_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram138_run32 0 0 3 11 (131353754864494) false).map Grid.toRows)
private def box11663_6_gram138_left : Option (Grid 12) := box11663_6_gram138_leftRows.map Grid.ofRows
private theorem box11663_6_gram138_left_eq : splitChild? row11663Orientation.signs box11663_6_gram138_run32 0 0 3 11 (131353754864494) false = box11663_6_gram138_left := by decide +kernel

private def box11663_6_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram138_run32 0 0 3 11 (131353754864494) true).map Grid.toRows)
private def box11663_6_gram138_right : Option (Grid 12) := box11663_6_gram138_rightRows.map Grid.ofRows
private theorem box11663_6_gram138_right_eq : splitChild? row11663Orientation.signs box11663_6_gram138_run32 0 0 3 11 (131353754864494) true = box11663_6_gram138_right := by decide +kernel

private def box11663_6_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram138_left.bind (run row11663Orientation.signs 32 0x42a5a254a29342939321432132b0a4909380213021b890b892b690b680b642a5a495a293a073b263a392a0928132603240319321432182b032b09380213021b892b682b690b642a570b3a2934293b2636032436132b0b260b230b13081306130))).map Grid.toRows)
private def box11663_6_gram139_run0 : Option (Grid 12) := box11663_6_gram139_run0Rows.map Grid.ofRows
private theorem box11663_6_gram139_run0_eq : (box11663_6_gram138_left.bind (run row11663Orientation.signs 32 0x42a5a254a29342939321432132b0a4909380213021b890b892b690b680b642a5a495a293a073b263a392a0928132603240319321432182b032b09380213021b892b682b690b642a570b3a2934293b2636032436132b0b260b230b13081306130)) = box11663_6_gram139_run0 := by decide +kernel

private def box11663_6_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram139_run0.bind (run row11663Orientation.signs 16 0x42a5a254a29342939321432132b0a4909380213021b890b892b690b680b642a5))).map Grid.toRows)
private def box11663_6_gram139_run32 : Option (Grid 12) := box11663_6_gram139_run32Rows.map Grid.ofRows
private theorem box11663_6_gram139_run32_eq : (box11663_6_gram139_run0.bind (run row11663Orientation.signs 16 0x42a5a254a29342939321432132b0a4909380213021b890b892b690b680b642a5)) = box11663_6_gram139_run32 := by decide +kernel

private theorem box11663_6_gram139_run : box11663_6_gram138_left.bind (run row11663Orientation.signs 48 0x42a5a254a29342939321432132b0a4909380213021b890b892b690b680b642a5a495a293a073b263a392a0928132603240319321432182b032b09380213021b892b682b690b642a570b3a2934293b2636032436132b0b260b230b13081306130) = box11663_6_gram139_run32 :=
  run_from_eq row11663Orientation.signs 32 16 0x42a5a254a29342939321432132b0a4909380213021b890b892b690b680b642a5a495a293a073b263a392a0928132603240319321432182b032b09380213021b892b682b690b642a570b3a2934293b2636032436132b0b260b230b13081306130 box11663_6_gram139_run0_eq (box11663_6_gram139_run32_eq)

def box11663_6_gram139 : Tree 12 := .close 48 0x42a5a254a29342939321432132b0a4909380213021b890b892b690b680b642a5a495a293a073b263a392a0928132603240319321432182b032b09380213021b892b682b690b642a570b3a2934293b2636032436132b0b260b230b13081306130
private theorem box11663_6_gram139_checked : box11663_6_gram139.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram138_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram139_run (by decide +kernel)

private def box11663_6_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram138_right.bind (run row11663Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11663_6_gram140_run0 : Option (Grid 12) := box11663_6_gram140_run0Rows.map Grid.ofRows
private theorem box11663_6_gram140_run0_eq : (box11663_6_gram138_right.bind (run row11663Orientation.signs 1 0x63b7)) = box11663_6_gram140_run0 := by decide +kernel

private theorem box11663_6_gram140_run : box11663_6_gram138_right.bind (run row11663Orientation.signs 1 0x63b7) = box11663_6_gram140_run0 :=
  box11663_6_gram140_run0_eq

def box11663_6_gram140 : Tree 12 := .close 1 0x63b7
private theorem box11663_6_gram140_checked : box11663_6_gram140.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram138_right = true :=
  Tree.checkToFrom_close_eq box11663_6_gram140_run (by decide +kernel)

def box11663_6_gram138 : Tree 12 := .split 33 0x64b9609890b680b66132213090b8609890b680b66032439132b0b26090b8609890b680b6913232b0b26061302130a0b890b860b880b681b39263603232b0b260b130 3 11 (131353754864494) box11663_6_gram139 box11663_6_gram140
private theorem box11663_6_gram138_checked : box11663_6_gram138.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram134_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram138_run box11663_6_gram138_left_eq box11663_6_gram138_right_eq box11663_6_gram139_checked box11663_6_gram140_checked

def box11663_6_gram134 : Tree 12 := .split 1 0x7263 0 11 (150501138800687) box11663_6_gram135 box11663_6_gram138
private theorem box11663_6_gram134_checked : box11663_6_gram134.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram133_left = true :=
  Tree.checkToFrom_split_eq box11663_6_gram134_run box11663_6_gram134_left_eq box11663_6_gram134_right_eq box11663_6_gram135_checked box11663_6_gram138_checked

private def box11663_6_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram133_right.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_6_gram141_run0 : Option (Grid 12) := box11663_6_gram141_run0Rows.map Grid.ofRows
private theorem box11663_6_gram141_run0_eq : (box11663_6_gram133_right.bind (run row11663Orientation.signs 1 0xb083)) = box11663_6_gram141_run0 := by decide +kernel

private theorem box11663_6_gram141_run : box11663_6_gram133_right.bind (run row11663Orientation.signs 1 0xb083) = box11663_6_gram141_run0 :=
  box11663_6_gram141_run0_eq

def box11663_6_gram141 : Tree 12 := .close 1 0xb083
private theorem box11663_6_gram141_checked : box11663_6_gram141.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram133_right = true :=
  Tree.checkToFrom_close_eq box11663_6_gram141_run (by decide +kernel)

def box11663_6_gram133 : Tree 12 := .split 17 0x609890b660323260609890b6a3b8609893b692b682b6b896603296b890b890b6b896 3 11 (150030180126251) box11663_6_gram134 box11663_6_gram141
private theorem box11663_6_gram133_checked : box11663_6_gram133.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram132_left = true :=
  Tree.checkToFrom_split_eq box11663_6_gram133_run box11663_6_gram133_left_eq box11663_6_gram133_right_eq box11663_6_gram134_checked box11663_6_gram141_checked

private def box11663_6_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram132_right.bind (run row11663Orientation.signs 3 0xa3b890b893b6))).map Grid.toRows)
private def box11663_6_gram142_run0 : Option (Grid 12) := box11663_6_gram142_run0Rows.map Grid.ofRows
private theorem box11663_6_gram142_run0_eq : (box11663_6_gram132_right.bind (run row11663Orientation.signs 3 0xa3b890b893b6)) = box11663_6_gram142_run0 := by decide +kernel

private theorem box11663_6_gram142_run : box11663_6_gram132_right.bind (run row11663Orientation.signs 3 0xa3b890b893b6) = box11663_6_gram142_run0 :=
  box11663_6_gram142_run0_eq

private def box11663_6_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram142_run0 0 0 3 11 (150030180126251) false).map Grid.toRows)
private def box11663_6_gram142_left : Option (Grid 12) := box11663_6_gram142_leftRows.map Grid.ofRows
private theorem box11663_6_gram142_left_eq : splitChild? row11663Orientation.signs box11663_6_gram142_run0 0 0 3 11 (150030180126251) false = box11663_6_gram142_left := by decide +kernel

private def box11663_6_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram142_run0 0 0 3 11 (150030180126251) true).map Grid.toRows)
private def box11663_6_gram142_right : Option (Grid 12) := box11663_6_gram142_rightRows.map Grid.ofRows
private theorem box11663_6_gram142_right_eq : splitChild? row11663Orientation.signs box11663_6_gram142_run0 0 0 3 11 (150030180126251) true = box11663_6_gram142_right := by decide +kernel

private def box11663_6_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram142_left.bind (run row11663Orientation.signs 7 0xb26332b082b676b3b26332b0b230))).map Grid.toRows)
private def box11663_6_gram143_run0 : Option (Grid 12) := box11663_6_gram143_run0Rows.map Grid.ofRows
private theorem box11663_6_gram143_run0_eq : (box11663_6_gram142_left.bind (run row11663Orientation.signs 7 0xb26332b082b676b3b26332b0b230)) = box11663_6_gram143_run0 := by decide +kernel

private theorem box11663_6_gram143_run : box11663_6_gram142_left.bind (run row11663Orientation.signs 7 0xb26332b082b676b3b26332b0b230) = box11663_6_gram143_run0 :=
  box11663_6_gram143_run0_eq

private def box11663_6_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram143_run0 0 0 0 11 (187749669258257) false).map Grid.toRows)
private def box11663_6_gram143_left : Option (Grid 12) := box11663_6_gram143_leftRows.map Grid.ofRows
private theorem box11663_6_gram143_left_eq : splitChild? row11663Orientation.signs box11663_6_gram143_run0 0 0 0 11 (187749669258257) false = box11663_6_gram143_left := by decide +kernel

private def box11663_6_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_6_gram143_run0 0 0 0 11 (187749669258257) true).map Grid.toRows)
private def box11663_6_gram143_right : Option (Grid 12) := box11663_6_gram143_rightRows.map Grid.ofRows
private theorem box11663_6_gram143_right_eq : splitChild? row11663Orientation.signs box11663_6_gram143_run0 0 0 0 11 (187749669258257) true = box11663_6_gram143_right := by decide +kernel

private def box11663_6_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram143_left.bind (run row11663Orientation.signs 32 0x93429321432132b0b230213092b6b376b27642a5a49542932183726376b14361932132b0a490a290b230b130213061b821b890b8619892b682b690b680b6b376b2766493a0737263a392a09264328132603276b140319321432132b0b230b1306198609892b690b680b670b6b376b27642a564934293726371638132613276b1a290213090b86198609892b690b680b62183a073a092813261326032439182b032b0a290b2808130213090b860b892b690b680b670b6a073b263816391326132603232b061302130609892b690b670b670b360b3b263603232b0b130))).map Grid.toRows)
private def box11663_6_gram144_run0 : Option (Grid 12) := box11663_6_gram144_run0Rows.map Grid.ofRows
private theorem box11663_6_gram144_run0_eq : (box11663_6_gram143_left.bind (run row11663Orientation.signs 32 0x93429321432132b0b230213092b6b376b27642a5a49542932183726376b14361932132b0a490a290b230b130213061b821b890b8619892b682b690b680b6b376b2766493a0737263a392a09264328132603276b140319321432132b0b230b1306198609892b690b680b670b6b376b27642a564934293726371638132613276b1a290213090b86198609892b690b680b62183a073a092813261326032439182b032b0a290b2808130213090b860b892b690b680b670b6a073b263816391326132603232b061302130609892b690b670b670b360b3b263603232b0b130)) = box11663_6_gram144_run0 := by decide +kernel

private def box11663_6_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram144_run0.bind (run row11663Orientation.signs 32 0x93429321432132b0b230213092b6b376b27642a5a49542932183726376b14361932132b0a490a290b230b130213061b821b890b8619892b682b690b680b6b376b2766493a0737263a392a09264328132603276b140319321432132b0b230b1306198609892b690b680b670b6b376b27642a564934293726371638132613276b1a290213090b86198609892b690b680b62183a073a092813261326032))).map Grid.toRows)
private def box11663_6_gram144_run32 : Option (Grid 12) := box11663_6_gram144_run32Rows.map Grid.ofRows
private theorem box11663_6_gram144_run32_eq : (box11663_6_gram144_run0.bind (run row11663Orientation.signs 32 0x93429321432132b0b230213092b6b376b27642a5a49542932183726376b14361932132b0a490a290b230b130213061b821b890b8619892b682b690b680b6b376b2766493a0737263a392a09264328132603276b140319321432132b0b230b1306198609892b690b680b670b6b376b27642a564934293726371638132613276b1a290213090b86198609892b690b680b62183a073a092813261326032)) = box11663_6_gram144_run32 := by decide +kernel

private def box11663_6_gram144_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram144_run32.bind (run row11663Orientation.signs 32 0x93429321432132b0b230213092b6b376b27642a5a49542932183726376b14361932132b0a490a290b230b130213061b821b890b8619892b682b690b680b6b376b2766493a0737263a392a09264328132603276b140319321432132b0))).map Grid.toRows)
private def box11663_6_gram144_run64 : Option (Grid 12) := box11663_6_gram144_run64Rows.map Grid.ofRows
private theorem box11663_6_gram144_run64_eq : (box11663_6_gram144_run32.bind (run row11663Orientation.signs 32 0x93429321432132b0b230213092b6b376b27642a5a49542932183726376b14361932132b0a490a290b230b130213061b821b890b8619892b682b690b680b6b376b2766493a0737263a392a09264328132603276b140319321432132b0)) = box11663_6_gram144_run64 := by decide +kernel

private def box11663_6_gram144_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram144_run64.bind (run row11663Orientation.signs 14 0x93429321432132b0b230213092b6b376b27642a5a495429321837263))).map Grid.toRows)
private def box11663_6_gram144_run96 : Option (Grid 12) := box11663_6_gram144_run96Rows.map Grid.ofRows
private theorem box11663_6_gram144_run96_eq : (box11663_6_gram144_run64.bind (run row11663Orientation.signs 14 0x93429321432132b0b230213092b6b376b27642a5a495429321837263)) = box11663_6_gram144_run96 := by decide +kernel

private theorem box11663_6_gram144_run : box11663_6_gram143_left.bind (run row11663Orientation.signs 110 0x93429321432132b0b230213092b6b376b27642a5a49542932183726376b14361932132b0a490a290b230b130213061b821b890b8619892b682b690b680b6b376b2766493a0737263a392a09264328132603276b140319321432132b0b230b1306198609892b690b680b670b6b376b27642a564934293726371638132613276b1a290213090b86198609892b690b680b62183a073a092813261326032439182b032b0a290b2808130213090b860b892b690b680b670b6a073b263816391326132603232b061302130609892b690b670b670b360b3b263603232b0b130) = box11663_6_gram144_run96 :=
  run_from_eq row11663Orientation.signs 32 78 0x93429321432132b0b230213092b6b376b27642a5a49542932183726376b14361932132b0a490a290b230b130213061b821b890b8619892b682b690b680b6b376b2766493a0737263a392a09264328132603276b140319321432132b0b230b1306198609892b690b680b670b6b376b27642a564934293726371638132613276b1a290213090b86198609892b690b680b62183a073a092813261326032439182b032b0a290b2808130213090b860b892b690b680b670b6a073b263816391326132603232b061302130609892b690b670b670b360b3b263603232b0b130 box11663_6_gram144_run0_eq (run_from_eq row11663Orientation.signs 32 46 0x93429321432132b0b230213092b6b376b27642a5a49542932183726376b14361932132b0a490a290b230b130213061b821b890b8619892b682b690b680b6b376b2766493a0737263a392a09264328132603276b140319321432132b0b230b1306198609892b690b680b670b6b376b27642a564934293726371638132613276b1a290213090b86198609892b690b680b62183a073a092813261326032 box11663_6_gram144_run32_eq (run_from_eq row11663Orientation.signs 32 14 0x93429321432132b0b230213092b6b376b27642a5a49542932183726376b14361932132b0a490a290b230b130213061b821b890b8619892b682b690b680b6b376b2766493a0737263a392a09264328132603276b140319321432132b0 box11663_6_gram144_run64_eq (box11663_6_gram144_run96_eq)))

def box11663_6_gram144 : Tree 12 := .close 110 0x93429321432132b0b230213092b6b376b27642a5a49542932183726376b14361932132b0a490a290b230b130213061b821b890b8619892b682b690b680b6b376b2766493a0737263a392a09264328132603276b140319321432132b0b230b1306198609892b690b680b670b6b376b27642a564934293726371638132613276b1a290213090b86198609892b690b680b62183a073a092813261326032439182b032b0a290b2808130213090b860b892b690b680b670b6a073b263816391326132603232b061302130609892b690b670b670b360b3b263603232b0b130
private theorem box11663_6_gram144_checked : box11663_6_gram144.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram143_left = true :=
  Tree.checkToFrom_close_eq box11663_6_gram144_run (by decide +kernel)

private def box11663_6_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram143_right.bind (run row11663Orientation.signs 10 0x32b772b6763272b032b0b28082b672b670b6b230))).map Grid.toRows)
private def box11663_6_gram145_run0 : Option (Grid 12) := box11663_6_gram145_run0Rows.map Grid.ofRows
private theorem box11663_6_gram145_run0_eq : (box11663_6_gram143_right.bind (run row11663Orientation.signs 10 0x32b772b6763272b032b0b28082b672b670b6b230)) = box11663_6_gram145_run0 := by decide +kernel

private theorem box11663_6_gram145_run : box11663_6_gram143_right.bind (run row11663Orientation.signs 10 0x32b772b6763272b032b0b28082b672b670b6b230) = box11663_6_gram145_run0 :=
  box11663_6_gram145_run0_eq

def box11663_6_gram145 : Tree 12 := .close 10 0x32b772b6763272b032b0b28082b672b670b6b230
private theorem box11663_6_gram145_checked : box11663_6_gram145.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram143_right = true :=
  Tree.checkToFrom_close_eq box11663_6_gram145_run (by decide +kernel)

def box11663_6_gram143 : Tree 12 := .split 7 0xb26332b082b676b3b26332b0b230 0 11 (187749669258257) box11663_6_gram144 box11663_6_gram145
private theorem box11663_6_gram143_checked : box11663_6_gram143.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram142_left = true :=
  Tree.checkToFrom_split_eq box11663_6_gram143_run box11663_6_gram143_left_eq box11663_6_gram143_right_eq box11663_6_gram144_checked box11663_6_gram145_checked

private def box11663_6_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_6_gram142_right.bind (run row11663Orientation.signs 1 0x63b7))).map Grid.toRows)
private def box11663_6_gram146_run0 : Option (Grid 12) := box11663_6_gram146_run0Rows.map Grid.ofRows
private theorem box11663_6_gram146_run0_eq : (box11663_6_gram142_right.bind (run row11663Orientation.signs 1 0x63b7)) = box11663_6_gram146_run0 := by decide +kernel

private theorem box11663_6_gram146_run : box11663_6_gram142_right.bind (run row11663Orientation.signs 1 0x63b7) = box11663_6_gram146_run0 :=
  box11663_6_gram146_run0_eq

def box11663_6_gram146 : Tree 12 := .close 1 0x63b7
private theorem box11663_6_gram146_checked : box11663_6_gram146.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram142_right = true :=
  Tree.checkToFrom_close_eq box11663_6_gram146_run (by decide +kernel)

def box11663_6_gram142 : Tree 12 := .split 3 0xa3b890b893b6 3 11 (150030180126251) box11663_6_gram143 box11663_6_gram146
private theorem box11663_6_gram142_checked : box11663_6_gram142.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram132_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram142_run box11663_6_gram142_left_eq box11663_6_gram142_right_eq box11663_6_gram143_checked box11663_6_gram146_checked

def box11663_6_gram132 : Tree 12 := .split 11 0x96b8b89696b8b89696b8b89696b8b89696b8b89696b8 0 11 (169125404029472) box11663_6_gram133 box11663_6_gram142
private theorem box11663_6_gram132_checked : box11663_6_gram132.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram120_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram132_run box11663_6_gram132_left_eq box11663_6_gram132_right_eq box11663_6_gram133_checked box11663_6_gram142_checked

def box11663_6_gram120 : Tree 12 := .split 0 0x0 8 11 (-70590650531283) box11663_6_gram121 box11663_6_gram132
theorem box11663_6_gram120_checked : box11663_6_gram120.checkToFrom row11663Orientation.signs (fun _ => false) box11663_6_gram114_right = true :=
  Tree.checkToFrom_split_eq box11663_6_gram120_run box11663_6_gram120_left_eq box11663_6_gram120_right_eq box11663_6_gram121_checked box11663_6_gram132_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
