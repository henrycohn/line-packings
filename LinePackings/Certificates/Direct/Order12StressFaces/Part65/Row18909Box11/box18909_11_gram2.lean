module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part65.Row18909Box11.Bounds

/-! # Gram checks for row 18909 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box18909_11_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram1_left.bind (run row18909Orientation.signs 2 0x63979531))).map Grid.toRows)
private def box18909_11_gram2_run0 : Option (Grid 12) := box18909_11_gram2_run0Rows.map Grid.ofRows
private theorem box18909_11_gram2_run0_eq : (box18909_11_gram1_left.bind (run row18909Orientation.signs 2 0x63979531)) = box18909_11_gram2_run0 := by decide +kernel

private theorem box18909_11_gram2_run : box18909_11_gram1_left.bind (run row18909Orientation.signs 2 0x63979531) = box18909_11_gram2_run0 :=
  box18909_11_gram2_run0_eq

private def box18909_11_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram2_run0 0 0 1 9 (70456506721441) false).map Grid.toRows)
private def box18909_11_gram2_left : Option (Grid 12) := box18909_11_gram2_leftRows.map Grid.ofRows
private theorem box18909_11_gram2_left_eq : splitChild? row18909Orientation.signs box18909_11_gram2_run0 0 0 1 9 (70456506721441) false = box18909_11_gram2_left := by decide +kernel

private def box18909_11_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram2_run0 0 0 1 9 (70456506721441) true).map Grid.toRows)
private def box18909_11_gram2_right : Option (Grid 12) := box18909_11_gram2_rightRows.map Grid.ofRows
private theorem box18909_11_gram2_right_eq : splitChild? row18909Orientation.signs box18909_11_gram2_run0 0 0 1 9 (70456506721441) true = box18909_11_gram2_right := by decide +kernel

private theorem box18909_11_gram3_run : box18909_11_gram2_left.bind (run row18909Orientation.signs 0 0x0) = box18909_11_gram2_left :=
  run_from_zero row18909Orientation.signs 0 box18909_11_gram2_left

private def box18909_11_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram2_left 0 0 5 9 (24003414473609) false).map Grid.toRows)
private def box18909_11_gram3_left : Option (Grid 12) := box18909_11_gram3_leftRows.map Grid.ofRows
private theorem box18909_11_gram3_left_eq : splitChild? row18909Orientation.signs box18909_11_gram2_left 0 0 5 9 (24003414473609) false = box18909_11_gram3_left := by decide +kernel

private def box18909_11_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram2_left 0 0 5 9 (24003414473609) true).map Grid.toRows)
private def box18909_11_gram3_right : Option (Grid 12) := box18909_11_gram3_rightRows.map Grid.ofRows
private theorem box18909_11_gram3_right_eq : splitChild? row18909Orientation.signs box18909_11_gram2_left 0 0 5 9 (24003414473609) true = box18909_11_gram3_right := by decide +kernel

private def box18909_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram3_left.bind (run row18909Orientation.signs 32 0x508285415031852082b65496b29686958195b2658594653253913210b598b9868695986585949853925391532153b562653285418231213032105496b2968695645392532153653286312130321063956195859461948193985321536152653254316390213032102153605253914391935190518541903150319153549153919351))).map Grid.toRows)
private def box18909_11_gram4_run0 : Option (Grid 12) := box18909_11_gram4_run0Rows.map Grid.ofRows
private theorem box18909_11_gram4_run0_eq : (box18909_11_gram3_left.bind (run row18909Orientation.signs 32 0x508285415031852082b65496b29686958195b2658594653253913210b598b9868695986585949853925391532153b562653285418231213032105496b2968695645392532153653286312130321063956195859461948193985321536152653254316390213032102153605253914391935190518541903150319153549153919351)) = box18909_11_gram4_run0 := by decide +kernel

private def box18909_11_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram4_run0.bind (run row18909Orientation.signs 32 0x508285415031852082b65496b29686958195b2658594653253913210b598b9868695986585949853925391532153b562653285418231213032105496b29686956453))).map Grid.toRows)
private def box18909_11_gram4_run32 : Option (Grid 12) := box18909_11_gram4_run32Rows.map Grid.ofRows
private theorem box18909_11_gram4_run32_eq : (box18909_11_gram4_run0.bind (run row18909Orientation.signs 32 0x508285415031852082b65496b29686958195b2658594653253913210b598b9868695986585949853925391532153b562653285418231213032105496b29686956453)) = box18909_11_gram4_run32 := by decide +kernel

private def box18909_11_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram4_run32.bind (run row18909Orientation.signs 1 0x5082))).map Grid.toRows)
private def box18909_11_gram4_run64 : Option (Grid 12) := box18909_11_gram4_run64Rows.map Grid.ofRows
private theorem box18909_11_gram4_run64_eq : (box18909_11_gram4_run32.bind (run row18909Orientation.signs 1 0x5082)) = box18909_11_gram4_run64 := by decide +kernel

private theorem box18909_11_gram4_run : box18909_11_gram3_left.bind (run row18909Orientation.signs 65 0x508285415031852082b65496b29686958195b2658594653253913210b598b9868695986585949853925391532153b562653285418231213032105496b2968695645392532153653286312130321063956195859461948193985321536152653254316390213032102153605253914391935190518541903150319153549153919351) = box18909_11_gram4_run64 :=
  run_from_eq row18909Orientation.signs 32 33 0x508285415031852082b65496b29686958195b2658594653253913210b598b9868695986585949853925391532153b562653285418231213032105496b2968695645392532153653286312130321063956195859461948193985321536152653254316390213032102153605253914391935190518541903150319153549153919351 box18909_11_gram4_run0_eq (run_from_eq row18909Orientation.signs 32 1 0x508285415031852082b65496b29686958195b2658594653253913210b598b9868695986585949853925391532153b562653285418231213032105496b29686956453 box18909_11_gram4_run32_eq (box18909_11_gram4_run64_eq))

def box18909_11_gram4 : Tree 12 := .close 65 0x508285415031852082b65496b29686958195b2658594653253913210b598b9868695986585949853925391532153b562653285418231213032105496b2968695645392532153653286312130321063956195859461948193985321536152653254316390213032102153605253914391935190518541903150319153549153919351
private theorem box18909_11_gram4_checked : box18909_11_gram4.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram3_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram4_run (by decide +kernel)

private theorem box18909_11_gram5_run : box18909_11_gram3_right.bind (run row18909Orientation.signs 0 0x0) = box18909_11_gram3_right :=
  run_from_zero row18909Orientation.signs 0 box18909_11_gram3_right

private def box18909_11_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram3_right 0 0 3 9 (-138983079556324) false).map Grid.toRows)
private def box18909_11_gram5_left : Option (Grid 12) := box18909_11_gram5_leftRows.map Grid.ofRows
private theorem box18909_11_gram5_left_eq : splitChild? row18909Orientation.signs box18909_11_gram3_right 0 0 3 9 (-138983079556324) false = box18909_11_gram5_left := by decide +kernel

private def box18909_11_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram3_right 0 0 3 9 (-138983079556324) true).map Grid.toRows)
private def box18909_11_gram5_right : Option (Grid 12) := box18909_11_gram5_rightRows.map Grid.ofRows
private theorem box18909_11_gram5_right_eq : splitChild? row18909Orientation.signs box18909_11_gram3_right 0 0 3 9 (-138983079556324) true = box18909_11_gram5_right := by decide +kernel

private def box18909_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram5_left.bind (run row18909Orientation.signs 32 0x9531531050828591852082b686959853825365328591539193518541503191303210b29882b654969276869576956395b26572632153b56265328231903121303210b59864987695639592532153653285917591b986869563957693759398536532859163959853653285915391935163909130605265326032539193519031503163909130213032109853215360526032859153919351903180315031321063978193908321535391935198319531))).map Grid.toRows)
private def box18909_11_gram6_run0 : Option (Grid 12) := box18909_11_gram6_run0Rows.map Grid.ofRows
private theorem box18909_11_gram6_run0_eq : (box18909_11_gram5_left.bind (run row18909Orientation.signs 32 0x9531531050828591852082b686959853825365328591539193518541503191303210b29882b654969276869576956395b26572632153b56265328231903121303210b59864987695639592532153653285917591b986869563957693759398536532859163959853653285915391935163909130605265326032539193519031503163909130213032109853215360526032859153919351903180315031321063978193908321535391935198319531)) = box18909_11_gram6_run0 := by decide +kernel

private def box18909_11_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram6_run0.bind (run row18909Orientation.signs 32 0x9531531050828591852082b686959853825365328591539193518541503191303210b29882b654969276869576956395b26572632153b56265328231903121303210b59864987695639592532153653285917591b9868695639576937593985365328591639598536532859153919351))).map Grid.toRows)
private def box18909_11_gram6_run32 : Option (Grid 12) := box18909_11_gram6_run32Rows.map Grid.ofRows
private theorem box18909_11_gram6_run32_eq : (box18909_11_gram6_run0.bind (run row18909Orientation.signs 32 0x9531531050828591852082b686959853825365328591539193518541503191303210b29882b654969276869576956395b26572632153b56265328231903121303210b59864987695639592532153653285917591b9868695639576937593985365328591639598536532859153919351)) = box18909_11_gram6_run32 := by decide +kernel

private def box18909_11_gram6_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram6_run32.bind (run row18909Orientation.signs 24 0x9531531050828591852082b686959853825365328591539193518541503191303210b29882b654969276869576956395))).map Grid.toRows)
private def box18909_11_gram6_run64 : Option (Grid 12) := box18909_11_gram6_run64Rows.map Grid.ofRows
private theorem box18909_11_gram6_run64_eq : (box18909_11_gram6_run32.bind (run row18909Orientation.signs 24 0x9531531050828591852082b686959853825365328591539193518541503191303210b29882b654969276869576956395)) = box18909_11_gram6_run64 := by decide +kernel

private theorem box18909_11_gram6_run : box18909_11_gram5_left.bind (run row18909Orientation.signs 88 0x9531531050828591852082b686959853825365328591539193518541503191303210b29882b654969276869576956395b26572632153b56265328231903121303210b59864987695639592532153653285917591b986869563957693759398536532859163959853653285915391935163909130605265326032539193519031503163909130213032109853215360526032859153919351903180315031321063978193908321535391935198319531) = box18909_11_gram6_run64 :=
  run_from_eq row18909Orientation.signs 32 56 0x9531531050828591852082b686959853825365328591539193518541503191303210b29882b654969276869576956395b26572632153b56265328231903121303210b59864987695639592532153653285917591b986869563957693759398536532859163959853653285915391935163909130605265326032539193519031503163909130213032109853215360526032859153919351903180315031321063978193908321535391935198319531 box18909_11_gram6_run0_eq (run_from_eq row18909Orientation.signs 32 24 0x9531531050828591852082b686959853825365328591539193518541503191303210b29882b654969276869576956395b26572632153b56265328231903121303210b59864987695639592532153653285917591b9868695639576937593985365328591639598536532859153919351 box18909_11_gram6_run32_eq (box18909_11_gram6_run64_eq))

def box18909_11_gram6 : Tree 12 := .close 88 0x9531531050828591852082b686959853825365328591539193518541503191303210b29882b654969276869576956395b26572632153b56265328231903121303210b59864987695639592532153653285917591b986869563957693759398536532859163959853653285915391935163909130605265326032539193519031503163909130213032109853215360526032859153919351903180315031321063978193908321535391935198319531
private theorem box18909_11_gram6_checked : box18909_11_gram6.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram5_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram6_run (by decide +kernel)

private theorem box18909_11_gram7_run : box18909_11_gram5_right.bind (run row18909Orientation.signs 0 0x0) = box18909_11_gram5_right :=
  run_from_zero row18909Orientation.signs 0 box18909_11_gram5_right

private def box18909_11_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram5_right 0 0 1 9 (47976238563269) false).map Grid.toRows)
private def box18909_11_gram7_left : Option (Grid 12) := box18909_11_gram7_leftRows.map Grid.ofRows
private theorem box18909_11_gram7_left_eq : splitChild? row18909Orientation.signs box18909_11_gram5_right 0 0 1 9 (47976238563269) false = box18909_11_gram7_left := by decide +kernel

private def box18909_11_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram5_right 0 0 1 9 (47976238563269) true).map Grid.toRows)
private def box18909_11_gram7_right : Option (Grid 12) := box18909_11_gram7_rightRows.map Grid.ofRows
private theorem box18909_11_gram7_right_eq : splitChild? row18909Orientation.signs box18909_11_gram5_right 0 0 1 9 (47976238563269) true = box18909_11_gram7_right := by decide +kernel

private def box18909_11_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram7_left.bind (run row18909Orientation.signs 7 0x6152653263906194439190519831))).map Grid.toRows)
private def box18909_11_gram8_run0 : Option (Grid 12) := box18909_11_gram8_run0Rows.map Grid.ofRows
private theorem box18909_11_gram8_run0_eq : (box18909_11_gram7_left.bind (run row18909Orientation.signs 7 0x6152653263906194439190519831)) = box18909_11_gram8_run0 := by decide +kernel

private theorem box18909_11_gram8_run : box18909_11_gram7_left.bind (run row18909Orientation.signs 7 0x6152653263906194439190519831) = box18909_11_gram8_run0 :=
  box18909_11_gram8_run0_eq

private def box18909_11_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram8_run0 0 0 5 9 (45425778507057) false).map Grid.toRows)
private def box18909_11_gram8_left : Option (Grid 12) := box18909_11_gram8_leftRows.map Grid.ofRows
private theorem box18909_11_gram8_left_eq : splitChild? row18909Orientation.signs box18909_11_gram8_run0 0 0 5 9 (45425778507057) false = box18909_11_gram8_left := by decide +kernel

private def box18909_11_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram8_run0 0 0 5 9 (45425778507057) true).map Grid.toRows)
private def box18909_11_gram8_right : Option (Grid 12) := box18909_11_gram8_rightRows.map Grid.ofRows
private theorem box18909_11_gram8_right_eq : splitChild? row18909Orientation.signs box18909_11_gram8_run0 0 0 5 9 (45425778507057) true = box18909_11_gram8_right := by decide +kernel

private def box18909_11_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram8_left.bind (run row18909Orientation.signs 12 0x814398536453215365328591905185416395759154915391))).map Grid.toRows)
private def box18909_11_gram9_run0 : Option (Grid 12) := box18909_11_gram9_run0Rows.map Grid.ofRows
private theorem box18909_11_gram9_run0_eq : (box18909_11_gram8_left.bind (run row18909Orientation.signs 12 0x814398536453215365328591905185416395759154915391)) = box18909_11_gram9_run0 := by decide +kernel

private theorem box18909_11_gram9_run : box18909_11_gram8_left.bind (run row18909Orientation.signs 12 0x814398536453215365328591905185416395759154915391) = box18909_11_gram9_run0 :=
  box18909_11_gram9_run0_eq

private def box18909_11_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram9_run0 0 0 3 9 (-120068561364453) false).map Grid.toRows)
private def box18909_11_gram9_left : Option (Grid 12) := box18909_11_gram9_leftRows.map Grid.ofRows
private theorem box18909_11_gram9_left_eq : splitChild? row18909Orientation.signs box18909_11_gram9_run0 0 0 3 9 (-120068561364453) false = box18909_11_gram9_left := by decide +kernel

private def box18909_11_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram9_run0 0 0 3 9 (-120068561364453) true).map Grid.toRows)
private def box18909_11_gram9_right : Option (Grid 12) := box18909_11_gram9_rightRows.map Grid.ofRows
private theorem box18909_11_gram9_right_eq : splitChild? row18909Orientation.signs box18909_11_gram9_run0 0 0 3 9 (-120068561364453) true = box18909_11_gram9_right := by decide +kernel

private def box18909_11_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram9_left.bind (run row18909Orientation.signs 32 0xa0b8b098a8b698b6a895a695b9659865b065b5838653b562b362b062a05280526052853265328591a291a971a0716031824032402130b29882b64296b98686956395a19561959865b265926392534253215365328591a971405150313210b5986397a09754964296b986869564956395a195a9757593719370939853215385438143653285915391439198318231903121303210))).map Grid.toRows)
private def box18909_11_gram10_run0 : Option (Grid 12) := box18909_11_gram10_run0Rows.map Grid.ofRows
private theorem box18909_11_gram10_run0_eq : (box18909_11_gram9_left.bind (run row18909Orientation.signs 32 0xa0b8b098a8b698b6a895a695b9659865b065b5838653b562b362b062a05280526052853265328591a291a971a0716031824032402130b29882b64296b98686956395a19561959865b265926392534253215365328591a971405150313210b5986397a09754964296b986869564956395a195a9757593719370939853215385438143653285915391439198318231903121303210)) = box18909_11_gram10_run0 := by decide +kernel

private def box18909_11_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram10_run0.bind (run row18909Orientation.signs 32 0xa0b8b098a8b698b6a895a695b9659865b065b5838653b562b362b062a05280526052853265328591a291a971a0716031824032402130b29882b64296b98686956395a19561959865b26592639253425321536532))).map Grid.toRows)
private def box18909_11_gram10_run32 : Option (Grid 12) := box18909_11_gram10_run32Rows.map Grid.ofRows
private theorem box18909_11_gram10_run32_eq : (box18909_11_gram10_run0.bind (run row18909Orientation.signs 32 0xa0b8b098a8b698b6a895a695b9659865b065b5838653b562b362b062a05280526052853265328591a291a971a0716031824032402130b29882b64296b98686956395a19561959865b26592639253425321536532)) = box18909_11_gram10_run32 := by decide +kernel

private def box18909_11_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram10_run32.bind (run row18909Orientation.signs 10 0xa0b8b098a8b698b6a895a695b9659865b065b583))).map Grid.toRows)
private def box18909_11_gram10_run64 : Option (Grid 12) := box18909_11_gram10_run64Rows.map Grid.ofRows
private theorem box18909_11_gram10_run64_eq : (box18909_11_gram10_run32.bind (run row18909Orientation.signs 10 0xa0b8b098a8b698b6a895a695b9659865b065b583)) = box18909_11_gram10_run64 := by decide +kernel

private theorem box18909_11_gram10_run : box18909_11_gram9_left.bind (run row18909Orientation.signs 74 0xa0b8b098a8b698b6a895a695b9659865b065b5838653b562b362b062a05280526052853265328591a291a971a0716031824032402130b29882b64296b98686956395a19561959865b265926392534253215365328591a971405150313210b5986397a09754964296b986869564956395a195a9757593719370939853215385438143653285915391439198318231903121303210) = box18909_11_gram10_run64 :=
  run_from_eq row18909Orientation.signs 32 42 0xa0b8b098a8b698b6a895a695b9659865b065b5838653b562b362b062a05280526052853265328591a291a971a0716031824032402130b29882b64296b98686956395a19561959865b265926392534253215365328591a971405150313210b5986397a09754964296b986869564956395a195a9757593719370939853215385438143653285915391439198318231903121303210 box18909_11_gram10_run0_eq (run_from_eq row18909Orientation.signs 32 10 0xa0b8b098a8b698b6a895a695b9659865b065b5838653b562b362b062a05280526052853265328591a291a971a0716031824032402130b29882b64296b98686956395a19561959865b26592639253425321536532 box18909_11_gram10_run32_eq (box18909_11_gram10_run64_eq))

def box18909_11_gram10 : Tree 12 := .close 74 0xa0b8b098a8b698b6a895a695b9659865b065b5838653b562b362b062a05280526052853265328591a291a971a0716031824032402130b29882b64296b98686956395a19561959865b265926392534253215365328591a971405150313210b5986397a09754964296b986869564956395a195a9757593719370939853215385438143653285915391439198318231903121303210
private theorem box18909_11_gram10_checked : box18909_11_gram10.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram9_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram10_run (by decide +kernel)

private def box18909_11_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram9_right.bind (run row18909Orientation.signs 32 0xa1956195986521538591a971a195986565328591a9714051213032105496a19598652153814365328591a971438021303210a1959865215365328591a9714051213032105496a1959865a9715031213032108695a195a97575937193215365328591539121303210))).map Grid.toRows)
private def box18909_11_gram11_run0 : Option (Grid 12) := box18909_11_gram11_run0Rows.map Grid.ofRows
private theorem box18909_11_gram11_run0_eq : (box18909_11_gram9_right.bind (run row18909Orientation.signs 32 0xa1956195986521538591a971a195986565328591a9714051213032105496a19598652153814365328591a971438021303210a1959865215365328591a9714051213032105496a1959865a9715031213032108695a195a97575937193215365328591539121303210)) = box18909_11_gram11_run0 := by decide +kernel

private def box18909_11_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram11_run0.bind (run row18909Orientation.signs 20 0xa1956195986521538591a971a195986565328591a9714051213032105496a1959865215381436532))).map Grid.toRows)
private def box18909_11_gram11_run32 : Option (Grid 12) := box18909_11_gram11_run32Rows.map Grid.ofRows
private theorem box18909_11_gram11_run32_eq : (box18909_11_gram11_run0.bind (run row18909Orientation.signs 20 0xa1956195986521538591a971a195986565328591a9714051213032105496a1959865215381436532)) = box18909_11_gram11_run32 := by decide +kernel

private theorem box18909_11_gram11_run : box18909_11_gram9_right.bind (run row18909Orientation.signs 52 0xa1956195986521538591a971a195986565328591a9714051213032105496a19598652153814365328591a971438021303210a1959865215365328591a9714051213032105496a1959865a9715031213032108695a195a97575937193215365328591539121303210) = box18909_11_gram11_run32 :=
  run_from_eq row18909Orientation.signs 32 20 0xa1956195986521538591a971a195986565328591a9714051213032105496a19598652153814365328591a971438021303210a1959865215365328591a9714051213032105496a1959865a9715031213032108695a195a97575937193215365328591539121303210 box18909_11_gram11_run0_eq (box18909_11_gram11_run32_eq)

private def box18909_11_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram11_run32 0 0 1 9 (36736104484183) false).map Grid.toRows)
private def box18909_11_gram11_left : Option (Grid 12) := box18909_11_gram11_leftRows.map Grid.ofRows
private theorem box18909_11_gram11_left_eq : splitChild? row18909Orientation.signs box18909_11_gram11_run32 0 0 1 9 (36736104484183) false = box18909_11_gram11_left := by decide +kernel

private def box18909_11_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram11_run32 0 0 1 9 (36736104484183) true).map Grid.toRows)
private def box18909_11_gram11_right : Option (Grid 12) := box18909_11_gram11_rightRows.map Grid.ofRows
private theorem box18909_11_gram11_right_eq : splitChild? row18909Orientation.signs box18909_11_gram11_run32 0 0 1 9 (36736104484183) true = box18909_11_gram11_right := by decide +kernel

private def box18909_11_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram11_left.bind (run row18909Orientation.signs 21 0x816386baa6b8a8b68695639598658594619481436532a891a6918591549153914391a971984143803210))).map Grid.toRows)
private def box18909_11_gram12_run0 : Option (Grid 12) := box18909_11_gram12_run0Rows.map Grid.ofRows
private theorem box18909_11_gram12_run0_eq : (box18909_11_gram11_left.bind (run row18909Orientation.signs 21 0x816386baa6b8a8b68695639598658594619481436532a891a6918591549153914391a971984143803210)) = box18909_11_gram12_run0 := by decide +kernel

private theorem box18909_11_gram12_run : box18909_11_gram11_left.bind (run row18909Orientation.signs 21 0x816386baa6b8a8b68695639598658594619481436532a891a6918591549153914391a971984143803210) = box18909_11_gram12_run0 :=
  box18909_11_gram12_run0_eq

def box18909_11_gram12 : Tree 12 := .close 21 0x816386baa6b8a8b68695639598658594619481436532a891a6918591549153914391a971984143803210
private theorem box18909_11_gram12_checked : box18909_11_gram12.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram11_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram12_run (by decide +kernel)

private def box18909_11_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram11_right.bind (run row18909Orientation.signs 6 0x219692656594619492535491))).map Grid.toRows)
private def box18909_11_gram13_run0 : Option (Grid 12) := box18909_11_gram13_run0Rows.map Grid.ofRows
private theorem box18909_11_gram13_run0_eq : (box18909_11_gram11_right.bind (run row18909Orientation.signs 6 0x219692656594619492535491)) = box18909_11_gram13_run0 := by decide +kernel

private theorem box18909_11_gram13_run : box18909_11_gram11_right.bind (run row18909Orientation.signs 6 0x219692656594619492535491) = box18909_11_gram13_run0 :=
  box18909_11_gram13_run0_eq

def box18909_11_gram13 : Tree 12 := .close 6 0x219692656594619492535491
private theorem box18909_11_gram13_checked : box18909_11_gram13.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram11_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram13_run (by decide +kernel)

def box18909_11_gram11 : Tree 12 := .split 52 0xa1956195986521538591a971a195986565328591a9714051213032105496a19598652153814365328591a971438021303210a1959865215365328591a9714051213032105496a1959865a9715031213032108695a195a97575937193215365328591539121303210 1 9 (36736104484183) box18909_11_gram12 box18909_11_gram13
private theorem box18909_11_gram11_checked : box18909_11_gram11.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram9_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram11_run box18909_11_gram11_left_eq box18909_11_gram11_right_eq box18909_11_gram12_checked box18909_11_gram13_checked

def box18909_11_gram9 : Tree 12 := .split 12 0x814398536453215365328591905185416395759154915391 3 9 (-120068561364453) box18909_11_gram10 box18909_11_gram11
private theorem box18909_11_gram9_checked : box18909_11_gram9.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram8_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram9_run box18909_11_gram9_left_eq box18909_11_gram9_right_eq box18909_11_gram10_checked box18909_11_gram11_checked

private def box18909_11_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram8_right.bind (run row18909Orientation.signs 14 0xa195a971a195a971a195a9718541a1958143a971a195a971a1955491))).map Grid.toRows)
private def box18909_11_gram14_run0 : Option (Grid 12) := box18909_11_gram14_run0Rows.map Grid.ofRows
private theorem box18909_11_gram14_run0_eq : (box18909_11_gram8_right.bind (run row18909Orientation.signs 14 0xa195a971a195a971a195a9718541a1958143a971a195a971a1955491)) = box18909_11_gram14_run0 := by decide +kernel

private theorem box18909_11_gram14_run : box18909_11_gram8_right.bind (run row18909Orientation.signs 14 0xa195a971a195a971a195a9718541a1958143a971a195a971a1955491) = box18909_11_gram14_run0 :=
  box18909_11_gram14_run0_eq

private def box18909_11_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram14_run0 0 0 3 9 (-120068561364453) false).map Grid.toRows)
private def box18909_11_gram14_left : Option (Grid 12) := box18909_11_gram14_leftRows.map Grid.ofRows
private theorem box18909_11_gram14_left_eq : splitChild? row18909Orientation.signs box18909_11_gram14_run0 0 0 3 9 (-120068561364453) false = box18909_11_gram14_left := by decide +kernel

private def box18909_11_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram14_run0 0 0 3 9 (-120068561364453) true).map Grid.toRows)
private def box18909_11_gram14_right : Option (Grid 12) := box18909_11_gram14_rightRows.map Grid.ofRows
private theorem box18909_11_gram14_right_eq : splitChild? row18909Orientation.signs box18909_11_gram14_run0 0 0 3 9 (-120068561364453) true = box18909_11_gram14_right := by decide +kernel

private def box18909_11_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram14_left.bind (run row18909Orientation.signs 32 0xa1b6b19661956184b193b183b3626532b9a1b291324086baa6b8b3a8b198a8b64296b98692a586956495b1839263b16398534253b3626532a891a6918591a97140518541321086baa6b8b3a85397a8b6549686956395a1956195b26598532153653275a1a891a6918591a9718541213032105397549642966395a1956195985364532153653275a18591a971a25121303210a397639753976395a19571932153814375a153914391a9719831))).map Grid.toRows)
private def box18909_11_gram15_run0 : Option (Grid 12) := box18909_11_gram15_run0Rows.map Grid.ofRows
private theorem box18909_11_gram15_run0_eq : (box18909_11_gram14_left.bind (run row18909Orientation.signs 32 0xa1b6b19661956184b193b183b3626532b9a1b291324086baa6b8b3a8b198a8b64296b98692a586956495b1839263b16398534253b3626532a891a6918591a97140518541321086baa6b8b3a85397a8b6549686956395a1956195b26598532153653275a1a891a6918591a9718541213032105397549642966395a1956195985364532153653275a18591a971a25121303210a397639753976395a19571932153814375a153914391a9719831)) = box18909_11_gram15_run0 := by decide +kernel

private def box18909_11_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram15_run0.bind (run row18909Orientation.signs 32 0xa1b6b19661956184b193b183b3626532b9a1b291324086baa6b8b3a8b198a8b64296b98692a586956495b1839263b16398534253b3626532a891a6918591a97140518541321086baa6b8b3a85397a8b6549686956395a1956195b26598532153653275a1a891a6918591a971))).map Grid.toRows)
private def box18909_11_gram15_run32 : Option (Grid 12) := box18909_11_gram15_run32Rows.map Grid.ofRows
private theorem box18909_11_gram15_run32_eq : (box18909_11_gram15_run0.bind (run row18909Orientation.signs 32 0xa1b6b19661956184b193b183b3626532b9a1b291324086baa6b8b3a8b198a8b64296b98692a586956495b1839263b16398534253b3626532a891a6918591a97140518541321086baa6b8b3a85397a8b6549686956395a1956195b26598532153653275a1a891a6918591a971)) = box18909_11_gram15_run32 := by decide +kernel

private def box18909_11_gram15_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram15_run32.bind (run row18909Orientation.signs 22 0xa1b6b19661956184b193b183b3626532b9a1b291324086baa6b8b3a8b198a8b64296b98692a586956495b183))).map Grid.toRows)
private def box18909_11_gram15_run64 : Option (Grid 12) := box18909_11_gram15_run64Rows.map Grid.ofRows
private theorem box18909_11_gram15_run64_eq : (box18909_11_gram15_run32.bind (run row18909Orientation.signs 22 0xa1b6b19661956184b193b183b3626532b9a1b291324086baa6b8b3a8b198a8b64296b98692a586956495b183)) = box18909_11_gram15_run64 := by decide +kernel

private theorem box18909_11_gram15_run : box18909_11_gram14_left.bind (run row18909Orientation.signs 86 0xa1b6b19661956184b193b183b3626532b9a1b291324086baa6b8b3a8b198a8b64296b98692a586956495b1839263b16398534253b3626532a891a6918591a97140518541321086baa6b8b3a85397a8b6549686956395a1956195b26598532153653275a1a891a6918591a9718541213032105397549642966395a1956195985364532153653275a18591a971a25121303210a397639753976395a19571932153814375a153914391a9719831) = box18909_11_gram15_run64 :=
  run_from_eq row18909Orientation.signs 32 54 0xa1b6b19661956184b193b183b3626532b9a1b291324086baa6b8b3a8b198a8b64296b98692a586956495b1839263b16398534253b3626532a891a6918591a97140518541321086baa6b8b3a85397a8b6549686956395a1956195b26598532153653275a1a891a6918591a9718541213032105397549642966395a1956195985364532153653275a18591a971a25121303210a397639753976395a19571932153814375a153914391a9719831 box18909_11_gram15_run0_eq (run_from_eq row18909Orientation.signs 32 22 0xa1b6b19661956184b193b183b3626532b9a1b291324086baa6b8b3a8b198a8b64296b98692a586956495b1839263b16398534253b3626532a891a6918591a97140518541321086baa6b8b3a85397a8b6549686956395a1956195b26598532153653275a1a891a6918591a971 box18909_11_gram15_run32_eq (box18909_11_gram15_run64_eq))

def box18909_11_gram15 : Tree 12 := .close 86 0xa1b6b19661956184b193b183b3626532b9a1b291324086baa6b8b3a8b198a8b64296b98692a586956495b1839263b16398534253b3626532a891a6918591a97140518541321086baa6b8b3a85397a8b6549686956395a1956195b26598532153653275a1a891a6918591a9718541213032105397549642966395a1956195985364532153653275a18591a971a25121303210a397639753976395a19571932153814375a153914391a9719831
private theorem box18909_11_gram15_checked : box18909_11_gram15.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram14_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram15_run (by decide +kernel)

private def box18909_11_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram14_right.bind (run row18909Orientation.signs 8 0xa19561956532a971a195a97163957193))).map Grid.toRows)
private def box18909_11_gram16_run0 : Option (Grid 12) := box18909_11_gram16_run0Rows.map Grid.ofRows
private theorem box18909_11_gram16_run0_eq : (box18909_11_gram14_right.bind (run row18909Orientation.signs 8 0xa19561956532a971a195a97163957193)) = box18909_11_gram16_run0 := by decide +kernel

private theorem box18909_11_gram16_run : box18909_11_gram14_right.bind (run row18909Orientation.signs 8 0xa19561956532a971a195a97163957193) = box18909_11_gram16_run0 :=
  box18909_11_gram16_run0_eq

private def box18909_11_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram16_run0 0 0 1 9 (36736104484183) false).map Grid.toRows)
private def box18909_11_gram16_left : Option (Grid 12) := box18909_11_gram16_leftRows.map Grid.ofRows
private theorem box18909_11_gram16_left_eq : splitChild? row18909Orientation.signs box18909_11_gram16_run0 0 0 1 9 (36736104484183) false = box18909_11_gram16_left := by decide +kernel

private def box18909_11_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18909Orientation.signs box18909_11_gram16_run0 0 0 1 9 (36736104484183) true).map Grid.toRows)
private def box18909_11_gram16_right : Option (Grid 12) := box18909_11_gram16_rightRows.map Grid.ofRows
private theorem box18909_11_gram16_right_eq : splitChild? row18909Orientation.signs box18909_11_gram16_run0 0 0 1 9 (36736104484183) true = box18909_11_gram16_right := by decide +kernel

private def box18909_11_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram16_left.bind (run row18909Orientation.signs 29 0x91a8a8b6a8958695a19598656532a691a97198418541321086baa8b68695a19561947193215385438143a891a691549153914391a97198419831))).map Grid.toRows)
private def box18909_11_gram17_run0 : Option (Grid 12) := box18909_11_gram17_run0Rows.map Grid.ofRows
private theorem box18909_11_gram17_run0_eq : (box18909_11_gram16_left.bind (run row18909Orientation.signs 29 0x91a8a8b6a8958695a19598656532a691a97198418541321086baa8b68695a19561947193215385438143a891a691549153914391a97198419831)) = box18909_11_gram17_run0 := by decide +kernel

private theorem box18909_11_gram17_run : box18909_11_gram16_left.bind (run row18909Orientation.signs 29 0x91a8a8b6a8958695a19598656532a691a97198418541321086baa8b68695a19561947193215385438143a891a691549153914391a97198419831) = box18909_11_gram17_run0 :=
  box18909_11_gram17_run0_eq

def box18909_11_gram17 : Tree 12 := .close 29 0x91a8a8b6a8958695a19598656532a691a97198418541321086baa8b68695a19561947193215385438143a891a691549153914391a97198419831
private theorem box18909_11_gram17_checked : box18909_11_gram17.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram16_left = true :=
  Tree.checkToFrom_close_eq box18909_11_gram17_run (by decide +kernel)

private def box18909_11_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram16_right.bind (run row18909Orientation.signs 7 0x3120219692a5619464535491a251))).map Grid.toRows)
private def box18909_11_gram18_run0 : Option (Grid 12) := box18909_11_gram18_run0Rows.map Grid.ofRows
private theorem box18909_11_gram18_run0_eq : (box18909_11_gram16_right.bind (run row18909Orientation.signs 7 0x3120219692a5619464535491a251)) = box18909_11_gram18_run0 := by decide +kernel

private theorem box18909_11_gram18_run : box18909_11_gram16_right.bind (run row18909Orientation.signs 7 0x3120219692a5619464535491a251) = box18909_11_gram18_run0 :=
  box18909_11_gram18_run0_eq

def box18909_11_gram18 : Tree 12 := .close 7 0x3120219692a5619464535491a251
private theorem box18909_11_gram18_checked : box18909_11_gram18.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram16_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram18_run (by decide +kernel)

def box18909_11_gram16 : Tree 12 := .split 8 0xa19561956532a971a195a97163957193 1 9 (36736104484183) box18909_11_gram17 box18909_11_gram18
private theorem box18909_11_gram16_checked : box18909_11_gram16.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram14_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram16_run box18909_11_gram16_left_eq box18909_11_gram16_right_eq box18909_11_gram17_checked box18909_11_gram18_checked

def box18909_11_gram14 : Tree 12 := .split 14 0xa195a971a195a971a195a9718541a1958143a971a195a971a1955491 3 9 (-120068561364453) box18909_11_gram15 box18909_11_gram16
private theorem box18909_11_gram14_checked : box18909_11_gram14.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram8_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram14_run box18909_11_gram14_left_eq box18909_11_gram14_right_eq box18909_11_gram15_checked box18909_11_gram16_checked

def box18909_11_gram8 : Tree 12 := .split 7 0x6152653263906194439190519831 5 9 (45425778507057) box18909_11_gram9 box18909_11_gram14
private theorem box18909_11_gram8_checked : box18909_11_gram8.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram7_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram8_run box18909_11_gram8_left_eq box18909_11_gram8_right_eq box18909_11_gram9_checked box18909_11_gram14_checked

private def box18909_11_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram7_right.bind (run row18909Orientation.signs 22 0x6352659163913210219663956195619464539253615265329351435163903210215354915391439190519031))).map Grid.toRows)
private def box18909_11_gram19_run0 : Option (Grid 12) := box18909_11_gram19_run0Rows.map Grid.ofRows
private theorem box18909_11_gram19_run0_eq : (box18909_11_gram7_right.bind (run row18909Orientation.signs 22 0x6352659163913210219663956195619464539253615265329351435163903210215354915391439190519031)) = box18909_11_gram19_run0 := by decide +kernel

private theorem box18909_11_gram19_run : box18909_11_gram7_right.bind (run row18909Orientation.signs 22 0x6352659163913210219663956195619464539253615265329351435163903210215354915391439190519031) = box18909_11_gram19_run0 :=
  box18909_11_gram19_run0_eq

def box18909_11_gram19 : Tree 12 := .close 22 0x6352659163913210219663956195619464539253615265329351435163903210215354915391439190519031
private theorem box18909_11_gram19_checked : box18909_11_gram19.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram7_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram19_run (by decide +kernel)

def box18909_11_gram7 : Tree 12 := .split 0 0x0 1 9 (47976238563269) box18909_11_gram8 box18909_11_gram19
private theorem box18909_11_gram7_checked : box18909_11_gram7.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram5_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram7_run box18909_11_gram7_left_eq box18909_11_gram7_right_eq box18909_11_gram8_checked box18909_11_gram19_checked

def box18909_11_gram5 : Tree 12 := .split 0 0x0 3 9 (-138983079556324) box18909_11_gram6 box18909_11_gram7
private theorem box18909_11_gram5_checked : box18909_11_gram5.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram3_right = true :=
  Tree.checkToFrom_split_eq box18909_11_gram5_run box18909_11_gram5_left_eq box18909_11_gram5_right_eq box18909_11_gram6_checked box18909_11_gram7_checked

def box18909_11_gram3 : Tree 12 := .split 0 0x0 5 9 (24003414473609) box18909_11_gram4 box18909_11_gram5
private theorem box18909_11_gram3_checked : box18909_11_gram3.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram2_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram3_run box18909_11_gram3_left_eq box18909_11_gram3_right_eq box18909_11_gram4_checked box18909_11_gram5_checked

private def box18909_11_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18909_11_gram2_right.bind (run row18909Orientation.signs 1 0x9531))).map Grid.toRows)
private def box18909_11_gram20_run0 : Option (Grid 12) := box18909_11_gram20_run0Rows.map Grid.ofRows
private theorem box18909_11_gram20_run0_eq : (box18909_11_gram2_right.bind (run row18909Orientation.signs 1 0x9531)) = box18909_11_gram20_run0 := by decide +kernel

private theorem box18909_11_gram20_run : box18909_11_gram2_right.bind (run row18909Orientation.signs 1 0x9531) = box18909_11_gram20_run0 :=
  box18909_11_gram20_run0_eq

def box18909_11_gram20 : Tree 12 := .close 1 0x9531
private theorem box18909_11_gram20_checked : box18909_11_gram20.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram2_right = true :=
  Tree.checkToFrom_close_eq box18909_11_gram20_run (by decide +kernel)

def box18909_11_gram2 : Tree 12 := .split 2 0x63979531 1 9 (70456506721441) box18909_11_gram3 box18909_11_gram20
theorem box18909_11_gram2_checked : box18909_11_gram2.checkToFrom row18909Orientation.signs (fun _ => false) box18909_11_gram1_left = true :=
  Tree.checkToFrom_split_eq box18909_11_gram2_run box18909_11_gram2_left_eq box18909_11_gram2_right_eq box18909_11_gram3_checked box18909_11_gram20_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
