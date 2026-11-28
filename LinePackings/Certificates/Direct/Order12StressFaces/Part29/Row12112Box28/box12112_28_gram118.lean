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
private theorem box12112_28_gram118_run : box12112_28_gram117_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram117_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram117_left

private def box12112_28_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram117_left 0 0 2 3 (41018641933202) false).map Grid.toRows)
private def box12112_28_gram118_left : Option (Grid 12) := box12112_28_gram118_leftRows.map Grid.ofRows
private theorem box12112_28_gram118_left_eq : splitChild? row12112Orientation.signs box12112_28_gram117_left 0 0 2 3 (41018641933202) false = box12112_28_gram118_left := by decide +kernel

private def box12112_28_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram117_left 0 0 2 3 (41018641933202) true).map Grid.toRows)
private def box12112_28_gram118_right : Option (Grid 12) := box12112_28_gram118_rightRows.map Grid.ofRows
private theorem box12112_28_gram118_right_eq : splitChild? row12112Orientation.signs box12112_28_gram117_left 0 0 2 3 (41018641933202) true = box12112_28_gram118_right := by decide +kernel

private theorem box12112_28_gram119_run : box12112_28_gram118_left.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram118_left :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram118_left

private def box12112_28_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram118_left 0 0 3 6 (-37853415446960) false).map Grid.toRows)
private def box12112_28_gram119_left : Option (Grid 12) := box12112_28_gram119_leftRows.map Grid.ofRows
private theorem box12112_28_gram119_left_eq : splitChild? row12112Orientation.signs box12112_28_gram118_left 0 0 3 6 (-37853415446960) false = box12112_28_gram119_left := by decide +kernel

private def box12112_28_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram118_left 0 0 3 6 (-37853415446960) true).map Grid.toRows)
private def box12112_28_gram119_right : Option (Grid 12) := box12112_28_gram119_rightRows.map Grid.ofRows
private theorem box12112_28_gram119_right_eq : splitChild? row12112Orientation.signs box12112_28_gram118_left 0 0 3 6 (-37853415446960) true = box12112_28_gram119_right := by decide +kernel

private def box12112_28_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram119_left.bind (run row12112Orientation.signs 5 0xb1658673726365326132))).map Grid.toRows)
private def box12112_28_gram120_run0 : Option (Grid 12) := box12112_28_gram120_run0Rows.map Grid.ofRows
private theorem box12112_28_gram120_run0_eq : (box12112_28_gram119_left.bind (run row12112Orientation.signs 5 0xb1658673726365326132)) = box12112_28_gram120_run0 := by decide +kernel

private theorem box12112_28_gram120_run : box12112_28_gram119_left.bind (run row12112Orientation.signs 5 0xb1658673726365326132) = box12112_28_gram120_run0 :=
  box12112_28_gram120_run0_eq

private def box12112_28_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram120_run0 0 0 2 8 (-149968445074544) false).map Grid.toRows)
private def box12112_28_gram120_left : Option (Grid 12) := box12112_28_gram120_leftRows.map Grid.ofRows
private theorem box12112_28_gram120_left_eq : splitChild? row12112Orientation.signs box12112_28_gram120_run0 0 0 2 8 (-149968445074544) false = box12112_28_gram120_left := by decide +kernel

private def box12112_28_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram120_run0 0 0 2 8 (-149968445074544) true).map Grid.toRows)
private def box12112_28_gram120_right : Option (Grid 12) := box12112_28_gram120_rightRows.map Grid.ofRows
private theorem box12112_28_gram120_right_eq : splitChild? row12112Orientation.signs box12112_28_gram120_run0 0 0 2 8 (-149968445074544) true = box12112_28_gram120_right := by decide +kernel

private def box12112_28_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram120_left.bind (run row12112Orientation.signs 4 0x9172928672838632))).map Grid.toRows)
private def box12112_28_gram121_run0 : Option (Grid 12) := box12112_28_gram121_run0Rows.map Grid.ofRows
private theorem box12112_28_gram121_run0_eq : (box12112_28_gram120_left.bind (run row12112Orientation.signs 4 0x9172928672838632)) = box12112_28_gram121_run0 := by decide +kernel

private theorem box12112_28_gram121_run : box12112_28_gram120_left.bind (run row12112Orientation.signs 4 0x9172928672838632) = box12112_28_gram121_run0 :=
  box12112_28_gram121_run0_eq

private def box12112_28_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram121_run0 0 0 2 3 (34898502095956) false).map Grid.toRows)
private def box12112_28_gram121_left : Option (Grid 12) := box12112_28_gram121_leftRows.map Grid.ofRows
private theorem box12112_28_gram121_left_eq : splitChild? row12112Orientation.signs box12112_28_gram121_run0 0 0 2 3 (34898502095956) false = box12112_28_gram121_left := by decide +kernel

private def box12112_28_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram121_run0 0 0 2 3 (34898502095956) true).map Grid.toRows)
private def box12112_28_gram121_right : Option (Grid 12) := box12112_28_gram121_rightRows.map Grid.ofRows
private theorem box12112_28_gram121_right_eq : splitChild? row12112Orientation.signs box12112_28_gram121_run0 0 0 2 3 (34898502095956) true = box12112_28_gram121_right := by decide +kernel

private def box12112_28_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram121_left.bind (run row12112Orientation.signs 7 0xa194917676837283713261322130))).map Grid.toRows)
private def box12112_28_gram122_run0 : Option (Grid 12) := box12112_28_gram122_run0Rows.map Grid.ofRows
private theorem box12112_28_gram122_run0_eq : (box12112_28_gram121_left.bind (run row12112Orientation.signs 7 0xa194917676837283713261322130)) = box12112_28_gram122_run0 := by decide +kernel

private theorem box12112_28_gram122_run : box12112_28_gram121_left.bind (run row12112Orientation.signs 7 0xa194917676837283713261322130) = box12112_28_gram122_run0 :=
  box12112_28_gram122_run0_eq

private def box12112_28_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram122_run0 0 0 3 6 (-43734323047817) false).map Grid.toRows)
private def box12112_28_gram122_left : Option (Grid 12) := box12112_28_gram122_leftRows.map Grid.ofRows
private theorem box12112_28_gram122_left_eq : splitChild? row12112Orientation.signs box12112_28_gram122_run0 0 0 3 6 (-43734323047817) false = box12112_28_gram122_left := by decide +kernel

private def box12112_28_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram122_run0 0 0 3 6 (-43734323047817) true).map Grid.toRows)
private def box12112_28_gram122_right : Option (Grid 12) := box12112_28_gram122_rightRows.map Grid.ofRows
private theorem box12112_28_gram122_right_eq : splitChild? row12112Orientation.signs box12112_28_gram122_run0 0 0 3 6 (-43734323047817) true = box12112_28_gram122_right := by decide +kernel

private def box12112_28_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram122_left.bind (run row12112Orientation.signs 22 0x9721729821979176978376839263936592659563653253969582928686939365958292719286867386326532))).map Grid.toRows)
private def box12112_28_gram123_run0 : Option (Grid 12) := box12112_28_gram123_run0Rows.map Grid.ofRows
private theorem box12112_28_gram123_run0_eq : (box12112_28_gram122_left.bind (run row12112Orientation.signs 22 0x9721729821979176978376839263936592659563653253969582928686939365958292719286867386326532)) = box12112_28_gram123_run0 := by decide +kernel

private theorem box12112_28_gram123_run : box12112_28_gram122_left.bind (run row12112Orientation.signs 22 0x9721729821979176978376839263936592659563653253969582928686939365958292719286867386326532) = box12112_28_gram123_run0 :=
  box12112_28_gram123_run0_eq

def box12112_28_gram123 : Tree 12 := .close 22 0x9721729821979176978376839263936592659563653253969582928686939365958292719286867386326532
private theorem box12112_28_gram123_checked : box12112_28_gram123.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram122_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram123_run (by decide +kernel)

private def box12112_28_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram122_right.bind (run row12112Orientation.signs 12 0x619797839365958292719286917676838673653261326032))).map Grid.toRows)
private def box12112_28_gram124_run0 : Option (Grid 12) := box12112_28_gram124_run0Rows.map Grid.ofRows
private theorem box12112_28_gram124_run0_eq : (box12112_28_gram122_right.bind (run row12112Orientation.signs 12 0x619797839365958292719286917676838673653261326032)) = box12112_28_gram124_run0 := by decide +kernel

private theorem box12112_28_gram124_run : box12112_28_gram122_right.bind (run row12112Orientation.signs 12 0x619797839365958292719286917676838673653261326032) = box12112_28_gram124_run0 :=
  box12112_28_gram124_run0_eq

private def box12112_28_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram124_run0 0 0 2 8 (-155136263749656) false).map Grid.toRows)
private def box12112_28_gram124_left : Option (Grid 12) := box12112_28_gram124_leftRows.map Grid.ofRows
private theorem box12112_28_gram124_left_eq : splitChild? row12112Orientation.signs box12112_28_gram124_run0 0 0 2 8 (-155136263749656) false = box12112_28_gram124_left := by decide +kernel

private def box12112_28_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram124_run0 0 0 2 8 (-155136263749656) true).map Grid.toRows)
private def box12112_28_gram124_right : Option (Grid 12) := box12112_28_gram124_rightRows.map Grid.ofRows
private theorem box12112_28_gram124_right_eq : splitChild? row12112Orientation.signs box12112_28_gram124_run0 0 0 2 8 (-155136263749656) true = box12112_28_gram124_right := by decide +kernel

private def box12112_28_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram124_left.bind (run row12112Orientation.signs 32 0xa352a342a2414231432143984298a1b72197b1a4a194a9649783b4839263b1639163a653a253b372a372a172b8629362a632b1327132649164819271a361a341a721849043987298a3b761972197b376b276a285a8759783b2639263916375929582b372a1729172936290627632713240819271907143616031a721729861972197917690659783b26392638163a6827132703284914391619792869176a285936576837283816395826582538286328032))).map Grid.toRows)
private def box12112_28_gram125_run0 : Option (Grid 12) := box12112_28_gram125_run0Rows.map Grid.ofRows
private theorem box12112_28_gram125_run0_eq : (box12112_28_gram124_left.bind (run row12112Orientation.signs 32 0xa352a342a2414231432143984298a1b72197b1a4a194a9649783b4839263b1639163a653a253b372a372a172b8629362a632b1327132649164819271a361a341a721849043987298a3b761972197b376b276a285a8759783b2639263916375929582b372a1729172936290627632713240819271907143616031a721729861972197917690659783b26392638163a6827132703284914391619792869176a285936576837283816395826582538286328032)) = box12112_28_gram125_run0 := by decide +kernel

private def box12112_28_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram125_run0.bind (run row12112Orientation.signs 32 0xa352a342a2414231432143984298a1b72197b1a4a194a9649783b4839263b1639163a653a253b372a372a172b8629362a632b1327132649164819271a361a341a721849043987298a3b761972197b376b276a285a8759783b2639263916375929582b372a172917293629062763271324081))).map Grid.toRows)
private def box12112_28_gram125_run32 : Option (Grid 12) := box12112_28_gram125_run32Rows.map Grid.ofRows
private theorem box12112_28_gram125_run32_eq : (box12112_28_gram125_run0.bind (run row12112Orientation.signs 32 0xa352a342a2414231432143984298a1b72197b1a4a194a9649783b4839263b1639163a653a253b372a372a172b8629362a632b1327132649164819271a361a341a721849043987298a3b761972197b376b276a285a8759783b2639263916375929582b372a172917293629062763271324081)) = box12112_28_gram125_run32 := by decide +kernel

private def box12112_28_gram125_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram125_run32.bind (run row12112Orientation.signs 25 0xa352a342a2414231432143984298a1b72197b1a4a194a9649783b4839263b1639163a653a253b372a372a172b8629362a632))).map Grid.toRows)
private def box12112_28_gram125_run64 : Option (Grid 12) := box12112_28_gram125_run64Rows.map Grid.ofRows
private theorem box12112_28_gram125_run64_eq : (box12112_28_gram125_run32.bind (run row12112Orientation.signs 25 0xa352a342a2414231432143984298a1b72197b1a4a194a9649783b4839263b1639163a653a253b372a372a172b8629362a632)) = box12112_28_gram125_run64 := by decide +kernel

private theorem box12112_28_gram125_run : box12112_28_gram124_left.bind (run row12112Orientation.signs 89 0xa352a342a2414231432143984298a1b72197b1a4a194a9649783b4839263b1639163a653a253b372a372a172b8629362a632b1327132649164819271a361a341a721849043987298a3b761972197b376b276a285a8759783b2639263916375929582b372a1729172936290627632713240819271907143616031a721729861972197917690659783b26392638163a6827132703284914391619792869176a285936576837283816395826582538286328032) = box12112_28_gram125_run64 :=
  run_from_eq row12112Orientation.signs 32 57 0xa352a342a2414231432143984298a1b72197b1a4a194a9649783b4839263b1639163a653a253b372a372a172b8629362a632b1327132649164819271a361a341a721849043987298a3b761972197b376b276a285a8759783b2639263916375929582b372a1729172936290627632713240819271907143616031a721729861972197917690659783b26392638163a6827132703284914391619792869176a285936576837283816395826582538286328032 box12112_28_gram125_run0_eq (run_from_eq row12112Orientation.signs 32 25 0xa352a342a2414231432143984298a1b72197b1a4a194a9649783b4839263b1639163a653a253b372a372a172b8629362a632b1327132649164819271a361a341a721849043987298a3b761972197b376b276a285a8759783b2639263916375929582b372a172917293629062763271324081 box12112_28_gram125_run32_eq (box12112_28_gram125_run64_eq))

def box12112_28_gram125 : Tree 12 := .close 89 0xa352a342a2414231432143984298a1b72197b1a4a194a9649783b4839263b1639163a653a253b372a372a172b8629362a632b1327132649164819271a361a341a721849043987298a3b761972197b376b276a285a8759783b2639263916375929582b372a1729172936290627632713240819271907143616031a721729861972197917690659783b26392638163a6827132703284914391619792869176a285936576837283816395826582538286328032
private theorem box12112_28_gram125_checked : box12112_28_gram125.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram124_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram125_run (by decide +kernel)

private def box12112_28_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram124_right.bind (run row12112Orientation.signs 6 0x983232969263928692838632))).map Grid.toRows)
private def box12112_28_gram126_run0 : Option (Grid 12) := box12112_28_gram126_run0Rows.map Grid.ofRows
private theorem box12112_28_gram126_run0_eq : (box12112_28_gram124_right.bind (run row12112Orientation.signs 6 0x983232969263928692838632)) = box12112_28_gram126_run0 := by decide +kernel

private theorem box12112_28_gram126_run : box12112_28_gram124_right.bind (run row12112Orientation.signs 6 0x983232969263928692838632) = box12112_28_gram126_run0 :=
  box12112_28_gram126_run0_eq

def box12112_28_gram126 : Tree 12 := .close 6 0x983232969263928692838632
private theorem box12112_28_gram126_checked : box12112_28_gram126.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram124_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram126_run (by decide +kernel)

def box12112_28_gram124 : Tree 12 := .split 12 0x619797839365958292719286917676838673653261326032 2 8 (-155136263749656) box12112_28_gram125 box12112_28_gram126
private theorem box12112_28_gram124_checked : box12112_28_gram124.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram122_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram124_run box12112_28_gram124_left_eq box12112_28_gram124_right_eq box12112_28_gram125_checked box12112_28_gram126_checked

def box12112_28_gram122 : Tree 12 := .split 7 0xa194917676837283713261322130 3 6 (-43734323047817) box12112_28_gram123 box12112_28_gram124
private theorem box12112_28_gram122_checked : box12112_28_gram122.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram121_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram122_run box12112_28_gram122_left_eq box12112_28_gram122_right_eq box12112_28_gram123_checked box12112_28_gram124_checked

private def box12112_28_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram121_right.bind (run row12112Orientation.signs 10 0x6197719691769783768393628632613292712130))).map Grid.toRows)
private def box12112_28_gram127_run0 : Option (Grid 12) := box12112_28_gram127_run0Rows.map Grid.ofRows
private theorem box12112_28_gram127_run0_eq : (box12112_28_gram121_right.bind (run row12112Orientation.signs 10 0x6197719691769783768393628632613292712130)) = box12112_28_gram127_run0 := by decide +kernel

private theorem box12112_28_gram127_run : box12112_28_gram121_right.bind (run row12112Orientation.signs 10 0x6197719691769783768393628632613292712130) = box12112_28_gram127_run0 :=
  box12112_28_gram127_run0_eq

def box12112_28_gram127 : Tree 12 := .close 10 0x6197719691769783768393628632613292712130
private theorem box12112_28_gram127_checked : box12112_28_gram127.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram121_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram127_run (by decide +kernel)

def box12112_28_gram121 : Tree 12 := .split 4 0x9172928672838632 2 3 (34898502095956) box12112_28_gram122 box12112_28_gram127
private theorem box12112_28_gram121_checked : box12112_28_gram121.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram120_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram121_run box12112_28_gram121_left_eq box12112_28_gram121_right_eq box12112_28_gram122_checked box12112_28_gram127_checked

private def box12112_28_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram120_right.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_28_gram128_run0 : Option (Grid 12) := box12112_28_gram128_run0Rows.map Grid.ofRows
private theorem box12112_28_gram128_run0_eq : (box12112_28_gram120_right.bind (run row12112Orientation.signs 1 0x7283)) = box12112_28_gram128_run0 := by decide +kernel

private theorem box12112_28_gram128_run : box12112_28_gram120_right.bind (run row12112Orientation.signs 1 0x7283) = box12112_28_gram128_run0 :=
  box12112_28_gram128_run0_eq

private def box12112_28_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram128_run0 0 0 2 3 (34898502095956) false).map Grid.toRows)
private def box12112_28_gram128_left : Option (Grid 12) := box12112_28_gram128_leftRows.map Grid.ofRows
private theorem box12112_28_gram128_left_eq : splitChild? row12112Orientation.signs box12112_28_gram128_run0 0 0 2 3 (34898502095956) false = box12112_28_gram128_left := by decide +kernel

private def box12112_28_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram128_run0 0 0 2 3 (34898502095956) true).map Grid.toRows)
private def box12112_28_gram128_right : Option (Grid 12) := box12112_28_gram128_rightRows.map Grid.ofRows
private theorem box12112_28_gram128_right_eq : splitChild? row12112Orientation.signs box12112_28_gram128_run0 0 0 2 3 (34898502095956) true = box12112_28_gram128_right := by decide +kernel

private def box12112_28_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram128_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b832b53251bab1a5b263b372b532b132b263b372a194b263b372b263b3729172713251329286b27676837283816351635382863261322130))).map Grid.toRows)
private def box12112_28_gram129_run0 : Option (Grid 12) := box12112_28_gram129_run0Rows.map Grid.ofRows
private theorem box12112_28_gram129_run0_eq : (box12112_28_gram128_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b832b53251bab1a5b263b372b532b132b263b372a194b263b372b263b3729172713251329286b27676837283816351635382863261322130)) = box12112_28_gram129_run0 := by decide +kernel

private theorem box12112_28_gram129_run : box12112_28_gram128_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b832b53251bab1a5b263b372b532b132b263b372a194b263b372b263b3729172713251329286b27676837283816351635382863261322130) = box12112_28_gram129_run0 :=
  box12112_28_gram129_run0_eq

def box12112_28_gram129 : Tree 12 := .close 32 0x51baa1b8a8b5b1a5b832b53251bab1a5b263b372b532b132b263b372a194b263b372b263b3729172713251329286b27676837283816351635382863261322130
private theorem box12112_28_gram129_checked : box12112_28_gram129.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram128_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram129_run (by decide +kernel)

private def box12112_28_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram128_right.bind (run row12112Orientation.signs 10 0x8296926393629271928672839172863271322130))).map Grid.toRows)
private def box12112_28_gram130_run0 : Option (Grid 12) := box12112_28_gram130_run0Rows.map Grid.ofRows
private theorem box12112_28_gram130_run0_eq : (box12112_28_gram128_right.bind (run row12112Orientation.signs 10 0x8296926393629271928672839172863271322130)) = box12112_28_gram130_run0 := by decide +kernel

private theorem box12112_28_gram130_run : box12112_28_gram128_right.bind (run row12112Orientation.signs 10 0x8296926393629271928672839172863271322130) = box12112_28_gram130_run0 :=
  box12112_28_gram130_run0_eq

def box12112_28_gram130 : Tree 12 := .close 10 0x8296926393629271928672839172863271322130
private theorem box12112_28_gram130_checked : box12112_28_gram130.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram128_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram130_run (by decide +kernel)

def box12112_28_gram128 : Tree 12 := .split 1 0x7283 2 3 (34898502095956) box12112_28_gram129 box12112_28_gram130
private theorem box12112_28_gram128_checked : box12112_28_gram128.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram120_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram128_run box12112_28_gram128_left_eq box12112_28_gram128_right_eq box12112_28_gram129_checked box12112_28_gram130_checked

def box12112_28_gram120 : Tree 12 := .split 5 0xb1658673726365326132 2 8 (-149968445074544) box12112_28_gram121 box12112_28_gram128
private theorem box12112_28_gram120_checked : box12112_28_gram120.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram119_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram120_run box12112_28_gram120_left_eq box12112_28_gram120_right_eq box12112_28_gram121_checked box12112_28_gram128_checked

private def box12112_28_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram119_right.bind (run row12112Orientation.signs 2 0x65326132))).map Grid.toRows)
private def box12112_28_gram131_run0 : Option (Grid 12) := box12112_28_gram131_run0Rows.map Grid.ofRows
private theorem box12112_28_gram131_run0_eq : (box12112_28_gram119_right.bind (run row12112Orientation.signs 2 0x65326132)) = box12112_28_gram131_run0 := by decide +kernel

private theorem box12112_28_gram131_run : box12112_28_gram119_right.bind (run row12112Orientation.signs 2 0x65326132) = box12112_28_gram131_run0 :=
  box12112_28_gram131_run0_eq

private def box12112_28_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram131_run0 0 0 2 8 (-149968445074544) false).map Grid.toRows)
private def box12112_28_gram131_left : Option (Grid 12) := box12112_28_gram131_leftRows.map Grid.ofRows
private theorem box12112_28_gram131_left_eq : splitChild? row12112Orientation.signs box12112_28_gram131_run0 0 0 2 8 (-149968445074544) false = box12112_28_gram131_left := by decide +kernel

private def box12112_28_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram131_run0 0 0 2 8 (-149968445074544) true).map Grid.toRows)
private def box12112_28_gram131_right : Option (Grid 12) := box12112_28_gram131_rightRows.map Grid.ofRows
private theorem box12112_28_gram131_right_eq : splitChild? row12112Orientation.signs box12112_28_gram131_run0 0 0 2 8 (-149968445074544) true = box12112_28_gram131_right := by decide +kernel

private def box12112_28_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram131_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_28_gram132_run0 : Option (Grid 12) := box12112_28_gram132_run0Rows.map Grid.ofRows
private theorem box12112_28_gram132_run0_eq : (box12112_28_gram131_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_28_gram132_run0 := by decide +kernel

private theorem box12112_28_gram132_run : box12112_28_gram131_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_28_gram132_run0 :=
  box12112_28_gram132_run0_eq

private def box12112_28_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram132_run0 0 0 2 3 (34898502095956) false).map Grid.toRows)
private def box12112_28_gram132_left : Option (Grid 12) := box12112_28_gram132_leftRows.map Grid.ofRows
private theorem box12112_28_gram132_left_eq : splitChild? row12112Orientation.signs box12112_28_gram132_run0 0 0 2 3 (34898502095956) false = box12112_28_gram132_left := by decide +kernel

private def box12112_28_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram132_run0 0 0 2 3 (34898502095956) true).map Grid.toRows)
private def box12112_28_gram132_right : Option (Grid 12) := box12112_28_gram132_rightRows.map Grid.ofRows
private theorem box12112_28_gram132_right_eq : splitChild? row12112Orientation.signs box12112_28_gram132_run0 0 0 2 3 (34898502095956) true = box12112_28_gram132_right := by decide +kernel

private def box12112_28_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram132_left.bind (run row12112Orientation.signs 6 0x917271329286865265322130))).map Grid.toRows)
private def box12112_28_gram133_run0 : Option (Grid 12) := box12112_28_gram133_run0Rows.map Grid.ofRows
private theorem box12112_28_gram133_run0_eq : (box12112_28_gram132_left.bind (run row12112Orientation.signs 6 0x917271329286865265322130)) = box12112_28_gram133_run0 := by decide +kernel

private theorem box12112_28_gram133_run : box12112_28_gram132_left.bind (run row12112Orientation.signs 6 0x917271329286865265322130) = box12112_28_gram133_run0 :=
  box12112_28_gram133_run0_eq

private def box12112_28_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram133_run0 0 0 3 6 (-31972507846103) false).map Grid.toRows)
private def box12112_28_gram133_left : Option (Grid 12) := box12112_28_gram133_leftRows.map Grid.ofRows
private theorem box12112_28_gram133_left_eq : splitChild? row12112Orientation.signs box12112_28_gram133_run0 0 0 3 6 (-31972507846103) false = box12112_28_gram133_left := by decide +kernel

private def box12112_28_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram133_run0 0 0 3 6 (-31972507846103) true).map Grid.toRows)
private def box12112_28_gram133_right : Option (Grid 12) := box12112_28_gram133_rightRows.map Grid.ofRows
private theorem box12112_28_gram133_right_eq : splitChild? row12112Orientation.signs box12112_28_gram133_run0 0 0 3 6 (-31972507846103) true = box12112_28_gram133_right := by decide +kernel

private def box12112_28_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram133_left.bind (run row12112Orientation.signs 6 0x927192865062863261326032))).map Grid.toRows)
private def box12112_28_gram134_run0 : Option (Grid 12) := box12112_28_gram134_run0Rows.map Grid.ofRows
private theorem box12112_28_gram134_run0_eq : (box12112_28_gram133_left.bind (run row12112Orientation.signs 6 0x927192865062863261326032)) = box12112_28_gram134_run0 := by decide +kernel

private theorem box12112_28_gram134_run : box12112_28_gram133_left.bind (run row12112Orientation.signs 6 0x927192865062863261326032) = box12112_28_gram134_run0 :=
  box12112_28_gram134_run0_eq

private def box12112_28_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram134_run0 0 0 2 8 (-155136263749656) false).map Grid.toRows)
private def box12112_28_gram134_left : Option (Grid 12) := box12112_28_gram134_leftRows.map Grid.ofRows
private theorem box12112_28_gram134_left_eq : splitChild? row12112Orientation.signs box12112_28_gram134_run0 0 0 2 8 (-155136263749656) false = box12112_28_gram134_left := by decide +kernel

private def box12112_28_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram134_run0 0 0 2 8 (-155136263749656) true).map Grid.toRows)
private def box12112_28_gram134_right : Option (Grid 12) := box12112_28_gram134_rightRows.map Grid.ofRows
private theorem box12112_28_gram134_right_eq : splitChild? row12112Orientation.signs box12112_28_gram134_run0 0 0 2 8 (-155136263749656) true = box12112_28_gram134_right := by decide +kernel

private def box12112_28_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram134_left.bind (run row12112Orientation.signs 32 0x61a4a163a653a643a3724372a342a632a321432174baa1946194a96442632163a653a25364324271a721a321432174ba4398a3b7a1946194a98442632163a253a172b43264327132a3414231a721432184904398a3b793659065a1946194a984426321639582a172713264814081927190714361849043989365906561949783816321639582b37291726481408192718490428043106197936590659783b2638163958284914081927190719031403143986197936597838163958291726532713270328491927161979286b3769176a285936576837283816395825382508286328032))).map Grid.toRows)
private def box12112_28_gram135_run0 : Option (Grid 12) := box12112_28_gram135_run0Rows.map Grid.ofRows
private theorem box12112_28_gram135_run0_eq : (box12112_28_gram134_left.bind (run row12112Orientation.signs 32 0x61a4a163a653a643a3724372a342a632a321432174baa1946194a96442632163a653a25364324271a721a321432174ba4398a3b7a1946194a98442632163a253a172b43264327132a3414231a721432184904398a3b793659065a1946194a984426321639582a172713264814081927190714361849043989365906561949783816321639582b37291726481408192718490428043106197936590659783b2638163958284914081927190719031403143986197936597838163958291726532713270328491927161979286b3769176a285936576837283816395825382508286328032)) = box12112_28_gram135_run0 := by decide +kernel

private def box12112_28_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram135_run0.bind (run row12112Orientation.signs 32 0x61a4a163a653a643a3724372a342a632a321432174baa1946194a96442632163a653a25364324271a721a321432174ba4398a3b7a1946194a98442632163a253a172b43264327132a3414231a721432184904398a3b793659065a1946194a984426321639582a172713264814081927190714361849043989365906561949783816321639582b37291726481408192718490428043106197936590659783b26381639582))).map Grid.toRows)
private def box12112_28_gram135_run32 : Option (Grid 12) := box12112_28_gram135_run32Rows.map Grid.ofRows
private theorem box12112_28_gram135_run32_eq : (box12112_28_gram135_run0.bind (run row12112Orientation.signs 32 0x61a4a163a653a643a3724372a342a632a321432174baa1946194a96442632163a653a25364324271a721a321432174ba4398a3b7a1946194a98442632163a253a172b43264327132a3414231a721432184904398a3b793659065a1946194a984426321639582a172713264814081927190714361849043989365906561949783816321639582b37291726481408192718490428043106197936590659783b26381639582)) = box12112_28_gram135_run32 := by decide +kernel

private def box12112_28_gram135_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram135_run32.bind (run row12112Orientation.signs 32 0x61a4a163a653a643a3724372a342a632a321432174baa1946194a96442632163a653a25364324271a721a321432174ba4398a3b7a1946194a98442632163a253a172b43264327132a3414231a721432184904398a3b793659065a1946194a98442632163))).map Grid.toRows)
private def box12112_28_gram135_run64 : Option (Grid 12) := box12112_28_gram135_run64Rows.map Grid.ofRows
private theorem box12112_28_gram135_run64_eq : (box12112_28_gram135_run32.bind (run row12112Orientation.signs 32 0x61a4a163a653a643a3724372a342a632a321432174baa1946194a96442632163a653a25364324271a721a321432174ba4398a3b7a1946194a98442632163a253a172b43264327132a3414231a721432184904398a3b793659065a1946194a98442632163)) = box12112_28_gram135_run64 := by decide +kernel

private def box12112_28_gram135_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram135_run64.bind (run row12112Orientation.signs 18 0x61a4a163a653a643a3724372a342a632a321432174baa1946194a96442632163a653a253))).map Grid.toRows)
private def box12112_28_gram135_run96 : Option (Grid 12) := box12112_28_gram135_run96Rows.map Grid.ofRows
private theorem box12112_28_gram135_run96_eq : (box12112_28_gram135_run64.bind (run row12112Orientation.signs 18 0x61a4a163a653a643a3724372a342a632a321432174baa1946194a96442632163a653a253)) = box12112_28_gram135_run96 := by decide +kernel

private theorem box12112_28_gram135_run : box12112_28_gram134_left.bind (run row12112Orientation.signs 114 0x61a4a163a653a643a3724372a342a632a321432174baa1946194a96442632163a653a25364324271a721a321432174ba4398a3b7a1946194a98442632163a253a172b43264327132a3414231a721432184904398a3b793659065a1946194a984426321639582a172713264814081927190714361849043989365906561949783816321639582b37291726481408192718490428043106197936590659783b2638163958284914081927190719031403143986197936597838163958291726532713270328491927161979286b3769176a285936576837283816395825382508286328032) = box12112_28_gram135_run96 :=
  run_from_eq row12112Orientation.signs 32 82 0x61a4a163a653a643a3724372a342a632a321432174baa1946194a96442632163a653a25364324271a721a321432174ba4398a3b7a1946194a98442632163a253a172b43264327132a3414231a721432184904398a3b793659065a1946194a984426321639582a172713264814081927190714361849043989365906561949783816321639582b37291726481408192718490428043106197936590659783b2638163958284914081927190719031403143986197936597838163958291726532713270328491927161979286b3769176a285936576837283816395825382508286328032 box12112_28_gram135_run0_eq (run_from_eq row12112Orientation.signs 32 50 0x61a4a163a653a643a3724372a342a632a321432174baa1946194a96442632163a653a25364324271a721a321432174ba4398a3b7a1946194a98442632163a253a172b43264327132a3414231a721432184904398a3b793659065a1946194a984426321639582a172713264814081927190714361849043989365906561949783816321639582b37291726481408192718490428043106197936590659783b26381639582 box12112_28_gram135_run32_eq (run_from_eq row12112Orientation.signs 32 18 0x61a4a163a653a643a3724372a342a632a321432174baa1946194a96442632163a653a25364324271a721a321432174ba4398a3b7a1946194a98442632163a253a172b43264327132a3414231a721432184904398a3b793659065a1946194a98442632163 box12112_28_gram135_run64_eq (box12112_28_gram135_run96_eq)))

def box12112_28_gram135 : Tree 12 := .close 114 0x61a4a163a653a643a3724372a342a632a321432174baa1946194a96442632163a653a25364324271a721a321432174ba4398a3b7a1946194a98442632163a253a172b43264327132a3414231a721432184904398a3b793659065a1946194a984426321639582a172713264814081927190714361849043989365906561949783816321639582b37291726481408192718490428043106197936590659783b2638163958284914081927190719031403143986197936597838163958291726532713270328491927161979286b3769176a285936576837283816395825382508286328032
private theorem box12112_28_gram135_checked : box12112_28_gram135.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram134_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram135_run (by decide +kernel)

private def box12112_28_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram134_right.bind (run row12112Orientation.signs 24 0x51baa1b8a8b5b1a5b563b1635163b872b372b172a194b863b263b163b37291726532b276927676837283816353828632))).map Grid.toRows)
private def box12112_28_gram136_run0 : Option (Grid 12) := box12112_28_gram136_run0Rows.map Grid.ofRows
private theorem box12112_28_gram136_run0_eq : (box12112_28_gram134_right.bind (run row12112Orientation.signs 24 0x51baa1b8a8b5b1a5b563b1635163b872b372b172a194b863b263b163b37291726532b276927676837283816353828632)) = box12112_28_gram136_run0 := by decide +kernel

private theorem box12112_28_gram136_run : box12112_28_gram134_right.bind (run row12112Orientation.signs 24 0x51baa1b8a8b5b1a5b563b1635163b872b372b172a194b863b263b163b37291726532b276927676837283816353828632) = box12112_28_gram136_run0 :=
  box12112_28_gram136_run0_eq

def box12112_28_gram136 : Tree 12 := .close 24 0x51baa1b8a8b5b1a5b563b1635163b872b372b172a194b863b263b163b37291726532b276927676837283816353828632
private theorem box12112_28_gram136_checked : box12112_28_gram136.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram134_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram136_run (by decide +kernel)

def box12112_28_gram134 : Tree 12 := .split 6 0x927192865062863261326032 2 8 (-155136263749656) box12112_28_gram135 box12112_28_gram136
private theorem box12112_28_gram134_checked : box12112_28_gram134.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram133_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram134_run box12112_28_gram134_left_eq box12112_28_gram134_right_eq box12112_28_gram135_checked box12112_28_gram136_checked

private def box12112_28_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram133_right.bind (run row12112Orientation.signs 5 0x50628652653261326032))).map Grid.toRows)
private def box12112_28_gram137_run0 : Option (Grid 12) := box12112_28_gram137_run0Rows.map Grid.ofRows
private theorem box12112_28_gram137_run0_eq : (box12112_28_gram133_right.bind (run row12112Orientation.signs 5 0x50628652653261326032)) = box12112_28_gram137_run0 := by decide +kernel

private theorem box12112_28_gram137_run : box12112_28_gram133_right.bind (run row12112Orientation.signs 5 0x50628652653261326032) = box12112_28_gram137_run0 :=
  box12112_28_gram137_run0_eq

private def box12112_28_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram137_run0 0 0 2 8 (-155136263749656) false).map Grid.toRows)
private def box12112_28_gram137_left : Option (Grid 12) := box12112_28_gram137_leftRows.map Grid.ofRows
private theorem box12112_28_gram137_left_eq : splitChild? row12112Orientation.signs box12112_28_gram137_run0 0 0 2 8 (-155136263749656) false = box12112_28_gram137_left := by decide +kernel

private def box12112_28_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram137_run0 0 0 2 8 (-155136263749656) true).map Grid.toRows)
private def box12112_28_gram137_right : Option (Grid 12) := box12112_28_gram137_rightRows.map Grid.ofRows
private theorem box12112_28_gram137_right_eq : splitChild? row12112Orientation.signs box12112_28_gram137_run0 0 0 2 8 (-155136263749656) true = box12112_28_gram137_right := by decide +kernel

private def box12112_28_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram137_left.bind (run row12112Orientation.signs 32 0x21a551a4a16464a35463a263a1635163a653a643a3724372a342a63264324271a321432174ba6194a76442632163a653a25343727432643271324271a321432174ba4398a3b7a1946194a98442632163a253b372a172b432a3414231a721432184906480a1946194a9844263a25364814081a341432184904398a3b793659065a1946194a984b263426381639582b372648140819271907143618490431042104398619464814081849090659783b26381639582b37291724081927140314398619793659783b263816395828491927190716197936590659582a172917265327132703292719286b3769176a2857683728381635382508286328032))).map Grid.toRows)
private def box12112_28_gram138_run0 : Option (Grid 12) := box12112_28_gram138_run0Rows.map Grid.ofRows
private theorem box12112_28_gram138_run0_eq : (box12112_28_gram137_left.bind (run row12112Orientation.signs 32 0x21a551a4a16464a35463a263a1635163a653a643a3724372a342a63264324271a321432174ba6194a76442632163a653a25343727432643271324271a321432174ba4398a3b7a1946194a98442632163a253b372a172b432a3414231a721432184906480a1946194a9844263a25364814081a341432184904398a3b793659065a1946194a984b263426381639582b372648140819271907143618490431042104398619464814081849090659783b26381639582b37291724081927140314398619793659783b263816395828491927190716197936590659582a172917265327132703292719286b3769176a2857683728381635382508286328032)) = box12112_28_gram138_run0 := by decide +kernel

private def box12112_28_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram138_run0.bind (run row12112Orientation.signs 32 0x21a551a4a16464a35463a263a1635163a653a643a3724372a342a63264324271a321432174ba6194a76442632163a653a25343727432643271324271a321432174ba4398a3b7a1946194a98442632163a253b372a172b432a3414231a721432184906480a1946194a9844263a25364814081a341432184904398a3b793659065a1946194a984b263426381639582b372648140819271907143618490431042104398619464814081849090659783b26381639582b372917240819271))).map Grid.toRows)
private def box12112_28_gram138_run32 : Option (Grid 12) := box12112_28_gram138_run32Rows.map Grid.ofRows
private theorem box12112_28_gram138_run32_eq : (box12112_28_gram138_run0.bind (run row12112Orientation.signs 32 0x21a551a4a16464a35463a263a1635163a653a643a3724372a342a63264324271a321432174ba6194a76442632163a653a25343727432643271324271a321432174ba4398a3b7a1946194a98442632163a253b372a172b432a3414231a721432184906480a1946194a9844263a25364814081a341432184904398a3b793659065a1946194a984b263426381639582b372648140819271907143618490431042104398619464814081849090659783b26381639582b372917240819271)) = box12112_28_gram138_run32 := by decide +kernel

private def box12112_28_gram138_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram138_run32.bind (run row12112Orientation.signs 32 0x21a551a4a16464a35463a263a1635163a653a643a3724372a342a63264324271a321432174ba6194a76442632163a653a25343727432643271324271a321432174ba4398a3b7a1946194a98442632163a253b372a172b432a3414231a721432184906480a1946194a9844263a25364814081a341432184904398a3b7))).map Grid.toRows)
private def box12112_28_gram138_run64 : Option (Grid 12) := box12112_28_gram138_run64Rows.map Grid.ofRows
private theorem box12112_28_gram138_run64_eq : (box12112_28_gram138_run32.bind (run row12112Orientation.signs 32 0x21a551a4a16464a35463a263a1635163a653a643a3724372a342a63264324271a321432174ba6194a76442632163a653a25343727432643271324271a321432174ba4398a3b7a1946194a98442632163a253b372a172b432a3414231a721432184906480a1946194a9844263a25364814081a341432184904398a3b7)) = box12112_28_gram138_run64 := by decide +kernel

private def box12112_28_gram138_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram138_run64.bind (run row12112Orientation.signs 30 0x21a551a4a16464a35463a263a1635163a653a643a3724372a342a63264324271a321432174ba6194a76442632163a653a25343727432643271324271))).map Grid.toRows)
private def box12112_28_gram138_run96 : Option (Grid 12) := box12112_28_gram138_run96Rows.map Grid.ofRows
private theorem box12112_28_gram138_run96_eq : (box12112_28_gram138_run64.bind (run row12112Orientation.signs 30 0x21a551a4a16464a35463a263a1635163a653a643a3724372a342a63264324271a321432174ba6194a76442632163a653a25343727432643271324271)) = box12112_28_gram138_run96 := by decide +kernel

private theorem box12112_28_gram138_run : box12112_28_gram137_left.bind (run row12112Orientation.signs 126 0x21a551a4a16464a35463a263a1635163a653a643a3724372a342a63264324271a321432174ba6194a76442632163a653a25343727432643271324271a321432174ba4398a3b7a1946194a98442632163a253b372a172b432a3414231a721432184906480a1946194a9844263a25364814081a341432184904398a3b793659065a1946194a984b263426381639582b372648140819271907143618490431042104398619464814081849090659783b26381639582b37291724081927140314398619793659783b263816395828491927190716197936590659582a172917265327132703292719286b3769176a2857683728381635382508286328032) = box12112_28_gram138_run96 :=
  run_from_eq row12112Orientation.signs 32 94 0x21a551a4a16464a35463a263a1635163a653a643a3724372a342a63264324271a321432174ba6194a76442632163a653a25343727432643271324271a321432174ba4398a3b7a1946194a98442632163a253b372a172b432a3414231a721432184906480a1946194a9844263a25364814081a341432184904398a3b793659065a1946194a984b263426381639582b372648140819271907143618490431042104398619464814081849090659783b26381639582b37291724081927140314398619793659783b263816395828491927190716197936590659582a172917265327132703292719286b3769176a2857683728381635382508286328032 box12112_28_gram138_run0_eq (run_from_eq row12112Orientation.signs 32 62 0x21a551a4a16464a35463a263a1635163a653a643a3724372a342a63264324271a321432174ba6194a76442632163a653a25343727432643271324271a321432174ba4398a3b7a1946194a98442632163a253b372a172b432a3414231a721432184906480a1946194a9844263a25364814081a341432184904398a3b793659065a1946194a984b263426381639582b372648140819271907143618490431042104398619464814081849090659783b26381639582b372917240819271 box12112_28_gram138_run32_eq (run_from_eq row12112Orientation.signs 32 30 0x21a551a4a16464a35463a263a1635163a653a643a3724372a342a63264324271a321432174ba6194a76442632163a653a25343727432643271324271a321432174ba4398a3b7a1946194a98442632163a253b372a172b432a3414231a721432184906480a1946194a9844263a25364814081a341432184904398a3b7 box12112_28_gram138_run64_eq (box12112_28_gram138_run96_eq)))

def box12112_28_gram138 : Tree 12 := .close 126 0x21a551a4a16464a35463a263a1635163a653a643a3724372a342a63264324271a321432174ba6194a76442632163a653a25343727432643271324271a321432174ba4398a3b7a1946194a98442632163a253b372a172b432a3414231a721432184906480a1946194a9844263a25364814081a341432184904398a3b793659065a1946194a984b263426381639582b372648140819271907143618490431042104398619464814081849090659783b26381639582b37291724081927140314398619793659783b263816395828491927190716197936590659582a172917265327132703292719286b3769176a2857683728381635382508286328032
private theorem box12112_28_gram138_checked : box12112_28_gram138.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram137_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram138_run (by decide +kernel)

private def box12112_28_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram137_right.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5b563b163b872b372b172a194b863b263b16391729286b3767683728381635163658253828632))).map Grid.toRows)
private def box12112_28_gram139_run0 : Option (Grid 12) := box12112_28_gram139_run0Rows.map Grid.ofRows
private theorem box12112_28_gram139_run0_eq : (box12112_28_gram137_right.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5b563b163b872b372b172a194b863b263b16391729286b3767683728381635163658253828632)) = box12112_28_gram139_run0 := by decide +kernel

private theorem box12112_28_gram139_run : box12112_28_gram137_right.bind (run row12112Orientation.signs 23 0x51baa1b8a8b5b1a5b563b163b872b372b172a194b863b263b16391729286b3767683728381635163658253828632) = box12112_28_gram139_run0 :=
  box12112_28_gram139_run0_eq

def box12112_28_gram139 : Tree 12 := .close 23 0x51baa1b8a8b5b1a5b563b163b872b372b172a194b863b263b16391729286b3767683728381635163658253828632
private theorem box12112_28_gram139_checked : box12112_28_gram139.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram137_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram139_run (by decide +kernel)

def box12112_28_gram137 : Tree 12 := .split 5 0x50628652653261326032 2 8 (-155136263749656) box12112_28_gram138 box12112_28_gram139
private theorem box12112_28_gram137_checked : box12112_28_gram137.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram133_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram137_run box12112_28_gram137_left_eq box12112_28_gram137_right_eq box12112_28_gram138_checked box12112_28_gram139_checked

def box12112_28_gram133 : Tree 12 := .split 6 0x917271329286865265322130 3 6 (-31972507846103) box12112_28_gram134 box12112_28_gram137
private theorem box12112_28_gram133_checked : box12112_28_gram133.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram132_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram133_run box12112_28_gram133_left_eq box12112_28_gram133_right_eq box12112_28_gram134_checked box12112_28_gram137_checked

private def box12112_28_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram132_right.bind (run row12112Orientation.signs 20 0x61946481862161978196763284916197819691767683728391728152863281327132613251322130))).map Grid.toRows)
private def box12112_28_gram140_run0 : Option (Grid 12) := box12112_28_gram140_run0Rows.map Grid.ofRows
private theorem box12112_28_gram140_run0_eq : (box12112_28_gram132_right.bind (run row12112Orientation.signs 20 0x61946481862161978196763284916197819691767683728391728152863281327132613251322130)) = box12112_28_gram140_run0 := by decide +kernel

private theorem box12112_28_gram140_run : box12112_28_gram132_right.bind (run row12112Orientation.signs 20 0x61946481862161978196763284916197819691767683728391728152863281327132613251322130) = box12112_28_gram140_run0 :=
  box12112_28_gram140_run0_eq

def box12112_28_gram140 : Tree 12 := .close 20 0x61946481862161978196763284916197819691767683728391728152863281327132613251322130
private theorem box12112_28_gram140_checked : box12112_28_gram140.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram132_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram140_run (by decide +kernel)

def box12112_28_gram132 : Tree 12 := .split 1 0x7283 2 3 (34898502095956) box12112_28_gram133 box12112_28_gram140
private theorem box12112_28_gram132_checked : box12112_28_gram132.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram131_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram132_run box12112_28_gram132_left_eq box12112_28_gram132_right_eq box12112_28_gram133_checked box12112_28_gram140_checked

private def box12112_28_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram131_right.bind (run row12112Orientation.signs 4 0x8163863272838652))).map Grid.toRows)
private def box12112_28_gram141_run0 : Option (Grid 12) := box12112_28_gram141_run0Rows.map Grid.ofRows
private theorem box12112_28_gram141_run0_eq : (box12112_28_gram131_right.bind (run row12112Orientation.signs 4 0x8163863272838652)) = box12112_28_gram141_run0 := by decide +kernel

private theorem box12112_28_gram141_run : box12112_28_gram131_right.bind (run row12112Orientation.signs 4 0x8163863272838652) = box12112_28_gram141_run0 :=
  box12112_28_gram141_run0_eq

private def box12112_28_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram141_run0 0 0 2 3 (34898502095956) false).map Grid.toRows)
private def box12112_28_gram141_left : Option (Grid 12) := box12112_28_gram141_leftRows.map Grid.ofRows
private theorem box12112_28_gram141_left_eq : splitChild? row12112Orientation.signs box12112_28_gram141_run0 0 0 2 3 (34898502095956) false = box12112_28_gram141_left := by decide +kernel

private def box12112_28_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram141_run0 0 0 2 3 (34898502095956) true).map Grid.toRows)
private def box12112_28_gram141_right : Option (Grid 12) := box12112_28_gram141_rightRows.map Grid.ofRows
private theorem box12112_28_gram141_right_eq : splitChild? row12112Orientation.signs box12112_28_gram141_run0 0 0 2 3 (34898502095956) true = box12112_28_gram141_right := by decide +kernel

private def box12112_28_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram141_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b832b532b132a150a0b8a8b5b263b063b372b832b532b032a051a194b263b3729172b263b1635163b3725062a0526532713251329286b27676837283816353825062863261328032603250322130))).map Grid.toRows)
private def box12112_28_gram142_run0 : Option (Grid 12) := box12112_28_gram142_run0Rows.map Grid.ofRows
private theorem box12112_28_gram142_run0_eq : (box12112_28_gram141_left.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b832b532b132a150a0b8a8b5b263b063b372b832b532b032a051a194b263b3729172b263b1635163b3725062a0526532713251329286b27676837283816353825062863261328032603250322130)) = box12112_28_gram142_run0 := by decide +kernel

private def box12112_28_gram142_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram142_run0.bind (run row12112Orientation.signs 11 0x51baa1b8a8b5b1a5b832b532b132a150a0b8a8b5b263))).map Grid.toRows)
private def box12112_28_gram142_run32 : Option (Grid 12) := box12112_28_gram142_run32Rows.map Grid.ofRows
private theorem box12112_28_gram142_run32_eq : (box12112_28_gram142_run0.bind (run row12112Orientation.signs 11 0x51baa1b8a8b5b1a5b832b532b132a150a0b8a8b5b263)) = box12112_28_gram142_run32 := by decide +kernel

private theorem box12112_28_gram142_run : box12112_28_gram141_left.bind (run row12112Orientation.signs 43 0x51baa1b8a8b5b1a5b832b532b132a150a0b8a8b5b263b063b372b832b532b032a051a194b263b3729172b263b1635163b3725062a0526532713251329286b27676837283816353825062863261328032603250322130) = box12112_28_gram142_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x51baa1b8a8b5b1a5b832b532b132a150a0b8a8b5b263b063b372b832b532b032a051a194b263b3729172b263b1635163b3725062a0526532713251329286b27676837283816353825062863261328032603250322130 box12112_28_gram142_run0_eq (box12112_28_gram142_run32_eq)

def box12112_28_gram142 : Tree 12 := .close 43 0x51baa1b8a8b5b1a5b832b532b132a150a0b8a8b5b263b063b372b832b532b032a051a194b263b3729172b263b1635163b3725062a0526532713251329286b27676837283816353825062863261328032603250322130
private theorem box12112_28_gram142_checked : box12112_28_gram142.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram141_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram142_run (by decide +kernel)

private def box12112_28_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram141_right.bind (run row12112Orientation.signs 32 0x42b3b263426343b2b372b4324281846143618490648043104210b26384914081907140314398b3729172936284919271928691869086b27676837283807391729062863276328132713261327032603292712130))).map Grid.toRows)
private def box12112_28_gram143_run0 : Option (Grid 12) := box12112_28_gram143_run0Rows.map Grid.ofRows
private theorem box12112_28_gram143_run0_eq : (box12112_28_gram141_right.bind (run row12112Orientation.signs 32 0x42b3b263426343b2b372b4324281846143618490648043104210b26384914081907140314398b3729172936284919271928691869086b27676837283807391729062863276328132713261327032603292712130)) = box12112_28_gram143_run0 := by decide +kernel

private def box12112_28_gram143_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram143_run0.bind (run row12112Orientation.signs 10 0x42b3b263426343b2b372b4324281846143618490))).map Grid.toRows)
private def box12112_28_gram143_run32 : Option (Grid 12) := box12112_28_gram143_run32Rows.map Grid.ofRows
private theorem box12112_28_gram143_run32_eq : (box12112_28_gram143_run0.bind (run row12112Orientation.signs 10 0x42b3b263426343b2b372b4324281846143618490)) = box12112_28_gram143_run32 := by decide +kernel

private theorem box12112_28_gram143_run : box12112_28_gram141_right.bind (run row12112Orientation.signs 42 0x42b3b263426343b2b372b4324281846143618490648043104210b26384914081907140314398b3729172936284919271928691869086b27676837283807391729062863276328132713261327032603292712130) = box12112_28_gram143_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0x42b3b263426343b2b372b4324281846143618490648043104210b26384914081907140314398b3729172936284919271928691869086b27676837283807391729062863276328132713261327032603292712130 box12112_28_gram143_run0_eq (box12112_28_gram143_run32_eq)

def box12112_28_gram143 : Tree 12 := .close 42 0x42b3b263426343b2b372b4324281846143618490648043104210b26384914081907140314398b3729172936284919271928691869086b27676837283807391729062863276328132713261327032603292712130
private theorem box12112_28_gram143_checked : box12112_28_gram143.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram141_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram143_run (by decide +kernel)

def box12112_28_gram141 : Tree 12 := .split 4 0x8163863272838652 2 3 (34898502095956) box12112_28_gram142 box12112_28_gram143
private theorem box12112_28_gram141_checked : box12112_28_gram141.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram131_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram141_run box12112_28_gram141_left_eq box12112_28_gram141_right_eq box12112_28_gram142_checked box12112_28_gram143_checked

def box12112_28_gram131 : Tree 12 := .split 2 0x65326132 2 8 (-149968445074544) box12112_28_gram132 box12112_28_gram141
private theorem box12112_28_gram131_checked : box12112_28_gram131.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram119_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram131_run box12112_28_gram131_left_eq box12112_28_gram131_right_eq box12112_28_gram132_checked box12112_28_gram141_checked

def box12112_28_gram119 : Tree 12 := .split 0 0x0 3 6 (-37853415446960) box12112_28_gram120 box12112_28_gram131
private theorem box12112_28_gram119_checked : box12112_28_gram119.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram118_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram119_run box12112_28_gram119_left_eq box12112_28_gram119_right_eq box12112_28_gram120_checked box12112_28_gram131_checked

private def box12112_28_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram118_right.bind (run row12112Orientation.signs 15 0x927191839362713292717285753275219286728372638632813251322130))).map Grid.toRows)
private def box12112_28_gram144_run0 : Option (Grid 12) := box12112_28_gram144_run0Rows.map Grid.ofRows
private theorem box12112_28_gram144_run0_eq : (box12112_28_gram118_right.bind (run row12112Orientation.signs 15 0x927191839362713292717285753275219286728372638632813251322130)) = box12112_28_gram144_run0 := by decide +kernel

private theorem box12112_28_gram144_run : box12112_28_gram118_right.bind (run row12112Orientation.signs 15 0x927191839362713292717285753275219286728372638632813251322130) = box12112_28_gram144_run0 :=
  box12112_28_gram144_run0_eq

private def box12112_28_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram144_run0 0 0 3 6 (-37853415446960) false).map Grid.toRows)
private def box12112_28_gram144_left : Option (Grid 12) := box12112_28_gram144_leftRows.map Grid.ofRows
private theorem box12112_28_gram144_left_eq : splitChild? row12112Orientation.signs box12112_28_gram144_run0 0 0 3 6 (-37853415446960) false = box12112_28_gram144_left := by decide +kernel

private def box12112_28_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram144_run0 0 0 3 6 (-37853415446960) true).map Grid.toRows)
private def box12112_28_gram144_right : Option (Grid 12) := box12112_28_gram144_rightRows.map Grid.ofRows
private theorem box12112_28_gram144_right_eq : splitChild? row12112Orientation.signs box12112_28_gram144_run0 0 0 3 6 (-37853415446960) true = box12112_28_gram144_right := by decide +kernel

private def box12112_28_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram144_left.bind (run row12112Orientation.signs 6 0x329882969286926393628632))).map Grid.toRows)
private def box12112_28_gram145_run0 : Option (Grid 12) := box12112_28_gram145_run0Rows.map Grid.ofRows
private theorem box12112_28_gram145_run0_eq : (box12112_28_gram144_left.bind (run row12112Orientation.signs 6 0x329882969286926393628632)) = box12112_28_gram145_run0 := by decide +kernel

private theorem box12112_28_gram145_run : box12112_28_gram144_left.bind (run row12112Orientation.signs 6 0x329882969286926393628632) = box12112_28_gram145_run0 :=
  box12112_28_gram145_run0_eq

def box12112_28_gram145 : Tree 12 := .close 6 0x329882969286926393628632
private theorem box12112_28_gram145_checked : box12112_28_gram145.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram144_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram145_run (by decide +kernel)

private def box12112_28_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram144_right.bind (run row12112Orientation.signs 7 0x8193936292868673906261326032))).map Grid.toRows)
private def box12112_28_gram146_run0 : Option (Grid 12) := box12112_28_gram146_run0Rows.map Grid.ofRows
private theorem box12112_28_gram146_run0_eq : (box12112_28_gram144_right.bind (run row12112Orientation.signs 7 0x8193936292868673906261326032)) = box12112_28_gram146_run0 := by decide +kernel

private theorem box12112_28_gram146_run : box12112_28_gram144_right.bind (run row12112Orientation.signs 7 0x8193936292868673906261326032) = box12112_28_gram146_run0 :=
  box12112_28_gram146_run0_eq

private def box12112_28_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram146_run0 0 0 2 8 (-149968445074544) false).map Grid.toRows)
private def box12112_28_gram146_left : Option (Grid 12) := box12112_28_gram146_leftRows.map Grid.ofRows
private theorem box12112_28_gram146_left_eq : splitChild? row12112Orientation.signs box12112_28_gram146_run0 0 0 2 8 (-149968445074544) false = box12112_28_gram146_left := by decide +kernel

private def box12112_28_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram146_run0 0 0 2 8 (-149968445074544) true).map Grid.toRows)
private def box12112_28_gram146_right : Option (Grid 12) := box12112_28_gram146_rightRows.map Grid.ofRows
private theorem box12112_28_gram146_right_eq : splitChild? row12112Orientation.signs box12112_28_gram146_run0 0 0 2 8 (-149968445074544) true = box12112_28_gram146_right := by decide +kernel

private def box12112_28_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram146_left.bind (run row12112Orientation.signs 3 0x719676838632))).map Grid.toRows)
private def box12112_28_gram147_run0 : Option (Grid 12) := box12112_28_gram147_run0Rows.map Grid.ofRows
private theorem box12112_28_gram147_run0_eq : (box12112_28_gram146_left.bind (run row12112Orientation.signs 3 0x719676838632)) = box12112_28_gram147_run0 := by decide +kernel

private theorem box12112_28_gram147_run : box12112_28_gram146_left.bind (run row12112Orientation.signs 3 0x719676838632) = box12112_28_gram147_run0 :=
  box12112_28_gram147_run0_eq

def box12112_28_gram147 : Tree 12 := .close 3 0x719676838632
private theorem box12112_28_gram147_checked : box12112_28_gram147.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram146_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram147_run (by decide +kernel)

private def box12112_28_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram146_right.bind (run row12112Orientation.signs 32 0x98629271864186908490648061978196928690867683718380638692917284914081927190716198819692868692917271327032849192719286728591838132))).map Grid.toRows)
private def box12112_28_gram148_run0 : Option (Grid 12) := box12112_28_gram148_run0Rows.map Grid.ofRows
private theorem box12112_28_gram148_run0_eq : (box12112_28_gram146_right.bind (run row12112Orientation.signs 32 0x98629271864186908490648061978196928690867683718380638692917284914081927190716198819692868692917271327032849192719286728591838132)) = box12112_28_gram148_run0 := by decide +kernel

private theorem box12112_28_gram148_run : box12112_28_gram146_right.bind (run row12112Orientation.signs 32 0x98629271864186908490648061978196928690867683718380638692917284914081927190716198819692868692917271327032849192719286728591838132) = box12112_28_gram148_run0 :=
  box12112_28_gram148_run0_eq

def box12112_28_gram148 : Tree 12 := .close 32 0x98629271864186908490648061978196928690867683718380638692917284914081927190716198819692868692917271327032849192719286728591838132
private theorem box12112_28_gram148_checked : box12112_28_gram148.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram146_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram148_run (by decide +kernel)

def box12112_28_gram146 : Tree 12 := .split 7 0x8193936292868673906261326032 2 8 (-149968445074544) box12112_28_gram147 box12112_28_gram148
private theorem box12112_28_gram146_checked : box12112_28_gram146.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram144_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram146_run box12112_28_gram146_left_eq box12112_28_gram146_right_eq box12112_28_gram147_checked box12112_28_gram148_checked

def box12112_28_gram144 : Tree 12 := .split 15 0x927191839362713292717285753275219286728372638632813251322130 3 6 (-37853415446960) box12112_28_gram145 box12112_28_gram146
private theorem box12112_28_gram144_checked : box12112_28_gram144.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram118_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram144_run box12112_28_gram144_left_eq box12112_28_gram144_right_eq box12112_28_gram145_checked box12112_28_gram146_checked

def box12112_28_gram118 : Tree 12 := .split 0 0x0 2 3 (41018641933202) box12112_28_gram119 box12112_28_gram144
theorem box12112_28_gram118_checked : box12112_28_gram118.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram117_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram118_run box12112_28_gram118_left_eq box12112_28_gram118_right_eq box12112_28_gram119_checked box12112_28_gram144_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
