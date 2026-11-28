module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram1157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1156_left.bind (run row36647Orientation.signs 3 0x915495648654))).map Grid.toRows)
private def box36647_15_gram1157_run0 : Option (Grid 11) := box36647_15_gram1157_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1157_run0_eq : (box36647_15_gram1156_left.bind (run row36647Orientation.signs 3 0x915495648654)) = box36647_15_gram1157_run0 := by decide +kernel

private theorem box36647_15_gram1157_run : box36647_15_gram1156_left.bind (run row36647Orientation.signs 3 0x915495648654) = box36647_15_gram1157_run0 :=
  box36647_15_gram1157_run0_eq

private def box36647_15_gram1157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1157_run0 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram1157_left : Option (Grid 11) := box36647_15_gram1157_leftRows.map Grid.ofRows
private theorem box36647_15_gram1157_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1157_run0 0 0 4 6 (-188816934543098) false = box36647_15_gram1157_left := by decide +kernel

private def box36647_15_gram1157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1157_run0 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram1157_right : Option (Grid 11) := box36647_15_gram1157_rightRows.map Grid.ofRows
private theorem box36647_15_gram1157_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1157_run0 0 0 4 6 (-188816934543098) true = box36647_15_gram1157_right := by decide +kernel

private def box36647_15_gram1158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1157_left.bind (run row36647Orientation.signs 8 0x425161842154425181a921a9a9649154a496a465986495648654))).map Grid.toRows)
private def box36647_15_gram1158_run0 : Option (Grid 11) := box36647_15_gram1158_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1158_run0_eq : (box36647_15_gram1157_left.bind (run row36647Orientation.signs 8 0x425161842154425181a921a9a9649154a496a465986495648654)) = box36647_15_gram1158_run0 := by decide +kernel

private def box36647_15_gram1158_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1158_run0.bind (run row36647Orientation.signs 5 0x425161842154425181a9))).map Grid.toRows)
private def box36647_15_gram1158_run8 : Option (Grid 11) := box36647_15_gram1158_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1158_run8_eq : (box36647_15_gram1158_run0.bind (run row36647Orientation.signs 5 0x425161842154425181a9)) = box36647_15_gram1158_run8 := by decide +kernel

private theorem box36647_15_gram1158_run : box36647_15_gram1157_left.bind (run row36647Orientation.signs 13 0x425161842154425181a921a9a9649154a496a465986495648654) = box36647_15_gram1158_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x425161842154425181a921a9a9649154a496a465986495648654 box36647_15_gram1158_run0_eq (box36647_15_gram1158_run8_eq)

private def box36647_15_gram1158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1158_run8 0 0 5 6 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram1158_left : Option (Grid 11) := box36647_15_gram1158_leftRows.map Grid.ofRows
private theorem box36647_15_gram1158_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1158_run8 0 0 5 6 (90587810997658) false = box36647_15_gram1158_left := by decide +kernel

private def box36647_15_gram1158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1158_run8 0 0 5 6 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram1158_right : Option (Grid 11) := box36647_15_gram1158_rightRows.map Grid.ofRows
private theorem box36647_15_gram1158_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1158_run8 0 0 5 6 (90587810997658) true = box36647_15_gram1158_right := by decide +kernel

private def box36647_15_gram1159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1158_left.bind (run row36647Orientation.signs 6 0x769490517465a26571656152))).map Grid.toRows)
private def box36647_15_gram1159_run0 : Option (Grid 11) := box36647_15_gram1159_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1159_run0_eq : (box36647_15_gram1158_left.bind (run row36647Orientation.signs 6 0x769490517465a26571656152)) = box36647_15_gram1159_run0 := by decide +kernel

private theorem box36647_15_gram1159_run : box36647_15_gram1158_left.bind (run row36647Orientation.signs 6 0x769490517465a26571656152) = box36647_15_gram1159_run0 :=
  box36647_15_gram1159_run0_eq

private def box36647_15_gram1159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1159_run0 0 0 4 5 (109005771662428) false).map Grid.toRows)
private def box36647_15_gram1159_left : Option (Grid 11) := box36647_15_gram1159_leftRows.map Grid.ofRows
private theorem box36647_15_gram1159_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1159_run0 0 0 4 5 (109005771662428) false = box36647_15_gram1159_left := by decide +kernel

private def box36647_15_gram1159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1159_run0 0 0 4 5 (109005771662428) true).map Grid.toRows)
private def box36647_15_gram1159_right : Option (Grid 11) := box36647_15_gram1159_rightRows.map Grid.ofRows
private theorem box36647_15_gram1159_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1159_run0 0 0 4 5 (109005771662428) true = box36647_15_gram1159_right := by decide +kernel

private def box36647_15_gram1160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1159_left.bind (run row36647Orientation.signs 8 0x86a99864715486a974969864769186a97154749272a5a765a7917691a96174969276719592549154a052504276914051502171954265a165216595648254915461544251))).map Grid.toRows)
private def box36647_15_gram1160_run0 : Option (Grid 11) := box36647_15_gram1160_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1160_run0_eq : (box36647_15_gram1159_left.bind (run row36647Orientation.signs 8 0x86a99864715486a974969864769186a97154749272a5a765a7917691a96174969276719592549154a052504276914051502171954265a165216595648254915461544251)) = box36647_15_gram1160_run0 := by decide +kernel

private def box36647_15_gram1160_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1160_run0.bind (run row36647Orientation.signs 8 0x86a99864715486a974969864769186a97154749272a5a765a7917691a96174969276719592549154a05250427691405150217195))).map Grid.toRows)
private def box36647_15_gram1160_run8 : Option (Grid 11) := box36647_15_gram1160_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1160_run8_eq : (box36647_15_gram1160_run0.bind (run row36647Orientation.signs 8 0x86a99864715486a974969864769186a97154749272a5a765a7917691a96174969276719592549154a05250427691405150217195)) = box36647_15_gram1160_run8 := by decide +kernel

private def box36647_15_gram1160_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1160_run8.bind (run row36647Orientation.signs 8 0x86a99864715486a974969864769186a97154749272a5a765a7917691a961749692767195))).map Grid.toRows)
private def box36647_15_gram1160_run16 : Option (Grid 11) := box36647_15_gram1160_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1160_run16_eq : (box36647_15_gram1160_run8.bind (run row36647Orientation.signs 8 0x86a99864715486a974969864769186a97154749272a5a765a7917691a961749692767195)) = box36647_15_gram1160_run16 := by decide +kernel

private def box36647_15_gram1160_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1160_run16.bind (run row36647Orientation.signs 8 0x86a99864715486a974969864769186a971547492))).map Grid.toRows)
private def box36647_15_gram1160_run24 : Option (Grid 11) := box36647_15_gram1160_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1160_run24_eq : (box36647_15_gram1160_run16.bind (run row36647Orientation.signs 8 0x86a99864715486a974969864769186a971547492)) = box36647_15_gram1160_run24 := by decide +kernel

private def box36647_15_gram1160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1160_run24.bind (run row36647Orientation.signs 2 0x86a99864))).map Grid.toRows)
private def box36647_15_gram1160_run32 : Option (Grid 11) := box36647_15_gram1160_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1160_run32_eq : (box36647_15_gram1160_run24.bind (run row36647Orientation.signs 2 0x86a99864)) = box36647_15_gram1160_run32 := by decide +kernel

private theorem box36647_15_gram1160_run : box36647_15_gram1159_left.bind (run row36647Orientation.signs 34 0x86a99864715486a974969864769186a97154749272a5a765a7917691a96174969276719592549154a052504276914051502171954265a165216595648254915461544251) = box36647_15_gram1160_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x86a99864715486a974969864769186a97154749272a5a765a7917691a96174969276719592549154a052504276914051502171954265a165216595648254915461544251 box36647_15_gram1160_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x86a99864715486a974969864769186a97154749272a5a765a7917691a96174969276719592549154a05250427691405150217195 box36647_15_gram1160_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x86a99864715486a974969864769186a97154749272a5a765a7917691a961749692767195 box36647_15_gram1160_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x86a99864715486a974969864769186a971547492 box36647_15_gram1160_run24_eq (box36647_15_gram1160_run32_eq))))

private def box36647_15_gram1160_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1160_run32 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram1160_left : Option (Grid 11) := box36647_15_gram1160_leftRows.map Grid.ofRows
private theorem box36647_15_gram1160_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1160_run32 0 0 4 6 (-194956254764688) false = box36647_15_gram1160_left := by decide +kernel

private def box36647_15_gram1160_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1160_run32 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram1160_right : Option (Grid 11) := box36647_15_gram1160_rightRows.map Grid.ofRows
private theorem box36647_15_gram1160_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1160_run32 0 0 4 6 (-194956254764688) true = box36647_15_gram1160_right := by decide +kernel

private def box36647_15_gram1161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1160_left.bind (run row36647Orientation.signs 8 0x208782a6867576947083827380737482708280728742704287328541324086a982a674969864708380734382874270427691327086a980a982a67496716598649054708343728742a042704290a17691a9614051804186a981a982a67496986491547154a052a04250427691a9614051502186a942a6a4967496a4657465a1657165216598649564865461547691))).map Grid.toRows)
private def box36647_15_gram1161_run0 : Option (Grid 11) := box36647_15_gram1161_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1161_run0_eq : (box36647_15_gram1160_left.bind (run row36647Orientation.signs 8 0x208782a6867576947083827380737482708280728742704287328541324086a982a674969864708380734382874270427691327086a980a982a67496716598649054708343728742a042704290a17691a9614051804186a981a982a67496986491547154a052a04250427691a9614051502186a942a6a4967496a4657465a1657165216598649564865461547691)) = box36647_15_gram1161_run0 := by decide +kernel

private def box36647_15_gram1161_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1161_run0.bind (run row36647Orientation.signs 8 0x208782a6867576947083827380737482708280728742704287328541324086a982a674969864708380734382874270427691327086a980a982a67496716598649054708343728742a042704290a17691a9614051804186a981a982a67496986491547154a052a04250427691a9614051502186a942a6a4967496a4657465))).map Grid.toRows)
private def box36647_15_gram1161_run8 : Option (Grid 11) := box36647_15_gram1161_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1161_run8_eq : (box36647_15_gram1161_run0.bind (run row36647Orientation.signs 8 0x208782a6867576947083827380737482708280728742704287328541324086a982a674969864708380734382874270427691327086a980a982a67496716598649054708343728742a042704290a17691a9614051804186a981a982a67496986491547154a052a04250427691a9614051502186a942a6a4967496a4657465)) = box36647_15_gram1161_run8 := by decide +kernel

private def box36647_15_gram1161_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1161_run8.bind (run row36647Orientation.signs 8 0x208782a6867576947083827380737482708280728742704287328541324086a982a674969864708380734382874270427691327086a980a982a67496716598649054708343728742a042704290a17691a9614051804186a981a982a67496986491547154a052a04250427691a961))).map Grid.toRows)
private def box36647_15_gram1161_run16 : Option (Grid 11) := box36647_15_gram1161_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1161_run16_eq : (box36647_15_gram1161_run8.bind (run row36647Orientation.signs 8 0x208782a6867576947083827380737482708280728742704287328541324086a982a674969864708380734382874270427691327086a980a982a67496716598649054708343728742a042704290a17691a9614051804186a981a982a67496986491547154a052a04250427691a961)) = box36647_15_gram1161_run16 := by decide +kernel

private def box36647_15_gram1161_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1161_run16.bind (run row36647Orientation.signs 8 0x208782a6867576947083827380737482708280728742704287328541324086a982a674969864708380734382874270427691327086a980a982a67496716598649054708343728742a042704290a17691a9614051804186a981a982a67496))).map Grid.toRows)
private def box36647_15_gram1161_run24 : Option (Grid 11) := box36647_15_gram1161_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1161_run24_eq : (box36647_15_gram1161_run16.bind (run row36647Orientation.signs 8 0x208782a6867576947083827380737482708280728742704287328541324086a982a674969864708380734382874270427691327086a980a982a67496716598649054708343728742a042704290a17691a9614051804186a981a982a67496)) = box36647_15_gram1161_run24 := by decide +kernel

private def box36647_15_gram1161_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1161_run24.bind (run row36647Orientation.signs 8 0x208782a6867576947083827380737482708280728742704287328541324086a982a674969864708380734382874270427691327086a980a982a67496716598649054708343728742a042704290a1))).map Grid.toRows)
private def box36647_15_gram1161_run32 : Option (Grid 11) := box36647_15_gram1161_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1161_run32_eq : (box36647_15_gram1161_run24.bind (run row36647Orientation.signs 8 0x208782a6867576947083827380737482708280728742704287328541324086a982a674969864708380734382874270427691327086a980a982a67496716598649054708343728742a042704290a1)) = box36647_15_gram1161_run32 := by decide +kernel

private def box36647_15_gram1161_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1161_run32.bind (run row36647Orientation.signs 8 0x208782a6867576947083827380737482708280728742704287328541324086a982a674969864708380734382874270427691327086a980a982a674967165))).map Grid.toRows)
private def box36647_15_gram1161_run40 : Option (Grid 11) := box36647_15_gram1161_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1161_run40_eq : (box36647_15_gram1161_run32.bind (run row36647Orientation.signs 8 0x208782a6867576947083827380737482708280728742704287328541324086a982a674969864708380734382874270427691327086a980a982a674967165)) = box36647_15_gram1161_run40 := by decide +kernel

private def box36647_15_gram1161_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1161_run40.bind (run row36647Orientation.signs 8 0x208782a6867576947083827380737482708280728742704287328541324086a982a6749698647083807343828742))).map Grid.toRows)
private def box36647_15_gram1161_run48 : Option (Grid 11) := box36647_15_gram1161_run48Rows.map Grid.ofRows
private theorem box36647_15_gram1161_run48_eq : (box36647_15_gram1161_run40.bind (run row36647Orientation.signs 8 0x208782a6867576947083827380737482708280728742704287328541324086a982a6749698647083807343828742)) = box36647_15_gram1161_run48 := by decide +kernel

private def box36647_15_gram1161_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1161_run48.bind (run row36647Orientation.signs 8 0x208782a68675769470838273807374827082807287427042873285413240))).map Grid.toRows)
private def box36647_15_gram1161_run56 : Option (Grid 11) := box36647_15_gram1161_run56Rows.map Grid.ofRows
private theorem box36647_15_gram1161_run56_eq : (box36647_15_gram1161_run48.bind (run row36647Orientation.signs 8 0x208782a68675769470838273807374827082807287427042873285413240)) = box36647_15_gram1161_run56 := by decide +kernel

private def box36647_15_gram1161_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1161_run56.bind (run row36647Orientation.signs 7 0x208782a686757694708382738073))).map Grid.toRows)
private def box36647_15_gram1161_run64 : Option (Grid 11) := box36647_15_gram1161_run64Rows.map Grid.ofRows
private theorem box36647_15_gram1161_run64_eq : (box36647_15_gram1161_run56.bind (run row36647Orientation.signs 7 0x208782a686757694708382738073)) = box36647_15_gram1161_run64 := by decide +kernel

private theorem box36647_15_gram1161_run : box36647_15_gram1160_left.bind (run row36647Orientation.signs 71 0x208782a6867576947083827380737482708280728742704287328541324086a982a674969864708380734382874270427691327086a980a982a67496716598649054708343728742a042704290a17691a9614051804186a981a982a67496986491547154a052a04250427691a9614051502186a942a6a4967496a4657465a1657165216598649564865461547691) = box36647_15_gram1161_run64 :=
  run_from_eq row36647Orientation.signs 8 63 0x208782a6867576947083827380737482708280728742704287328541324086a982a674969864708380734382874270427691327086a980a982a67496716598649054708343728742a042704290a17691a9614051804186a981a982a67496986491547154a052a04250427691a9614051502186a942a6a4967496a4657465a1657165216598649564865461547691 box36647_15_gram1161_run0_eq (run_from_eq row36647Orientation.signs 8 55 0x208782a6867576947083827380737482708280728742704287328541324086a982a674969864708380734382874270427691327086a980a982a67496716598649054708343728742a042704290a17691a9614051804186a981a982a67496986491547154a052a04250427691a9614051502186a942a6a4967496a4657465 box36647_15_gram1161_run8_eq (run_from_eq row36647Orientation.signs 8 47 0x208782a6867576947083827380737482708280728742704287328541324086a982a674969864708380734382874270427691327086a980a982a67496716598649054708343728742a042704290a17691a9614051804186a981a982a67496986491547154a052a04250427691a961 box36647_15_gram1161_run16_eq (run_from_eq row36647Orientation.signs 8 39 0x208782a6867576947083827380737482708280728742704287328541324086a982a674969864708380734382874270427691327086a980a982a67496716598649054708343728742a042704290a17691a9614051804186a981a982a67496 box36647_15_gram1161_run24_eq (run_from_eq row36647Orientation.signs 8 31 0x208782a6867576947083827380737482708280728742704287328541324086a982a674969864708380734382874270427691327086a980a982a67496716598649054708343728742a042704290a1 box36647_15_gram1161_run32_eq (run_from_eq row36647Orientation.signs 8 23 0x208782a6867576947083827380737482708280728742704287328541324086a982a674969864708380734382874270427691327086a980a982a674967165 box36647_15_gram1161_run40_eq (run_from_eq row36647Orientation.signs 8 15 0x208782a6867576947083827380737482708280728742704287328541324086a982a6749698647083807343828742 box36647_15_gram1161_run48_eq (run_from_eq row36647Orientation.signs 8 7 0x208782a68675769470838273807374827082807287427042873285413240 box36647_15_gram1161_run56_eq (box36647_15_gram1161_run64_eq))))))))

def box36647_15_gram1161 : Tree 11 := .close 71 0x208782a6867576947083827380737482708280728742704287328541324086a982a674969864708380734382874270427691327086a980a982a67496716598649054708343728742a042704290a17691a9614051804186a981a982a67496986491547154a052a04250427691a9614051502186a942a6a4967496a4657465a1657165216598649564865461547691
private theorem box36647_15_gram1161_checked : box36647_15_gram1161.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1160_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1161_run (by decide +kernel)

private def box36647_15_gram1162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1160_right.bind (run row36647Orientation.signs 8 0x87323240431040a880a4a084805480738742a042704250424051854180415021312081a982a642a67495a465a1652165986495646154))).map Grid.toRows)
private def box36647_15_gram1162_run0 : Option (Grid 11) := box36647_15_gram1162_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1162_run0_eq : (box36647_15_gram1160_right.bind (run row36647Orientation.signs 8 0x87323240431040a880a4a084805480738742a042704250424051854180415021312081a982a642a67495a465a1652165986495646154)) = box36647_15_gram1162_run0 := by decide +kernel

private def box36647_15_gram1162_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1162_run0.bind (run row36647Orientation.signs 8 0x87323240431040a880a4a084805480738742a042704250424051854180415021312081a982a6))).map Grid.toRows)
private def box36647_15_gram1162_run8 : Option (Grid 11) := box36647_15_gram1162_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1162_run8_eq : (box36647_15_gram1162_run0.bind (run row36647Orientation.signs 8 0x87323240431040a880a4a084805480738742a042704250424051854180415021312081a982a6)) = box36647_15_gram1162_run8 := by decide +kernel

private def box36647_15_gram1162_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1162_run8.bind (run row36647Orientation.signs 8 0x87323240431040a880a4a084805480738742a0427042))).map Grid.toRows)
private def box36647_15_gram1162_run16 : Option (Grid 11) := box36647_15_gram1162_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1162_run16_eq : (box36647_15_gram1162_run8.bind (run row36647Orientation.signs 8 0x87323240431040a880a4a084805480738742a0427042)) = box36647_15_gram1162_run16 := by decide +kernel

private def box36647_15_gram1162_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1162_run16.bind (run row36647Orientation.signs 3 0x873232404310))).map Grid.toRows)
private def box36647_15_gram1162_run24 : Option (Grid 11) := box36647_15_gram1162_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1162_run24_eq : (box36647_15_gram1162_run16.bind (run row36647Orientation.signs 3 0x873232404310)) = box36647_15_gram1162_run24 := by decide +kernel

private theorem box36647_15_gram1162_run : box36647_15_gram1160_right.bind (run row36647Orientation.signs 27 0x87323240431040a880a4a084805480738742a042704250424051854180415021312081a982a642a67495a465a1652165986495646154) = box36647_15_gram1162_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x87323240431040a880a4a084805480738742a042704250424051854180415021312081a982a642a67495a465a1652165986495646154 box36647_15_gram1162_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x87323240431040a880a4a084805480738742a042704250424051854180415021312081a982a6 box36647_15_gram1162_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x87323240431040a880a4a084805480738742a0427042 box36647_15_gram1162_run16_eq (box36647_15_gram1162_run24_eq)))

def box36647_15_gram1162 : Tree 11 := .close 27 0x87323240431040a880a4a084805480738742a042704250424051854180415021312081a982a642a67495a465a1652165986495646154
private theorem box36647_15_gram1162_checked : box36647_15_gram1162.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1160_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1162_run (by decide +kernel)

def box36647_15_gram1160 : Tree 11 := .split 34 0x86a99864715486a974969864769186a97154749272a5a765a7917691a96174969276719592549154a052504276914051502171954265a165216595648254915461544251 4 6 (-194956254764688) box36647_15_gram1161 box36647_15_gram1162
private theorem box36647_15_gram1160_checked : box36647_15_gram1160.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1159_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1160_run box36647_15_gram1160_left_eq box36647_15_gram1160_right_eq box36647_15_gram1161_checked box36647_15_gram1162_checked

private def box36647_15_gram1163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1159_right.bind (run row36647Orientation.signs 8 0x71547496704276917154749676914051715474965042769171547492927672a5a765a7917691715474967691a9614051925491547154502142a6a4657465a165216595648654825461544251))).map Grid.toRows)
private def box36647_15_gram1163_run0 : Option (Grid 11) := box36647_15_gram1163_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1163_run0_eq : (box36647_15_gram1159_right.bind (run row36647Orientation.signs 8 0x71547496704276917154749676914051715474965042769171547492927672a5a765a7917691715474967691a9614051925491547154502142a6a4657465a165216595648654825461544251)) = box36647_15_gram1163_run0 := by decide +kernel

private def box36647_15_gram1163_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1163_run0.bind (run row36647Orientation.signs 8 0x71547496704276917154749676914051715474965042769171547492927672a5a765a7917691715474967691a9614051925491547154502142a6a465))).map Grid.toRows)
private def box36647_15_gram1163_run8 : Option (Grid 11) := box36647_15_gram1163_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1163_run8_eq : (box36647_15_gram1163_run0.bind (run row36647Orientation.signs 8 0x71547496704276917154749676914051715474965042769171547492927672a5a765a7917691715474967691a9614051925491547154502142a6a465)) = box36647_15_gram1163_run8 := by decide +kernel

private def box36647_15_gram1163_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1163_run8.bind (run row36647Orientation.signs 8 0x71547496704276917154749676914051715474965042769171547492927672a5a765a7917691715474967691))).map Grid.toRows)
private def box36647_15_gram1163_run16 : Option (Grid 11) := box36647_15_gram1163_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1163_run16_eq : (box36647_15_gram1163_run8.bind (run row36647Orientation.signs 8 0x71547496704276917154749676914051715474965042769171547492927672a5a765a7917691715474967691)) = box36647_15_gram1163_run16 := by decide +kernel

private def box36647_15_gram1163_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1163_run16.bind (run row36647Orientation.signs 8 0x71547496704276917154749676914051715474965042769171547492))).map Grid.toRows)
private def box36647_15_gram1163_run24 : Option (Grid 11) := box36647_15_gram1163_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1163_run24_eq : (box36647_15_gram1163_run16.bind (run row36647Orientation.signs 8 0x71547496704276917154749676914051715474965042769171547492)) = box36647_15_gram1163_run24 := by decide +kernel

private def box36647_15_gram1163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1163_run24.bind (run row36647Orientation.signs 6 0x715474967042769171547496))).map Grid.toRows)
private def box36647_15_gram1163_run32 : Option (Grid 11) := box36647_15_gram1163_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1163_run32_eq : (box36647_15_gram1163_run24.bind (run row36647Orientation.signs 6 0x715474967042769171547496)) = box36647_15_gram1163_run32 := by decide +kernel

private theorem box36647_15_gram1163_run : box36647_15_gram1159_right.bind (run row36647Orientation.signs 38 0x71547496704276917154749676914051715474965042769171547492927672a5a765a7917691715474967691a9614051925491547154502142a6a4657465a165216595648654825461544251) = box36647_15_gram1163_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x71547496704276917154749676914051715474965042769171547492927672a5a765a7917691715474967691a9614051925491547154502142a6a4657465a165216595648654825461544251 box36647_15_gram1163_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x71547496704276917154749676914051715474965042769171547492927672a5a765a7917691715474967691a9614051925491547154502142a6a465 box36647_15_gram1163_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x71547496704276917154749676914051715474965042769171547492927672a5a765a7917691715474967691 box36647_15_gram1163_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x71547496704276917154749676914051715474965042769171547492 box36647_15_gram1163_run24_eq (box36647_15_gram1163_run32_eq))))

private def box36647_15_gram1163_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1163_run32 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram1163_left : Option (Grid 11) := box36647_15_gram1163_leftRows.map Grid.ofRows
private theorem box36647_15_gram1163_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1163_run32 0 0 4 6 (-194956254764688) false = box36647_15_gram1163_left := by decide +kernel

private def box36647_15_gram1163_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1163_run32 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram1163_right : Option (Grid 11) := box36647_15_gram1163_rightRows.map Grid.ofRows
private theorem box36647_15_gram1163_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1163_run32 0 0 4 6 (-194956254764688) true = box36647_15_gram1163_right := by decide +kernel

private def box36647_15_gram1164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1163_left.bind (run row36647Orientation.signs 8 0x3210328782a6317686757694638471548273748243826372437287323240312082a686a443824372874282a985a682a642a6a49674969276a465746598648654))).map Grid.toRows)
private def box36647_15_gram1164_run0 : Option (Grid 11) := box36647_15_gram1164_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1164_run0_eq : (box36647_15_gram1163_left.bind (run row36647Orientation.signs 8 0x3210328782a6317686757694638471548273748243826372437287323240312082a686a443824372874282a985a682a642a6a49674969276a465746598648654)) = box36647_15_gram1164_run0 := by decide +kernel

private def box36647_15_gram1164_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1164_run0.bind (run row36647Orientation.signs 8 0x3210328782a6317686757694638471548273748243826372437287323240312082a686a443824372874282a985a682a6))).map Grid.toRows)
private def box36647_15_gram1164_run8 : Option (Grid 11) := box36647_15_gram1164_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1164_run8_eq : (box36647_15_gram1164_run0.bind (run row36647Orientation.signs 8 0x3210328782a6317686757694638471548273748243826372437287323240312082a686a443824372874282a985a682a6)) = box36647_15_gram1164_run8 := by decide +kernel

private def box36647_15_gram1164_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1164_run8.bind (run row36647Orientation.signs 8 0x3210328782a63176867576946384715482737482438263724372873232403120))).map Grid.toRows)
private def box36647_15_gram1164_run16 : Option (Grid 11) := box36647_15_gram1164_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1164_run16_eq : (box36647_15_gram1164_run8.bind (run row36647Orientation.signs 8 0x3210328782a63176867576946384715482737482438263724372873232403120)) = box36647_15_gram1164_run16 := by decide +kernel

private def box36647_15_gram1164_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1164_run16.bind (run row36647Orientation.signs 8 0x3210328782a631768675769463847154))).map Grid.toRows)
private def box36647_15_gram1164_run24 : Option (Grid 11) := box36647_15_gram1164_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1164_run24_eq : (box36647_15_gram1164_run16.bind (run row36647Orientation.signs 8 0x3210328782a631768675769463847154)) = box36647_15_gram1164_run24 := by decide +kernel

private theorem box36647_15_gram1164_run : box36647_15_gram1163_left.bind (run row36647Orientation.signs 32 0x3210328782a6317686757694638471548273748243826372437287323240312082a686a443824372874282a985a682a642a6a49674969276a465746598648654) = box36647_15_gram1164_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x3210328782a6317686757694638471548273748243826372437287323240312082a686a443824372874282a985a682a642a6a49674969276a465746598648654 box36647_15_gram1164_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x3210328782a6317686757694638471548273748243826372437287323240312082a686a443824372874282a985a682a6 box36647_15_gram1164_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x3210328782a63176867576946384715482737482438263724372873232403120 box36647_15_gram1164_run16_eq (box36647_15_gram1164_run24_eq)))

def box36647_15_gram1164 : Tree 11 := .close 32 0x3210328782a6317686757694638471548273748243826372437287323240312082a686a443824372874282a985a682a642a6a49674969276a465746598648654
private theorem box36647_15_gram1164_checked : box36647_15_gram1164.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1163_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1164_run (by decide +kernel)

private def box36647_15_gram1165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1163_right.bind (run row36647Orientation.signs 8 0x432040a8328782a6a08382738073438243728742a342a0427042873240518041324086a982a943a87496927698649254a052874250427691a961a36140515021312086a981a982a642a6a465a16571652165986495646154637276913270))).map Grid.toRows)
private def box36647_15_gram1165_run0 : Option (Grid 11) := box36647_15_gram1165_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1165_run0_eq : (box36647_15_gram1163_right.bind (run row36647Orientation.signs 8 0x432040a8328782a6a08382738073438243728742a342a0427042873240518041324086a982a943a87496927698649254a052874250427691a961a36140515021312086a981a982a642a6a465a16571652165986495646154637276913270)) = box36647_15_gram1165_run0 := by decide +kernel

private def box36647_15_gram1165_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1165_run0.bind (run row36647Orientation.signs 8 0x432040a8328782a6a08382738073438243728742a342a0427042873240518041324086a982a943a87496927698649254a052874250427691a961a36140515021312086a981a982a642a6a465a165))).map Grid.toRows)
private def box36647_15_gram1165_run8 : Option (Grid 11) := box36647_15_gram1165_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1165_run8_eq : (box36647_15_gram1165_run0.bind (run row36647Orientation.signs 8 0x432040a8328782a6a08382738073438243728742a342a0427042873240518041324086a982a943a87496927698649254a052874250427691a961a36140515021312086a981a982a642a6a465a165)) = box36647_15_gram1165_run8 := by decide +kernel

private def box36647_15_gram1165_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1165_run8.bind (run row36647Orientation.signs 8 0x432040a8328782a6a08382738073438243728742a342a0427042873240518041324086a982a943a87496927698649254a052874250427691a961a3614051))).map Grid.toRows)
private def box36647_15_gram1165_run16 : Option (Grid 11) := box36647_15_gram1165_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1165_run16_eq : (box36647_15_gram1165_run8.bind (run row36647Orientation.signs 8 0x432040a8328782a6a08382738073438243728742a342a0427042873240518041324086a982a943a87496927698649254a052874250427691a961a3614051)) = box36647_15_gram1165_run16 := by decide +kernel

private def box36647_15_gram1165_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1165_run16.bind (run row36647Orientation.signs 8 0x432040a8328782a6a08382738073438243728742a342a0427042873240518041324086a982a943a8749692769864))).map Grid.toRows)
private def box36647_15_gram1165_run24 : Option (Grid 11) := box36647_15_gram1165_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1165_run24_eq : (box36647_15_gram1165_run16.bind (run row36647Orientation.signs 8 0x432040a8328782a6a08382738073438243728742a342a0427042873240518041324086a982a943a8749692769864)) = box36647_15_gram1165_run24 := by decide +kernel

private def box36647_15_gram1165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1165_run24.bind (run row36647Orientation.signs 8 0x432040a8328782a6a08382738073438243728742a342a042704287324051))).map Grid.toRows)
private def box36647_15_gram1165_run32 : Option (Grid 11) := box36647_15_gram1165_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1165_run32_eq : (box36647_15_gram1165_run24.bind (run row36647Orientation.signs 8 0x432040a8328782a6a08382738073438243728742a342a042704287324051)) = box36647_15_gram1165_run32 := by decide +kernel

private def box36647_15_gram1165_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1165_run32.bind (run row36647Orientation.signs 7 0x432040a8328782a6a08382738073))).map Grid.toRows)
private def box36647_15_gram1165_run40 : Option (Grid 11) := box36647_15_gram1165_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1165_run40_eq : (box36647_15_gram1165_run32.bind (run row36647Orientation.signs 7 0x432040a8328782a6a08382738073)) = box36647_15_gram1165_run40 := by decide +kernel

private theorem box36647_15_gram1165_run : box36647_15_gram1163_right.bind (run row36647Orientation.signs 47 0x432040a8328782a6a08382738073438243728742a342a0427042873240518041324086a982a943a87496927698649254a052874250427691a961a36140515021312086a981a982a642a6a465a16571652165986495646154637276913270) = box36647_15_gram1165_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x432040a8328782a6a08382738073438243728742a342a0427042873240518041324086a982a943a87496927698649254a052874250427691a961a36140515021312086a981a982a642a6a465a16571652165986495646154637276913270 box36647_15_gram1165_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x432040a8328782a6a08382738073438243728742a342a0427042873240518041324086a982a943a87496927698649254a052874250427691a961a36140515021312086a981a982a642a6a465a165 box36647_15_gram1165_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x432040a8328782a6a08382738073438243728742a342a0427042873240518041324086a982a943a87496927698649254a052874250427691a961a3614051 box36647_15_gram1165_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x432040a8328782a6a08382738073438243728742a342a0427042873240518041324086a982a943a8749692769864 box36647_15_gram1165_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x432040a8328782a6a08382738073438243728742a342a042704287324051 box36647_15_gram1165_run32_eq (box36647_15_gram1165_run40_eq)))))

def box36647_15_gram1165 : Tree 11 := .close 47 0x432040a8328782a6a08382738073438243728742a342a0427042873240518041324086a982a943a87496927698649254a052874250427691a961a36140515021312086a981a982a642a6a465a16571652165986495646154637276913270
private theorem box36647_15_gram1165_checked : box36647_15_gram1165.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1163_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1165_run (by decide +kernel)

def box36647_15_gram1163 : Tree 11 := .split 38 0x71547496704276917154749676914051715474965042769171547492927672a5a765a7917691715474967691a9614051925491547154502142a6a4657465a165216595648654825461544251 4 6 (-194956254764688) box36647_15_gram1164 box36647_15_gram1165
private theorem box36647_15_gram1163_checked : box36647_15_gram1163.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1159_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1163_run box36647_15_gram1163_left_eq box36647_15_gram1163_right_eq box36647_15_gram1164_checked box36647_15_gram1165_checked

def box36647_15_gram1159 : Tree 11 := .split 6 0x769490517465a26571656152 4 5 (109005771662428) box36647_15_gram1160 box36647_15_gram1163
private theorem box36647_15_gram1159_checked : box36647_15_gram1159.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1158_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1159_run box36647_15_gram1159_left_eq box36647_15_gram1159_right_eq box36647_15_gram1160_checked box36647_15_gram1163_checked

private def box36647_15_gram1166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1158_right.bind (run row36647Orientation.signs 8 0x8274428382734372874287327432321043a831977154749293a872a5a765a342a7917691a961324043a8915471547492a3423240927672a5769443829562a74243a87496927672a57694a742a34243a874967694a34240513120749692a4769421544372504282a642a6a4657465a2657165956486546152))).map Grid.toRows)
private def box36647_15_gram1166_run0 : Option (Grid 11) := box36647_15_gram1166_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1166_run0_eq : (box36647_15_gram1158_right.bind (run row36647Orientation.signs 8 0x8274428382734372874287327432321043a831977154749293a872a5a765a342a7917691a961324043a8915471547492a3423240927672a5769443829562a74243a87496927672a57694a742a34243a874967694a34240513120749692a4769421544372504282a642a6a4657465a2657165956486546152)) = box36647_15_gram1166_run0 := by decide +kernel

private def box36647_15_gram1166_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1166_run0.bind (run row36647Orientation.signs 8 0x8274428382734372874287327432321043a831977154749293a872a5a765a342a7917691a961324043a8915471547492a3423240927672a5769443829562a74243a87496927672a57694a742a34243a874967694a34240513120749692a4769421544372504282a6))).map Grid.toRows)
private def box36647_15_gram1166_run8 : Option (Grid 11) := box36647_15_gram1166_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1166_run8_eq : (box36647_15_gram1166_run0.bind (run row36647Orientation.signs 8 0x8274428382734372874287327432321043a831977154749293a872a5a765a342a7917691a961324043a8915471547492a3423240927672a5769443829562a74243a87496927672a57694a742a34243a874967694a34240513120749692a4769421544372504282a6)) = box36647_15_gram1166_run8 := by decide +kernel

private def box36647_15_gram1166_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1166_run8.bind (run row36647Orientation.signs 8 0x8274428382734372874287327432321043a831977154749293a872a5a765a342a7917691a961324043a8915471547492a3423240927672a5769443829562a74243a87496927672a57694a742a34243a874967694a3424051))).map Grid.toRows)
private def box36647_15_gram1166_run16 : Option (Grid 11) := box36647_15_gram1166_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1166_run16_eq : (box36647_15_gram1166_run8.bind (run row36647Orientation.signs 8 0x8274428382734372874287327432321043a831977154749293a872a5a765a342a7917691a961324043a8915471547492a3423240927672a5769443829562a74243a87496927672a57694a742a34243a874967694a3424051)) = box36647_15_gram1166_run16 := by decide +kernel

private def box36647_15_gram1166_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1166_run16.bind (run row36647Orientation.signs 8 0x8274428382734372874287327432321043a831977154749293a872a5a765a342a7917691a961324043a8915471547492a3423240927672a5769443829562a74243a87496927672a5))).map Grid.toRows)
private def box36647_15_gram1166_run24 : Option (Grid 11) := box36647_15_gram1166_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1166_run24_eq : (box36647_15_gram1166_run16.bind (run row36647Orientation.signs 8 0x8274428382734372874287327432321043a831977154749293a872a5a765a342a7917691a961324043a8915471547492a3423240927672a5769443829562a74243a87496927672a5)) = box36647_15_gram1166_run24 := by decide +kernel

private def box36647_15_gram1166_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1166_run24.bind (run row36647Orientation.signs 8 0x8274428382734372874287327432321043a831977154749293a872a5a765a342a7917691a961324043a8915471547492a3423240927672a5))).map Grid.toRows)
private def box36647_15_gram1166_run32 : Option (Grid 11) := box36647_15_gram1166_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1166_run32_eq : (box36647_15_gram1166_run24.bind (run row36647Orientation.signs 8 0x8274428382734372874287327432321043a831977154749293a872a5a765a342a7917691a961324043a8915471547492a3423240927672a5)) = box36647_15_gram1166_run32 := by decide +kernel

private def box36647_15_gram1166_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1166_run32.bind (run row36647Orientation.signs 8 0x8274428382734372874287327432321043a831977154749293a872a5a765a342a7917691a9613240))).map Grid.toRows)
private def box36647_15_gram1166_run40 : Option (Grid 11) := box36647_15_gram1166_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1166_run40_eq : (box36647_15_gram1166_run32.bind (run row36647Orientation.signs 8 0x8274428382734372874287327432321043a831977154749293a872a5a765a342a7917691a9613240)) = box36647_15_gram1166_run40 := by decide +kernel

private def box36647_15_gram1166_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1166_run40.bind (run row36647Orientation.signs 8 0x8274428382734372874287327432321043a8319771547492))).map Grid.toRows)
private def box36647_15_gram1166_run48 : Option (Grid 11) := box36647_15_gram1166_run48Rows.map Grid.ofRows
private theorem box36647_15_gram1166_run48_eq : (box36647_15_gram1166_run40.bind (run row36647Orientation.signs 8 0x8274428382734372874287327432321043a8319771547492)) = box36647_15_gram1166_run48 := by decide +kernel

private def box36647_15_gram1166_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1166_run48.bind (run row36647Orientation.signs 4 0x8274428382734372))).map Grid.toRows)
private def box36647_15_gram1166_run56 : Option (Grid 11) := box36647_15_gram1166_run56Rows.map Grid.ofRows
private theorem box36647_15_gram1166_run56_eq : (box36647_15_gram1166_run48.bind (run row36647Orientation.signs 4 0x8274428382734372)) = box36647_15_gram1166_run56 := by decide +kernel

private theorem box36647_15_gram1166_run : box36647_15_gram1158_right.bind (run row36647Orientation.signs 60 0x8274428382734372874287327432321043a831977154749293a872a5a765a342a7917691a961324043a8915471547492a3423240927672a5769443829562a74243a87496927672a57694a742a34243a874967694a34240513120749692a4769421544372504282a642a6a4657465a2657165956486546152) = box36647_15_gram1166_run56 :=
  run_from_eq row36647Orientation.signs 8 52 0x8274428382734372874287327432321043a831977154749293a872a5a765a342a7917691a961324043a8915471547492a3423240927672a5769443829562a74243a87496927672a57694a742a34243a874967694a34240513120749692a4769421544372504282a642a6a4657465a2657165956486546152 box36647_15_gram1166_run0_eq (run_from_eq row36647Orientation.signs 8 44 0x8274428382734372874287327432321043a831977154749293a872a5a765a342a7917691a961324043a8915471547492a3423240927672a5769443829562a74243a87496927672a57694a742a34243a874967694a34240513120749692a4769421544372504282a6 box36647_15_gram1166_run8_eq (run_from_eq row36647Orientation.signs 8 36 0x8274428382734372874287327432321043a831977154749293a872a5a765a342a7917691a961324043a8915471547492a3423240927672a5769443829562a74243a87496927672a57694a742a34243a874967694a3424051 box36647_15_gram1166_run16_eq (run_from_eq row36647Orientation.signs 8 28 0x8274428382734372874287327432321043a831977154749293a872a5a765a342a7917691a961324043a8915471547492a3423240927672a5769443829562a74243a87496927672a5 box36647_15_gram1166_run24_eq (run_from_eq row36647Orientation.signs 8 20 0x8274428382734372874287327432321043a831977154749293a872a5a765a342a7917691a961324043a8915471547492a3423240927672a5 box36647_15_gram1166_run32_eq (run_from_eq row36647Orientation.signs 8 12 0x8274428382734372874287327432321043a831977154749293a872a5a765a342a7917691a9613240 box36647_15_gram1166_run40_eq (run_from_eq row36647Orientation.signs 8 4 0x8274428382734372874287327432321043a8319771547492 box36647_15_gram1166_run48_eq (box36647_15_gram1166_run56_eq)))))))

def box36647_15_gram1166 : Tree 11 := .close 60 0x8274428382734372874287327432321043a831977154749293a872a5a765a342a7917691a961324043a8915471547492a3423240927672a5769443829562a74243a87496927672a57694a742a34243a874967694a34240513120749692a4769421544372504282a642a6a4657465a2657165956486546152
private theorem box36647_15_gram1166_checked : box36647_15_gram1166.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1158_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1166_run (by decide +kernel)

def box36647_15_gram1158 : Tree 11 := .split 13 0x425161842154425181a921a9a9649154a496a465986495648654 5 6 (90587810997658) box36647_15_gram1159 box36647_15_gram1166
private theorem box36647_15_gram1158_checked : box36647_15_gram1158.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1157_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1158_run box36647_15_gram1158_left_eq box36647_15_gram1158_right_eq box36647_15_gram1159_checked box36647_15_gram1166_checked

private def box36647_15_gram1167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1157_right.bind (run row36647Orientation.signs 8 0x8254425161842154425181a921a66184a964915481a9a465a96498649564))).map Grid.toRows)
private def box36647_15_gram1167_run0 : Option (Grid 11) := box36647_15_gram1167_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1167_run0_eq : (box36647_15_gram1157_right.bind (run row36647Orientation.signs 8 0x8254425161842154425181a921a66184a964915481a9a465a96498649564)) = box36647_15_gram1167_run0 := by decide +kernel

private def box36647_15_gram1167_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1167_run0.bind (run row36647Orientation.signs 7 0x8254425161842154425181a921a6))).map Grid.toRows)
private def box36647_15_gram1167_run8 : Option (Grid 11) := box36647_15_gram1167_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1167_run8_eq : (box36647_15_gram1167_run0.bind (run row36647Orientation.signs 7 0x8254425161842154425181a921a6)) = box36647_15_gram1167_run8 := by decide +kernel

private theorem box36647_15_gram1167_run : box36647_15_gram1157_right.bind (run row36647Orientation.signs 15 0x8254425161842154425181a921a66184a964915481a9a465a96498649564) = box36647_15_gram1167_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x8254425161842154425181a921a66184a964915481a9a465a96498649564 box36647_15_gram1167_run0_eq (box36647_15_gram1167_run8_eq)

private def box36647_15_gram1167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1167_run8 0 0 5 6 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram1167_left : Option (Grid 11) := box36647_15_gram1167_leftRows.map Grid.ofRows
private theorem box36647_15_gram1167_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1167_run8 0 0 5 6 (90587810997658) false = box36647_15_gram1167_left := by decide +kernel

private def box36647_15_gram1167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1167_run8 0 0 5 6 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram1167_right : Option (Grid 11) := box36647_15_gram1167_rightRows.map Grid.ofRows
private theorem box36647_15_gram1167_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1167_run8 0 0 5 6 (90587810997658) true = box36647_15_gram1167_right := by decide +kernel

private def box36647_15_gram1168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1167_left.bind (run row36647Orientation.signs 8 0x87428732321082a6317686757465716576946384827374927482438263724372874287323240312042a6927674924382a4527691324082a943a89276716592a4a361312063727691327071657042769142a6749672a5a7657165a452a7917691a9614051854191545042765174514051502181a982a642a67195a465a265a16571652165956461546152))).map Grid.toRows)
private def box36647_15_gram1168_run0 : Option (Grid 11) := box36647_15_gram1168_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1168_run0_eq : (box36647_15_gram1167_left.bind (run row36647Orientation.signs 8 0x87428732321082a6317686757465716576946384827374927482438263724372874287323240312042a6927674924382a4527691324082a943a89276716592a4a361312063727691327071657042769142a6749672a5a7657165a452a7917691a9614051854191545042765174514051502181a982a642a67195a465a265a16571652165956461546152)) = box36647_15_gram1168_run0 := by decide +kernel

private def box36647_15_gram1168_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1168_run0.bind (run row36647Orientation.signs 8 0x87428732321082a6317686757465716576946384827374927482438263724372874287323240312042a6927674924382a4527691324082a943a89276716592a4a361312063727691327071657042769142a6749672a5a7657165a452a7917691a9614051854191545042765174514051502181a982a642a67195))).map Grid.toRows)
private def box36647_15_gram1168_run8 : Option (Grid 11) := box36647_15_gram1168_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1168_run8_eq : (box36647_15_gram1168_run0.bind (run row36647Orientation.signs 8 0x87428732321082a6317686757465716576946384827374927482438263724372874287323240312042a6927674924382a4527691324082a943a89276716592a4a361312063727691327071657042769142a6749672a5a7657165a452a7917691a9614051854191545042765174514051502181a982a642a67195)) = box36647_15_gram1168_run8 := by decide +kernel

private def box36647_15_gram1168_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1168_run8.bind (run row36647Orientation.signs 8 0x87428732321082a6317686757465716576946384827374927482438263724372874287323240312042a6927674924382a4527691324082a943a89276716592a4a361312063727691327071657042769142a6749672a5a7657165a452a7917691a9614051854191545042))).map Grid.toRows)
private def box36647_15_gram1168_run16 : Option (Grid 11) := box36647_15_gram1168_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1168_run16_eq : (box36647_15_gram1168_run8.bind (run row36647Orientation.signs 8 0x87428732321082a6317686757465716576946384827374927482438263724372874287323240312042a6927674924382a4527691324082a943a89276716592a4a361312063727691327071657042769142a6749672a5a7657165a452a7917691a9614051854191545042)) = box36647_15_gram1168_run16 := by decide +kernel

private def box36647_15_gram1168_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1168_run16.bind (run row36647Orientation.signs 8 0x87428732321082a6317686757465716576946384827374927482438263724372874287323240312042a6927674924382a4527691324082a943a89276716592a4a361312063727691327071657042769142a6749672a5a7657165))).map Grid.toRows)
private def box36647_15_gram1168_run24 : Option (Grid 11) := box36647_15_gram1168_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1168_run24_eq : (box36647_15_gram1168_run16.bind (run row36647Orientation.signs 8 0x87428732321082a6317686757465716576946384827374927482438263724372874287323240312042a6927674924382a4527691324082a943a89276716592a4a361312063727691327071657042769142a6749672a5a7657165)) = box36647_15_gram1168_run24 := by decide +kernel

private def box36647_15_gram1168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1168_run24.bind (run row36647Orientation.signs 8 0x87428732321082a6317686757465716576946384827374927482438263724372874287323240312042a6927674924382a4527691324082a943a89276716592a4a3613120637276913270))).map Grid.toRows)
private def box36647_15_gram1168_run32 : Option (Grid 11) := box36647_15_gram1168_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1168_run32_eq : (box36647_15_gram1168_run24.bind (run row36647Orientation.signs 8 0x87428732321082a6317686757465716576946384827374927482438263724372874287323240312042a6927674924382a4527691324082a943a89276716592a4a3613120637276913270)) = box36647_15_gram1168_run32 := by decide +kernel

private def box36647_15_gram1168_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1168_run32.bind (run row36647Orientation.signs 8 0x87428732321082a6317686757465716576946384827374927482438263724372874287323240312042a6927674924382a4527691324082a943a8))).map Grid.toRows)
private def box36647_15_gram1168_run40 : Option (Grid 11) := box36647_15_gram1168_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1168_run40_eq : (box36647_15_gram1168_run32.bind (run row36647Orientation.signs 8 0x87428732321082a6317686757465716576946384827374927482438263724372874287323240312042a6927674924382a4527691324082a943a8)) = box36647_15_gram1168_run40 := by decide +kernel

private def box36647_15_gram1168_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1168_run40.bind (run row36647Orientation.signs 8 0x87428732321082a6317686757465716576946384827374927482438263724372874287323240312042a6))).map Grid.toRows)
private def box36647_15_gram1168_run48 : Option (Grid 11) := box36647_15_gram1168_run48Rows.map Grid.ofRows
private theorem box36647_15_gram1168_run48_eq : (box36647_15_gram1168_run40.bind (run row36647Orientation.signs 8 0x87428732321082a6317686757465716576946384827374927482438263724372874287323240312042a6)) = box36647_15_gram1168_run48 := by decide +kernel

private def box36647_15_gram1168_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1168_run48.bind (run row36647Orientation.signs 8 0x87428732321082a6317686757465716576946384827374927482))).map Grid.toRows)
private def box36647_15_gram1168_run56 : Option (Grid 11) := box36647_15_gram1168_run56Rows.map Grid.ofRows
private theorem box36647_15_gram1168_run56_eq : (box36647_15_gram1168_run48.bind (run row36647Orientation.signs 8 0x87428732321082a6317686757465716576946384827374927482)) = box36647_15_gram1168_run56 := by decide +kernel

private def box36647_15_gram1168_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1168_run56.bind (run row36647Orientation.signs 5 0x87428732321082a63176))).map Grid.toRows)
private def box36647_15_gram1168_run64 : Option (Grid 11) := box36647_15_gram1168_run64Rows.map Grid.ofRows
private theorem box36647_15_gram1168_run64_eq : (box36647_15_gram1168_run56.bind (run row36647Orientation.signs 5 0x87428732321082a63176)) = box36647_15_gram1168_run64 := by decide +kernel

private theorem box36647_15_gram1168_run : box36647_15_gram1167_left.bind (run row36647Orientation.signs 69 0x87428732321082a6317686757465716576946384827374927482438263724372874287323240312042a6927674924382a4527691324082a943a89276716592a4a361312063727691327071657042769142a6749672a5a7657165a452a7917691a9614051854191545042765174514051502181a982a642a67195a465a265a16571652165956461546152) = box36647_15_gram1168_run64 :=
  run_from_eq row36647Orientation.signs 8 61 0x87428732321082a6317686757465716576946384827374927482438263724372874287323240312042a6927674924382a4527691324082a943a89276716592a4a361312063727691327071657042769142a6749672a5a7657165a452a7917691a9614051854191545042765174514051502181a982a642a67195a465a265a16571652165956461546152 box36647_15_gram1168_run0_eq (run_from_eq row36647Orientation.signs 8 53 0x87428732321082a6317686757465716576946384827374927482438263724372874287323240312042a6927674924382a4527691324082a943a89276716592a4a361312063727691327071657042769142a6749672a5a7657165a452a7917691a9614051854191545042765174514051502181a982a642a67195 box36647_15_gram1168_run8_eq (run_from_eq row36647Orientation.signs 8 45 0x87428732321082a6317686757465716576946384827374927482438263724372874287323240312042a6927674924382a4527691324082a943a89276716592a4a361312063727691327071657042769142a6749672a5a7657165a452a7917691a9614051854191545042 box36647_15_gram1168_run16_eq (run_from_eq row36647Orientation.signs 8 37 0x87428732321082a6317686757465716576946384827374927482438263724372874287323240312042a6927674924382a4527691324082a943a89276716592a4a361312063727691327071657042769142a6749672a5a7657165 box36647_15_gram1168_run24_eq (run_from_eq row36647Orientation.signs 8 29 0x87428732321082a6317686757465716576946384827374927482438263724372874287323240312042a6927674924382a4527691324082a943a89276716592a4a3613120637276913270 box36647_15_gram1168_run32_eq (run_from_eq row36647Orientation.signs 8 21 0x87428732321082a6317686757465716576946384827374927482438263724372874287323240312042a6927674924382a4527691324082a943a8 box36647_15_gram1168_run40_eq (run_from_eq row36647Orientation.signs 8 13 0x87428732321082a6317686757465716576946384827374927482438263724372874287323240312042a6 box36647_15_gram1168_run48_eq (run_from_eq row36647Orientation.signs 8 5 0x87428732321082a6317686757465716576946384827374927482 box36647_15_gram1168_run56_eq (box36647_15_gram1168_run64_eq))))))))

def box36647_15_gram1168 : Tree 11 := .close 69 0x87428732321082a6317686757465716576946384827374927482438263724372874287323240312042a6927674924382a4527691324082a943a89276716592a4a361312063727691327071657042769142a6749672a5a7657165a452a7917691a9614051854191545042765174514051502181a982a642a67195a465a265a16571652165956461546152
private theorem box36647_15_gram1168_checked : box36647_15_gram1168.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1167_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1168_run (by decide +kernel)

private def box36647_15_gram1169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1167_right.bind (run row36647Orientation.signs 8 0x43a89154a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34232704372a4527042504274514051502142a6a465a26571652165956461546152))).map Grid.toRows)
private def box36647_15_gram1169_run0 : Option (Grid 11) := box36647_15_gram1169_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1169_run0_eq : (box36647_15_gram1167_right.bind (run row36647Orientation.signs 8 0x43a89154a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34232704372a4527042504274514051502142a6a465a26571652165956461546152)) = box36647_15_gram1169_run0 := by decide +kernel

private def box36647_15_gram1169_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1169_run0.bind (run row36647Orientation.signs 8 0x43a89154a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34232704372a45270425042745140515021))).map Grid.toRows)
private def box36647_15_gram1169_run8 : Option (Grid 11) := box36647_15_gram1169_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1169_run8_eq : (box36647_15_gram1169_run0.bind (run row36647Orientation.signs 8 0x43a89154a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34232704372a45270425042745140515021)) = box36647_15_gram1169_run8 := by decide +kernel

private def box36647_15_gram1169_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1169_run8.bind (run row36647Orientation.signs 8 0x43a89154a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a342))).map Grid.toRows)
private def box36647_15_gram1169_run16 : Option (Grid 11) := box36647_15_gram1169_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1169_run16_eq : (box36647_15_gram1169_run8.bind (run row36647Orientation.signs 8 0x43a89154a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a342)) = box36647_15_gram1169_run16 := by decide +kernel

private def box36647_15_gram1169_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1169_run16.bind (run row36647Orientation.signs 8 0x43a89154a34243a8a34243a8a34243a8a34243a8a34243a8a342))).map Grid.toRows)
private def box36647_15_gram1169_run24 : Option (Grid 11) := box36647_15_gram1169_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1169_run24_eq : (box36647_15_gram1169_run16.bind (run row36647Orientation.signs 8 0x43a89154a34243a8a34243a8a34243a8a34243a8a34243a8a342)) = box36647_15_gram1169_run24 := by decide +kernel

private def box36647_15_gram1169_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1169_run24.bind (run row36647Orientation.signs 5 0x43a89154a34243a8a342))).map Grid.toRows)
private def box36647_15_gram1169_run32 : Option (Grid 11) := box36647_15_gram1169_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1169_run32_eq : (box36647_15_gram1169_run24.bind (run row36647Orientation.signs 5 0x43a89154a34243a8a342)) = box36647_15_gram1169_run32 := by decide +kernel

private theorem box36647_15_gram1169_run : box36647_15_gram1167_right.bind (run row36647Orientation.signs 37 0x43a89154a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34232704372a4527042504274514051502142a6a465a26571652165956461546152) = box36647_15_gram1169_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x43a89154a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34232704372a4527042504274514051502142a6a465a26571652165956461546152 box36647_15_gram1169_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x43a89154a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34232704372a45270425042745140515021 box36647_15_gram1169_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x43a89154a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a342 box36647_15_gram1169_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x43a89154a34243a8a34243a8a34243a8a34243a8a34243a8a342 box36647_15_gram1169_run24_eq (box36647_15_gram1169_run32_eq))))

private def box36647_15_gram1169_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1169_run32 0 0 4 5 (109005771662428) false).map Grid.toRows)
private def box36647_15_gram1169_left : Option (Grid 11) := box36647_15_gram1169_leftRows.map Grid.ofRows
private theorem box36647_15_gram1169_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1169_run32 0 0 4 5 (109005771662428) false = box36647_15_gram1169_left := by decide +kernel

private def box36647_15_gram1169_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1169_run32 0 0 4 5 (109005771662428) true).map Grid.toRows)
private def box36647_15_gram1169_right : Option (Grid 11) := box36647_15_gram1169_rightRows.map Grid.ofRows
private theorem box36647_15_gram1169_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1169_run32 0 0 4 5 (109005771662428) true = box36647_15_gram1169_right := by decide +kernel

private def box36647_15_gram1170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1169_left.bind (run row36647Orientation.signs 8 0x9276926576946594957492747654749274828732324043a87496927672a5a342a7917691a96176514051324082a642a67195a465a1659564865482549154a452504242514051))).map Grid.toRows)
private def box36647_15_gram1170_run0 : Option (Grid 11) := box36647_15_gram1170_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1170_run0_eq : (box36647_15_gram1169_left.bind (run row36647Orientation.signs 8 0x9276926576946594957492747654749274828732324043a87496927672a5a342a7917691a96176514051324082a642a67195a465a1659564865482549154a452504242514051)) = box36647_15_gram1170_run0 := by decide +kernel

private def box36647_15_gram1170_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1170_run0.bind (run row36647Orientation.signs 8 0x9276926576946594957492747654749274828732324043a87496927672a5a342a7917691a96176514051324082a642a67195a465a165))).map Grid.toRows)
private def box36647_15_gram1170_run8 : Option (Grid 11) := box36647_15_gram1170_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1170_run8_eq : (box36647_15_gram1170_run0.bind (run row36647Orientation.signs 8 0x9276926576946594957492747654749274828732324043a87496927672a5a342a7917691a96176514051324082a642a67195a465a165)) = box36647_15_gram1170_run8 := by decide +kernel

private def box36647_15_gram1170_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1170_run8.bind (run row36647Orientation.signs 8 0x9276926576946594957492747654749274828732324043a87496927672a5a342a7917691a961))).map Grid.toRows)
private def box36647_15_gram1170_run16 : Option (Grid 11) := box36647_15_gram1170_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1170_run16_eq : (box36647_15_gram1170_run8.bind (run row36647Orientation.signs 8 0x9276926576946594957492747654749274828732324043a87496927672a5a342a7917691a961)) = box36647_15_gram1170_run16 := by decide +kernel

private def box36647_15_gram1170_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1170_run16.bind (run row36647Orientation.signs 8 0x92769265769465949574927476547492748287323240))).map Grid.toRows)
private def box36647_15_gram1170_run24 : Option (Grid 11) := box36647_15_gram1170_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1170_run24_eq : (box36647_15_gram1170_run16.bind (run row36647Orientation.signs 8 0x92769265769465949574927476547492748287323240)) = box36647_15_gram1170_run24 := by decide +kernel

private def box36647_15_gram1170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1170_run24.bind (run row36647Orientation.signs 3 0x927692657694))).map Grid.toRows)
private def box36647_15_gram1170_run32 : Option (Grid 11) := box36647_15_gram1170_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1170_run32_eq : (box36647_15_gram1170_run24.bind (run row36647Orientation.signs 3 0x927692657694)) = box36647_15_gram1170_run32 := by decide +kernel

private theorem box36647_15_gram1170_run : box36647_15_gram1169_left.bind (run row36647Orientation.signs 35 0x9276926576946594957492747654749274828732324043a87496927672a5a342a7917691a96176514051324082a642a67195a465a1659564865482549154a452504242514051) = box36647_15_gram1170_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x9276926576946594957492747654749274828732324043a87496927672a5a342a7917691a96176514051324082a642a67195a465a1659564865482549154a452504242514051 box36647_15_gram1170_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x9276926576946594957492747654749274828732324043a87496927672a5a342a7917691a96176514051324082a642a67195a465a165 box36647_15_gram1170_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x9276926576946594957492747654749274828732324043a87496927672a5a342a7917691a961 box36647_15_gram1170_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x92769265769465949574927476547492748287323240 box36647_15_gram1170_run24_eq (box36647_15_gram1170_run32_eq))))

def box36647_15_gram1170 : Tree 11 := .close 35 0x9276926576946594957492747654749274828732324043a87496927672a5a342a7917691a96176514051324082a642a67195a465a1659564865482549154a452504242514051
private theorem box36647_15_gram1170_checked : box36647_15_gram1170.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1169_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1170_run (by decide +kernel)

private def box36647_15_gram1171_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1169_right.bind (run row36647Orientation.signs 8 0x5184857481747154749274828732324081a97496927672a5a76591544382a7917691a96140515021324082a671954265a16521657694956486548254915461545042956142514051))).map Grid.toRows)
private def box36647_15_gram1171_run0 : Option (Grid 11) := box36647_15_gram1171_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1171_run0_eq : (box36647_15_gram1169_right.bind (run row36647Orientation.signs 8 0x5184857481747154749274828732324081a97496927672a5a76591544382a7917691a96140515021324082a671954265a16521657694956486548254915461545042956142514051)) = box36647_15_gram1171_run0 := by decide +kernel

private def box36647_15_gram1171_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1171_run0.bind (run row36647Orientation.signs 8 0x5184857481747154749274828732324081a97496927672a5a76591544382a7917691a96140515021324082a671954265a165216576949564))).map Grid.toRows)
private def box36647_15_gram1171_run8 : Option (Grid 11) := box36647_15_gram1171_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1171_run8_eq : (box36647_15_gram1171_run0.bind (run row36647Orientation.signs 8 0x5184857481747154749274828732324081a97496927672a5a76591544382a7917691a96140515021324082a671954265a165216576949564)) = box36647_15_gram1171_run8 := by decide +kernel

private def box36647_15_gram1171_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1171_run8.bind (run row36647Orientation.signs 8 0x5184857481747154749274828732324081a97496927672a5a76591544382a7917691a96140515021))).map Grid.toRows)
private def box36647_15_gram1171_run16 : Option (Grid 11) := box36647_15_gram1171_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1171_run16_eq : (box36647_15_gram1171_run8.bind (run row36647Orientation.signs 8 0x5184857481747154749274828732324081a97496927672a5a76591544382a7917691a96140515021)) = box36647_15_gram1171_run16 := by decide +kernel

private def box36647_15_gram1171_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1171_run16.bind (run row36647Orientation.signs 8 0x5184857481747154749274828732324081a97496927672a5))).map Grid.toRows)
private def box36647_15_gram1171_run24 : Option (Grid 11) := box36647_15_gram1171_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1171_run24_eq : (box36647_15_gram1171_run16.bind (run row36647Orientation.signs 8 0x5184857481747154749274828732324081a97496927672a5)) = box36647_15_gram1171_run24 := by decide +kernel

private def box36647_15_gram1171_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1171_run24.bind (run row36647Orientation.signs 4 0x5184857481747154))).map Grid.toRows)
private def box36647_15_gram1171_run32 : Option (Grid 11) := box36647_15_gram1171_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1171_run32_eq : (box36647_15_gram1171_run24.bind (run row36647Orientation.signs 4 0x5184857481747154)) = box36647_15_gram1171_run32 := by decide +kernel

private theorem box36647_15_gram1171_run : box36647_15_gram1169_right.bind (run row36647Orientation.signs 36 0x5184857481747154749274828732324081a97496927672a5a76591544382a7917691a96140515021324082a671954265a16521657694956486548254915461545042956142514051) = box36647_15_gram1171_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x5184857481747154749274828732324081a97496927672a5a76591544382a7917691a96140515021324082a671954265a16521657694956486548254915461545042956142514051 box36647_15_gram1171_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x5184857481747154749274828732324081a97496927672a5a76591544382a7917691a96140515021324082a671954265a165216576949564 box36647_15_gram1171_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x5184857481747154749274828732324081a97496927672a5a76591544382a7917691a96140515021 box36647_15_gram1171_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x5184857481747154749274828732324081a97496927672a5 box36647_15_gram1171_run24_eq (box36647_15_gram1171_run32_eq))))

def box36647_15_gram1171 : Tree 11 := .close 36 0x5184857481747154749274828732324081a97496927672a5a76591544382a7917691a96140515021324082a671954265a16521657694956486548254915461545042956142514051
private theorem box36647_15_gram1171_checked : box36647_15_gram1171.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1169_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1171_run (by decide +kernel)

def box36647_15_gram1169 : Tree 11 := .split 37 0x43a89154a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34243a8a34232704372a4527042504274514051502142a6a465a26571652165956461546152 4 5 (109005771662428) box36647_15_gram1170 box36647_15_gram1171
private theorem box36647_15_gram1169_checked : box36647_15_gram1169.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1167_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1169_run box36647_15_gram1169_left_eq box36647_15_gram1169_right_eq box36647_15_gram1170_checked box36647_15_gram1171_checked

def box36647_15_gram1167 : Tree 11 := .split 15 0x8254425161842154425181a921a66184a964915481a9a465a96498649564 5 6 (90587810997658) box36647_15_gram1168 box36647_15_gram1169
private theorem box36647_15_gram1167_checked : box36647_15_gram1167.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1157_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1167_run box36647_15_gram1167_left_eq box36647_15_gram1167_right_eq box36647_15_gram1168_checked box36647_15_gram1169_checked

def box36647_15_gram1157 : Tree 11 := .split 3 0x915495648654 4 6 (-188816934543098) box36647_15_gram1158 box36647_15_gram1167
theorem box36647_15_gram1157_checked : box36647_15_gram1157.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1156_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1157_run box36647_15_gram1157_left_eq box36647_15_gram1157_right_eq box36647_15_gram1158_checked box36647_15_gram1167_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
