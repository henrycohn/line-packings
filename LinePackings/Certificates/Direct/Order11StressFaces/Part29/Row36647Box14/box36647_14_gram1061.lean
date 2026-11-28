module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box14.Bounds

/-! # Gram checks for row 36647 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_14_gram1061_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1055_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_14_gram1061_run0 : Option (Grid 11) := box36647_14_gram1061_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1061_run0_eq : (box36647_14_gram1055_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_14_gram1061_run0 := by decide +kernel

private theorem box36647_14_gram1061_run : box36647_14_gram1055_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_14_gram1061_run0 :=
  box36647_14_gram1061_run0_eq

private def box36647_14_gram1061_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1061_run0 0 0 4 5 (176009099206376) false).map Grid.toRows)
private def box36647_14_gram1061_left : Option (Grid 11) := box36647_14_gram1061_leftRows.map Grid.ofRows
private theorem box36647_14_gram1061_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1061_run0 0 0 4 5 (176009099206376) false = box36647_14_gram1061_left := by decide +kernel

private def box36647_14_gram1061_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1061_run0 0 0 4 5 (176009099206376) true).map Grid.toRows)
private def box36647_14_gram1061_right : Option (Grid 11) := box36647_14_gram1061_rightRows.map Grid.ofRows
private theorem box36647_14_gram1061_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1061_run0 0 0 4 5 (176009099206376) true = box36647_14_gram1061_right := by decide +kernel

private def box36647_14_gram1062_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1061_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_14_gram1062_run0 : Option (Grid 11) := box36647_14_gram1062_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1062_run0_eq : (box36647_14_gram1061_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_14_gram1062_run0 := by decide +kernel

private theorem box36647_14_gram1062_run : box36647_14_gram1061_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_14_gram1062_run0 :=
  box36647_14_gram1062_run0_eq

private def box36647_14_gram1062_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1062_run0 0 0 4 6 (-176009099206376) false).map Grid.toRows)
private def box36647_14_gram1062_left : Option (Grid 11) := box36647_14_gram1062_leftRows.map Grid.ofRows
private theorem box36647_14_gram1062_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1062_run0 0 0 4 6 (-176009099206376) false = box36647_14_gram1062_left := by decide +kernel

private def box36647_14_gram1062_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1062_run0 0 0 4 6 (-176009099206376) true).map Grid.toRows)
private def box36647_14_gram1062_right : Option (Grid 11) := box36647_14_gram1062_rightRows.map Grid.ofRows
private theorem box36647_14_gram1062_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1062_run0 0 0 4 6 (-176009099206376) true = box36647_14_gram1062_right := by decide +kernel

private def box36647_14_gram1063_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1062_left.bind (run row36647Orientation.signs 8 0x7496769171547496769171547496769121a66184615281a921a9927691a47694a9647154a496746598648654))).map Grid.toRows)
private def box36647_14_gram1063_run0 : Option (Grid 11) := box36647_14_gram1063_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1063_run0_eq : (box36647_14_gram1062_left.bind (run row36647Orientation.signs 8 0x7496769171547496769171547496769121a66184615281a921a9927691a47694a9647154a496746598648654)) = box36647_14_gram1063_run0 := by decide +kernel

private def box36647_14_gram1063_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1063_run0.bind (run row36647Orientation.signs 8 0x7496769171547496769171547496769121a66184615281a921a99276))).map Grid.toRows)
private def box36647_14_gram1063_run8 : Option (Grid 11) := box36647_14_gram1063_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1063_run8_eq : (box36647_14_gram1063_run0.bind (run row36647Orientation.signs 8 0x7496769171547496769171547496769121a66184615281a921a99276)) = box36647_14_gram1063_run8 := by decide +kernel

private def box36647_14_gram1063_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1063_run8.bind (run row36647Orientation.signs 6 0x749676917154749676917154))).map Grid.toRows)
private def box36647_14_gram1063_run16 : Option (Grid 11) := box36647_14_gram1063_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1063_run16_eq : (box36647_14_gram1063_run8.bind (run row36647Orientation.signs 6 0x749676917154749676917154)) = box36647_14_gram1063_run16 := by decide +kernel

private theorem box36647_14_gram1063_run : box36647_14_gram1062_left.bind (run row36647Orientation.signs 22 0x7496769171547496769171547496769121a66184615281a921a9927691a47694a9647154a496746598648654) = box36647_14_gram1063_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x7496769171547496769171547496769121a66184615281a921a9927691a47694a9647154a496746598648654 box36647_14_gram1063_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x7496769171547496769171547496769121a66184615281a921a99276 box36647_14_gram1063_run8_eq (box36647_14_gram1063_run16_eq))

private def box36647_14_gram1063_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1063_run16 0 0 5 6 (77382656350752) false).map Grid.toRows)
private def box36647_14_gram1063_left : Option (Grid 11) := box36647_14_gram1063_leftRows.map Grid.ofRows
private theorem box36647_14_gram1063_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1063_run16 0 0 5 6 (77382656350752) false = box36647_14_gram1063_left := by decide +kernel

private def box36647_14_gram1063_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1063_run16 0 0 5 6 (77382656350752) true).map Grid.toRows)
private def box36647_14_gram1063_right : Option (Grid 11) := box36647_14_gram1063_rightRows.map Grid.ofRows
private theorem box36647_14_gram1063_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1063_run16 0 0 5 6 (77382656350752) true = box36647_14_gram1063_right := by decide +kernel

private def box36647_14_gram1064_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1063_left.bind (run row36647Orientation.signs 8 0x71547496769171547496769191a47154a475a791a961749642a5715476917496715476917496715476917496216571546152769182a621a67465a26571546152))).map Grid.toRows)
private def box36647_14_gram1064_run0 : Option (Grid 11) := box36647_14_gram1064_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1064_run0_eq : (box36647_14_gram1063_left.bind (run row36647Orientation.signs 8 0x71547496769171547496769191a47154a475a791a961749642a5715476917496715476917496715476917496216571546152769182a621a67465a26571546152)) = box36647_14_gram1064_run0 := by decide +kernel

private def box36647_14_gram1064_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1064_run0.bind (run row36647Orientation.signs 8 0x71547496769171547496769191a47154a475a791a961749642a571547691749671547691749671547691749621657154))).map Grid.toRows)
private def box36647_14_gram1064_run8 : Option (Grid 11) := box36647_14_gram1064_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1064_run8_eq : (box36647_14_gram1064_run0.bind (run row36647Orientation.signs 8 0x71547496769171547496769191a47154a475a791a961749642a571547691749671547691749671547691749621657154)) = box36647_14_gram1064_run8 := by decide +kernel

private def box36647_14_gram1064_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1064_run8.bind (run row36647Orientation.signs 8 0x71547496769171547496769191a47154a475a791a961749642a5715476917496))).map Grid.toRows)
private def box36647_14_gram1064_run16 : Option (Grid 11) := box36647_14_gram1064_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1064_run16_eq : (box36647_14_gram1064_run8.bind (run row36647Orientation.signs 8 0x71547496769171547496769191a47154a475a791a961749642a5715476917496)) = box36647_14_gram1064_run16 := by decide +kernel

private def box36647_14_gram1064_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1064_run16.bind (run row36647Orientation.signs 8 0x71547496769171547496769191a47154))).map Grid.toRows)
private def box36647_14_gram1064_run24 : Option (Grid 11) := box36647_14_gram1064_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1064_run24_eq : (box36647_14_gram1064_run16.bind (run row36647Orientation.signs 8 0x71547496769171547496769191a47154)) = box36647_14_gram1064_run24 := by decide +kernel

private theorem box36647_14_gram1064_run : box36647_14_gram1063_left.bind (run row36647Orientation.signs 32 0x71547496769171547496769191a47154a475a791a961749642a5715476917496715476917496715476917496216571546152769182a621a67465a26571546152) = box36647_14_gram1064_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x71547496769171547496769191a47154a475a791a961749642a5715476917496715476917496715476917496216571546152769182a621a67465a26571546152 box36647_14_gram1064_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x71547496769171547496769191a47154a475a791a961749642a571547691749671547691749671547691749621657154 box36647_14_gram1064_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x71547496769171547496769191a47154a475a791a961749642a5715476917496 box36647_14_gram1064_run16_eq (box36647_14_gram1064_run24_eq)))

private def box36647_14_gram1064_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1064_run24 0 0 4 5 (163680793849423) false).map Grid.toRows)
private def box36647_14_gram1064_left : Option (Grid 11) := box36647_14_gram1064_leftRows.map Grid.ofRows
private theorem box36647_14_gram1064_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1064_run24 0 0 4 5 (163680793849423) false = box36647_14_gram1064_left := by decide +kernel

private def box36647_14_gram1064_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1064_run24 0 0 4 5 (163680793849423) true).map Grid.toRows)
private def box36647_14_gram1064_right : Option (Grid 11) := box36647_14_gram1064_rightRows.map Grid.ofRows
private theorem box36647_14_gram1064_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1064_run24 0 0 4 5 (163680793849423) true = box36647_14_gram1064_right := by decide +kernel

private def box36647_14_gram1065_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1064_left.bind (run row36647Orientation.signs 8 0x74967685873274327691321064a943a8317642a57285a47571547482a34287327691321063a843a874963176a475715474826372a34287327691324063a871544382a3423240749643827691324043a8a38571544051854150413270749691a481a482545342704250427691a961425140515041312042a5a475a7652165618481547154504276914251))).map Grid.toRows)
private def box36647_14_gram1065_run0 : Option (Grid 11) := box36647_14_gram1065_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1065_run0_eq : (box36647_14_gram1064_left.bind (run row36647Orientation.signs 8 0x74967685873274327691321064a943a8317642a57285a47571547482a34287327691321063a843a874963176a475715474826372a34287327691324063a871544382a3423240749643827691324043a8a38571544051854150413270749691a481a482545342704250427691a961425140515041312042a5a475a7652165618481547154504276914251)) = box36647_14_gram1065_run0 := by decide +kernel

private def box36647_14_gram1065_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1065_run0.bind (run row36647Orientation.signs 8 0x74967685873274327691321064a943a8317642a57285a47571547482a34287327691321063a843a874963176a475715474826372a34287327691324063a871544382a3423240749643827691324043a8a38571544051854150413270749691a481a482545342704250427691a961425140515041312042a5a475))).map Grid.toRows)
private def box36647_14_gram1065_run8 : Option (Grid 11) := box36647_14_gram1065_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1065_run8_eq : (box36647_14_gram1065_run0.bind (run row36647Orientation.signs 8 0x74967685873274327691321064a943a8317642a57285a47571547482a34287327691321063a843a874963176a475715474826372a34287327691324063a871544382a3423240749643827691324043a8a38571544051854150413270749691a481a482545342704250427691a961425140515041312042a5a475)) = box36647_14_gram1065_run8 := by decide +kernel

private def box36647_14_gram1065_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1065_run8.bind (run row36647Orientation.signs 8 0x74967685873274327691321064a943a8317642a57285a47571547482a34287327691321063a843a874963176a475715474826372a34287327691324063a871544382a3423240749643827691324043a8a38571544051854150413270749691a481a48254534270425042))).map Grid.toRows)
private def box36647_14_gram1065_run16 : Option (Grid 11) := box36647_14_gram1065_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1065_run16_eq : (box36647_14_gram1065_run8.bind (run row36647Orientation.signs 8 0x74967685873274327691321064a943a8317642a57285a47571547482a34287327691321063a843a874963176a475715474826372a34287327691324063a871544382a3423240749643827691324043a8a38571544051854150413270749691a481a48254534270425042)) = box36647_14_gram1065_run16 := by decide +kernel

private def box36647_14_gram1065_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1065_run16.bind (run row36647Orientation.signs 8 0x74967685873274327691321064a943a8317642a57285a47571547482a34287327691321063a843a874963176a475715474826372a34287327691324063a871544382a3423240749643827691324043a8a3857154405185415041))).map Grid.toRows)
private def box36647_14_gram1065_run24 : Option (Grid 11) := box36647_14_gram1065_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1065_run24_eq : (box36647_14_gram1065_run16.bind (run row36647Orientation.signs 8 0x74967685873274327691321064a943a8317642a57285a47571547482a34287327691321063a843a874963176a475715474826372a34287327691324063a871544382a3423240749643827691324043a8a3857154405185415041)) = box36647_14_gram1065_run24 := by decide +kernel

private def box36647_14_gram1065_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1065_run24.bind (run row36647Orientation.signs 8 0x74967685873274327691321064a943a8317642a57285a47571547482a34287327691321063a843a874963176a475715474826372a34287327691324063a871544382a342324074964382))).map Grid.toRows)
private def box36647_14_gram1065_run32 : Option (Grid 11) := box36647_14_gram1065_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1065_run32_eq : (box36647_14_gram1065_run24.bind (run row36647Orientation.signs 8 0x74967685873274327691321064a943a8317642a57285a47571547482a34287327691321063a843a874963176a475715474826372a34287327691324063a871544382a342324074964382)) = box36647_14_gram1065_run32 := by decide +kernel

private def box36647_14_gram1065_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1065_run32.bind (run row36647Orientation.signs 8 0x74967685873274327691321064a943a8317642a57285a47571547482a34287327691321063a843a874963176a475715474826372a34287327691))).map Grid.toRows)
private def box36647_14_gram1065_run40 : Option (Grid 11) := box36647_14_gram1065_run40Rows.map Grid.ofRows
private theorem box36647_14_gram1065_run40_eq : (box36647_14_gram1065_run32.bind (run row36647Orientation.signs 8 0x74967685873274327691321064a943a8317642a57285a47571547482a34287327691321063a843a874963176a475715474826372a34287327691)) = box36647_14_gram1065_run40 := by decide +kernel

private def box36647_14_gram1065_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1065_run40.bind (run row36647Orientation.signs 8 0x74967685873274327691321064a943a8317642a57285a47571547482a34287327691321063a843a87496))).map Grid.toRows)
private def box36647_14_gram1065_run48 : Option (Grid 11) := box36647_14_gram1065_run48Rows.map Grid.ofRows
private theorem box36647_14_gram1065_run48_eq : (box36647_14_gram1065_run40.bind (run row36647Orientation.signs 8 0x74967685873274327691321064a943a8317642a57285a47571547482a34287327691321063a843a87496)) = box36647_14_gram1065_run48 := by decide +kernel

private def box36647_14_gram1065_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1065_run48.bind (run row36647Orientation.signs 8 0x74967685873274327691321064a943a8317642a57285a4757154))).map Grid.toRows)
private def box36647_14_gram1065_run56 : Option (Grid 11) := box36647_14_gram1065_run56Rows.map Grid.ofRows
private theorem box36647_14_gram1065_run56_eq : (box36647_14_gram1065_run48.bind (run row36647Orientation.signs 8 0x74967685873274327691321064a943a8317642a57285a4757154)) = box36647_14_gram1065_run56 := by decide +kernel

private def box36647_14_gram1065_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1065_run56.bind (run row36647Orientation.signs 5 0x74967685873274327691))).map Grid.toRows)
private def box36647_14_gram1065_run64 : Option (Grid 11) := box36647_14_gram1065_run64Rows.map Grid.ofRows
private theorem box36647_14_gram1065_run64_eq : (box36647_14_gram1065_run56.bind (run row36647Orientation.signs 5 0x74967685873274327691)) = box36647_14_gram1065_run64 := by decide +kernel

private theorem box36647_14_gram1065_run : box36647_14_gram1064_left.bind (run row36647Orientation.signs 69 0x74967685873274327691321064a943a8317642a57285a47571547482a34287327691321063a843a874963176a475715474826372a34287327691324063a871544382a3423240749643827691324043a8a38571544051854150413270749691a481a482545342704250427691a961425140515041312042a5a475a7652165618481547154504276914251) = box36647_14_gram1065_run64 :=
  run_from_eq row36647Orientation.signs 8 61 0x74967685873274327691321064a943a8317642a57285a47571547482a34287327691321063a843a874963176a475715474826372a34287327691324063a871544382a3423240749643827691324043a8a38571544051854150413270749691a481a482545342704250427691a961425140515041312042a5a475a7652165618481547154504276914251 box36647_14_gram1065_run0_eq (run_from_eq row36647Orientation.signs 8 53 0x74967685873274327691321064a943a8317642a57285a47571547482a34287327691321063a843a874963176a475715474826372a34287327691324063a871544382a3423240749643827691324043a8a38571544051854150413270749691a481a482545342704250427691a961425140515041312042a5a475 box36647_14_gram1065_run8_eq (run_from_eq row36647Orientation.signs 8 45 0x74967685873274327691321064a943a8317642a57285a47571547482a34287327691321063a843a874963176a475715474826372a34287327691324063a871544382a3423240749643827691324043a8a38571544051854150413270749691a481a48254534270425042 box36647_14_gram1065_run16_eq (run_from_eq row36647Orientation.signs 8 37 0x74967685873274327691321064a943a8317642a57285a47571547482a34287327691321063a843a874963176a475715474826372a34287327691324063a871544382a3423240749643827691324043a8a3857154405185415041 box36647_14_gram1065_run24_eq (run_from_eq row36647Orientation.signs 8 29 0x74967685873274327691321064a943a8317642a57285a47571547482a34287327691321063a843a874963176a475715474826372a34287327691324063a871544382a342324074964382 box36647_14_gram1065_run32_eq (run_from_eq row36647Orientation.signs 8 21 0x74967685873274327691321064a943a8317642a57285a47571547482a34287327691321063a843a874963176a475715474826372a34287327691 box36647_14_gram1065_run40_eq (run_from_eq row36647Orientation.signs 8 13 0x74967685873274327691321064a943a8317642a57285a47571547482a34287327691321063a843a87496 box36647_14_gram1065_run48_eq (run_from_eq row36647Orientation.signs 8 5 0x74967685873274327691321064a943a8317642a57285a4757154 box36647_14_gram1065_run56_eq (box36647_14_gram1065_run64_eq))))))))

def box36647_14_gram1065 : Tree 11 := .close 69 0x74967685873274327691321064a943a8317642a57285a47571547482a34287327691321063a843a874963176a475715474826372a34287327691324063a871544382a3423240749643827691324043a8a38571544051854150413270749691a481a482545342704250427691a961425140515041312042a5a475a7652165618481547154504276914251
private theorem box36647_14_gram1065_checked : box36647_14_gram1065.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1064_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1065_run (by decide +kernel)

private def box36647_14_gram1066_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1064_right.bind (run row36647Orientation.signs 1 0xa054))).map Grid.toRows)
private def box36647_14_gram1066_run0 : Option (Grid 11) := box36647_14_gram1066_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1066_run0_eq : (box36647_14_gram1064_right.bind (run row36647Orientation.signs 1 0xa054)) = box36647_14_gram1066_run0 := by decide +kernel

private theorem box36647_14_gram1066_run : box36647_14_gram1064_right.bind (run row36647Orientation.signs 1 0xa054) = box36647_14_gram1066_run0 :=
  box36647_14_gram1066_run0_eq

def box36647_14_gram1066 : Tree 11 := .close 1 0xa054
private theorem box36647_14_gram1066_checked : box36647_14_gram1066.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1064_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1066_run (by decide +kernel)

def box36647_14_gram1064 : Tree 11 := .split 32 0x71547496769171547496769191a47154a475a791a961749642a5715476917496715476917496715476917496216571546152769182a621a67465a26571546152 4 5 (163680793849423) box36647_14_gram1065 box36647_14_gram1066
private theorem box36647_14_gram1064_checked : box36647_14_gram1064.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1063_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1064_run box36647_14_gram1064_left_eq box36647_14_gram1064_right_eq box36647_14_gram1065_checked box36647_14_gram1066_checked

private def box36647_14_gram1067_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1063_right.bind (run row36647Orientation.signs 1 0xa654))).map Grid.toRows)
private def box36647_14_gram1067_run0 : Option (Grid 11) := box36647_14_gram1067_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1067_run0_eq : (box36647_14_gram1063_right.bind (run row36647Orientation.signs 1 0xa654)) = box36647_14_gram1067_run0 := by decide +kernel

private theorem box36647_14_gram1067_run : box36647_14_gram1063_right.bind (run row36647Orientation.signs 1 0xa654) = box36647_14_gram1067_run0 :=
  box36647_14_gram1067_run0_eq

def box36647_14_gram1067 : Tree 11 := .close 1 0xa654
private theorem box36647_14_gram1067_checked : box36647_14_gram1067.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1063_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1067_run (by decide +kernel)

def box36647_14_gram1063 : Tree 11 := .split 22 0x7496769171547496769171547496769121a66184615281a921a9927691a47694a9647154a496746598648654 5 6 (77382656350752) box36647_14_gram1064 box36647_14_gram1067
private theorem box36647_14_gram1063_checked : box36647_14_gram1063.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1062_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1063_run box36647_14_gram1063_left_eq box36647_14_gram1063_right_eq box36647_14_gram1064_checked box36647_14_gram1067_checked

private def box36647_14_gram1068_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1062_right.bind (run row36647Orientation.signs 8 0x21a691a46184a96181a991a4a9616184615281a921a9927691a47694a9649864))).map Grid.toRows)
private def box36647_14_gram1068_run0 : Option (Grid 11) := box36647_14_gram1068_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1068_run0_eq : (box36647_14_gram1062_right.bind (run row36647Orientation.signs 8 0x21a691a46184a96181a991a4a9616184615281a921a9927691a47694a9649864)) = box36647_14_gram1068_run0 := by decide +kernel

private def box36647_14_gram1068_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1068_run0.bind (run row36647Orientation.signs 8 0x21a691a46184a96181a991a4a9616184))).map Grid.toRows)
private def box36647_14_gram1068_run8 : Option (Grid 11) := box36647_14_gram1068_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1068_run8_eq : (box36647_14_gram1068_run0.bind (run row36647Orientation.signs 8 0x21a691a46184a96181a991a4a9616184)) = box36647_14_gram1068_run8 := by decide +kernel

private theorem box36647_14_gram1068_run : box36647_14_gram1062_right.bind (run row36647Orientation.signs 16 0x21a691a46184a96181a991a4a9616184615281a921a9927691a47694a9649864) = box36647_14_gram1068_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x21a691a46184a96181a991a4a9616184615281a921a9927691a47694a9649864 box36647_14_gram1068_run0_eq (box36647_14_gram1068_run8_eq)

private def box36647_14_gram1068_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1068_run8 0 0 5 6 (77382656350752) false).map Grid.toRows)
private def box36647_14_gram1068_left : Option (Grid 11) := box36647_14_gram1068_leftRows.map Grid.ofRows
private theorem box36647_14_gram1068_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1068_run8 0 0 5 6 (77382656350752) false = box36647_14_gram1068_left := by decide +kernel

private def box36647_14_gram1068_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1068_run8 0 0 5 6 (77382656350752) true).map Grid.toRows)
private def box36647_14_gram1068_right : Option (Grid 11) := box36647_14_gram1068_rightRows.map Grid.ofRows
private theorem box36647_14_gram1068_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1068_run8 0 0 5 6 (77382656350752) true = box36647_14_gram1068_right := by decide +kernel

private def box36647_14_gram1069_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1068_left.bind (run row36647Orientation.signs 4 0x81a9a961a2656152))).map Grid.toRows)
private def box36647_14_gram1069_run0 : Option (Grid 11) := box36647_14_gram1069_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1069_run0_eq : (box36647_14_gram1068_left.bind (run row36647Orientation.signs 4 0x81a9a961a2656152)) = box36647_14_gram1069_run0 := by decide +kernel

private theorem box36647_14_gram1069_run : box36647_14_gram1068_left.bind (run row36647Orientation.signs 4 0x81a9a961a2656152) = box36647_14_gram1069_run0 :=
  box36647_14_gram1069_run0_eq

private def box36647_14_gram1069_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1069_run0 0 0 4 5 (163680793849423) false).map Grid.toRows)
private def box36647_14_gram1069_left : Option (Grid 11) := box36647_14_gram1069_leftRows.map Grid.ofRows
private theorem box36647_14_gram1069_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1069_run0 0 0 4 5 (163680793849423) false = box36647_14_gram1069_left := by decide +kernel

private def box36647_14_gram1069_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1069_run0 0 0 4 5 (163680793849423) true).map Grid.toRows)
private def box36647_14_gram1069_right : Option (Grid 11) := box36647_14_gram1069_rightRows.map Grid.ofRows
private theorem box36647_14_gram1069_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1069_run0 0 0 4 5 (163680793849423) true = box36647_14_gram1069_right := by decide +kernel

private def box36647_14_gram1070_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1069_left.bind (run row36647Orientation.signs 8 0x7496a4757165504276917451716591a4769142a6a475716591a4769174514051a475716576917451716591a450427691a475716591a476917451a475a76571659154a7917691745195a671657691a9619561425121656184815471547451))).map Grid.toRows)
private def box36647_14_gram1070_run0 : Option (Grid 11) := box36647_14_gram1070_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1070_run0_eq : (box36647_14_gram1069_left.bind (run row36647Orientation.signs 8 0x7496a4757165504276917451716591a4769142a6a475716591a4769174514051a475716576917451716591a450427691a475716591a476917451a475a76571659154a7917691745195a671657691a9619561425121656184815471547451)) = box36647_14_gram1070_run0 := by decide +kernel

private def box36647_14_gram1070_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1070_run0.bind (run row36647Orientation.signs 8 0x7496a4757165504276917451716591a4769142a6a475716591a4769174514051a475716576917451716591a450427691a475716591a476917451a475a76571659154a7917691745195a671657691))).map Grid.toRows)
private def box36647_14_gram1070_run8 : Option (Grid 11) := box36647_14_gram1070_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1070_run8_eq : (box36647_14_gram1070_run0.bind (run row36647Orientation.signs 8 0x7496a4757165504276917451716591a4769142a6a475716591a4769174514051a475716576917451716591a450427691a475716591a476917451a475a76571659154a7917691745195a671657691)) = box36647_14_gram1070_run8 := by decide +kernel

private def box36647_14_gram1070_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1070_run8.bind (run row36647Orientation.signs 8 0x7496a4757165504276917451716591a4769142a6a475716591a4769174514051a475716576917451716591a450427691a475716591a476917451a475a765))).map Grid.toRows)
private def box36647_14_gram1070_run16 : Option (Grid 11) := box36647_14_gram1070_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1070_run16_eq : (box36647_14_gram1070_run8.bind (run row36647Orientation.signs 8 0x7496a4757165504276917451716591a4769142a6a475716591a4769174514051a475716576917451716591a450427691a475716591a476917451a475a765)) = box36647_14_gram1070_run16 := by decide +kernel

private def box36647_14_gram1070_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1070_run16.bind (run row36647Orientation.signs 8 0x7496a4757165504276917451716591a4769142a6a475716591a4769174514051a475716576917451716591a45042))).map Grid.toRows)
private def box36647_14_gram1070_run24 : Option (Grid 11) := box36647_14_gram1070_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1070_run24_eq : (box36647_14_gram1070_run16.bind (run row36647Orientation.signs 8 0x7496a4757165504276917451716591a4769142a6a475716591a4769174514051a475716576917451716591a45042)) = box36647_14_gram1070_run24 := by decide +kernel

private def box36647_14_gram1070_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1070_run24.bind (run row36647Orientation.signs 8 0x7496a4757165504276917451716591a4769142a6a475716591a476917451))).map Grid.toRows)
private def box36647_14_gram1070_run32 : Option (Grid 11) := box36647_14_gram1070_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1070_run32_eq : (box36647_14_gram1070_run24.bind (run row36647Orientation.signs 8 0x7496a4757165504276917451716591a4769142a6a475716591a476917451)) = box36647_14_gram1070_run32 := by decide +kernel

private def box36647_14_gram1070_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1070_run32.bind (run row36647Orientation.signs 7 0x7496a47571655042769174517165))).map Grid.toRows)
private def box36647_14_gram1070_run40 : Option (Grid 11) := box36647_14_gram1070_run40Rows.map Grid.ofRows
private theorem box36647_14_gram1070_run40_eq : (box36647_14_gram1070_run32.bind (run row36647Orientation.signs 7 0x7496a47571655042769174517165)) = box36647_14_gram1070_run40 := by decide +kernel

private theorem box36647_14_gram1070_run : box36647_14_gram1069_left.bind (run row36647Orientation.signs 47 0x7496a4757165504276917451716591a4769142a6a475716591a4769174514051a475716576917451716591a450427691a475716591a476917451a475a76571659154a7917691745195a671657691a9619561425121656184815471547451) = box36647_14_gram1070_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x7496a4757165504276917451716591a4769142a6a475716591a4769174514051a475716576917451716591a450427691a475716591a476917451a475a76571659154a7917691745195a671657691a9619561425121656184815471547451 box36647_14_gram1070_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x7496a4757165504276917451716591a4769142a6a475716591a4769174514051a475716576917451716591a450427691a475716591a476917451a475a76571659154a7917691745195a671657691 box36647_14_gram1070_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x7496a4757165504276917451716591a4769142a6a475716591a4769174514051a475716576917451716591a450427691a475716591a476917451a475a765 box36647_14_gram1070_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x7496a4757165504276917451716591a4769142a6a475716591a4769174514051a475716576917451716591a45042 box36647_14_gram1070_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x7496a4757165504276917451716591a4769142a6a475716591a476917451 box36647_14_gram1070_run32_eq (box36647_14_gram1070_run40_eq)))))

private def box36647_14_gram1070_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1070_run40 0 0 4 6 (-163680793849423) false).map Grid.toRows)
private def box36647_14_gram1070_left : Option (Grid 11) := box36647_14_gram1070_leftRows.map Grid.ofRows
private theorem box36647_14_gram1070_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1070_run40 0 0 4 6 (-163680793849423) false = box36647_14_gram1070_left := by decide +kernel

private def box36647_14_gram1070_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1070_run40 0 0 4 6 (-163680793849423) true).map Grid.toRows)
private def box36647_14_gram1070_right : Option (Grid 11) := box36647_14_gram1070_rightRows.map Grid.ofRows
private theorem box36647_14_gram1070_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1070_run40 0 0 4 6 (-163680793849423) true = box36647_14_gram1070_right := by decide +kernel

private def box36647_14_gram1071_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1070_left.bind (run row36647Orientation.signs 8 0x428782a6749676858675873232103176638563723210537631766385534276918541321081a963a842a63176a385a475716591a4637253427691a9617451854132403120431081a963a842a6a385a475716591a453427691a9617451405185413270312081a9a475716591a4704250427691a9617451425140515021327082a642a6a4967496a4757165216591a461849864865470427691745140515041))).map Grid.toRows)
private def box36647_14_gram1071_run0 : Option (Grid 11) := box36647_14_gram1071_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1071_run0_eq : (box36647_14_gram1070_left.bind (run row36647Orientation.signs 8 0x428782a6749676858675873232103176638563723210537631766385534276918541321081a963a842a63176a385a475716591a4637253427691a9617451854132403120431081a963a842a6a385a475716591a453427691a9617451405185413270312081a9a475716591a4704250427691a9617451425140515021327082a642a6a4967496a4757165216591a461849864865470427691745140515041)) = box36647_14_gram1071_run0 := by decide +kernel

private def box36647_14_gram1071_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1071_run0.bind (run row36647Orientation.signs 8 0x428782a6749676858675873232103176638563723210537631766385534276918541321081a963a842a63176a385a475716591a4637253427691a9617451854132403120431081a963a842a6a385a475716591a453427691a9617451405185413270312081a9a475716591a4704250427691a9617451425140515021327082a642a6a4967496a4757165216591a4))).map Grid.toRows)
private def box36647_14_gram1071_run8 : Option (Grid 11) := box36647_14_gram1071_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1071_run8_eq : (box36647_14_gram1071_run0.bind (run row36647Orientation.signs 8 0x428782a6749676858675873232103176638563723210537631766385534276918541321081a963a842a63176a385a475716591a4637253427691a9617451854132403120431081a963a842a6a385a475716591a453427691a9617451405185413270312081a9a475716591a4704250427691a9617451425140515021327082a642a6a4967496a4757165216591a4)) = box36647_14_gram1071_run8 := by decide +kernel

private def box36647_14_gram1071_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1071_run8.bind (run row36647Orientation.signs 8 0x428782a6749676858675873232103176638563723210537631766385534276918541321081a963a842a63176a385a475716591a4637253427691a9617451854132403120431081a963a842a6a385a475716591a453427691a9617451405185413270312081a9a475716591a4704250427691a96174514251405150213270))).map Grid.toRows)
private def box36647_14_gram1071_run16 : Option (Grid 11) := box36647_14_gram1071_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1071_run16_eq : (box36647_14_gram1071_run8.bind (run row36647Orientation.signs 8 0x428782a6749676858675873232103176638563723210537631766385534276918541321081a963a842a63176a385a475716591a4637253427691a9617451854132403120431081a963a842a6a385a475716591a453427691a9617451405185413270312081a9a475716591a4704250427691a96174514251405150213270)) = box36647_14_gram1071_run16 := by decide +kernel

private def box36647_14_gram1071_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1071_run16.bind (run row36647Orientation.signs 8 0x428782a6749676858675873232103176638563723210537631766385534276918541321081a963a842a63176a385a475716591a4637253427691a9617451854132403120431081a963a842a6a385a475716591a453427691a9617451405185413270312081a9a475716591a47042))).map Grid.toRows)
private def box36647_14_gram1071_run24 : Option (Grid 11) := box36647_14_gram1071_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1071_run24_eq : (box36647_14_gram1071_run16.bind (run row36647Orientation.signs 8 0x428782a6749676858675873232103176638563723210537631766385534276918541321081a963a842a63176a385a475716591a4637253427691a9617451854132403120431081a963a842a6a385a475716591a453427691a9617451405185413270312081a9a475716591a47042)) = box36647_14_gram1071_run24 := by decide +kernel

private def box36647_14_gram1071_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1071_run24.bind (run row36647Orientation.signs 8 0x428782a6749676858675873232103176638563723210537631766385534276918541321081a963a842a63176a385a475716591a4637253427691a9617451854132403120431081a963a842a6a385a475716591a453427691a96174514051))).map Grid.toRows)
private def box36647_14_gram1071_run32 : Option (Grid 11) := box36647_14_gram1071_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1071_run32_eq : (box36647_14_gram1071_run24.bind (run row36647Orientation.signs 8 0x428782a6749676858675873232103176638563723210537631766385534276918541321081a963a842a63176a385a475716591a4637253427691a9617451854132403120431081a963a842a6a385a475716591a453427691a96174514051)) = box36647_14_gram1071_run32 := by decide +kernel

private def box36647_14_gram1071_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1071_run32.bind (run row36647Orientation.signs 8 0x428782a6749676858675873232103176638563723210537631766385534276918541321081a963a842a63176a385a475716591a4637253427691a9617451854132403120431081a963a842a6a385))).map Grid.toRows)
private def box36647_14_gram1071_run40 : Option (Grid 11) := box36647_14_gram1071_run40Rows.map Grid.ofRows
private theorem box36647_14_gram1071_run40_eq : (box36647_14_gram1071_run32.bind (run row36647Orientation.signs 8 0x428782a6749676858675873232103176638563723210537631766385534276918541321081a963a842a63176a385a475716591a4637253427691a9617451854132403120431081a963a842a6a385)) = box36647_14_gram1071_run40 := by decide +kernel

private def box36647_14_gram1071_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1071_run40.bind (run row36647Orientation.signs 8 0x428782a6749676858675873232103176638563723210537631766385534276918541321081a963a842a63176a385a475716591a4637253427691a9617451))).map Grid.toRows)
private def box36647_14_gram1071_run48 : Option (Grid 11) := box36647_14_gram1071_run48Rows.map Grid.ofRows
private theorem box36647_14_gram1071_run48_eq : (box36647_14_gram1071_run40.bind (run row36647Orientation.signs 8 0x428782a6749676858675873232103176638563723210537631766385534276918541321081a963a842a63176a385a475716591a4637253427691a9617451)) = box36647_14_gram1071_run48 := by decide +kernel

private def box36647_14_gram1071_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1071_run48.bind (run row36647Orientation.signs 8 0x428782a6749676858675873232103176638563723210537631766385534276918541321081a963a842a63176a385))).map Grid.toRows)
private def box36647_14_gram1071_run56 : Option (Grid 11) := box36647_14_gram1071_run56Rows.map Grid.ofRows
private theorem box36647_14_gram1071_run56_eq : (box36647_14_gram1071_run48.bind (run row36647Orientation.signs 8 0x428782a6749676858675873232103176638563723210537631766385534276918541321081a963a842a63176a385)) = box36647_14_gram1071_run56 := by decide +kernel

private def box36647_14_gram1071_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1071_run56.bind (run row36647Orientation.signs 8 0x428782a67496768586758732321031766385637232105376317663855342))).map Grid.toRows)
private def box36647_14_gram1071_run64 : Option (Grid 11) := box36647_14_gram1071_run64Rows.map Grid.ofRows
private theorem box36647_14_gram1071_run64_eq : (box36647_14_gram1071_run56.bind (run row36647Orientation.signs 8 0x428782a67496768586758732321031766385637232105376317663855342)) = box36647_14_gram1071_run64 := by decide +kernel

private def box36647_14_gram1071_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1071_run64.bind (run row36647Orientation.signs 7 0x428782a674967685867587323210))).map Grid.toRows)
private def box36647_14_gram1071_run72 : Option (Grid 11) := box36647_14_gram1071_run72Rows.map Grid.ofRows
private theorem box36647_14_gram1071_run72_eq : (box36647_14_gram1071_run64.bind (run row36647Orientation.signs 7 0x428782a674967685867587323210)) = box36647_14_gram1071_run72 := by decide +kernel

private theorem box36647_14_gram1071_run : box36647_14_gram1070_left.bind (run row36647Orientation.signs 79 0x428782a6749676858675873232103176638563723210537631766385534276918541321081a963a842a63176a385a475716591a4637253427691a9617451854132403120431081a963a842a6a385a475716591a453427691a9617451405185413270312081a9a475716591a4704250427691a9617451425140515021327082a642a6a4967496a4757165216591a461849864865470427691745140515041) = box36647_14_gram1071_run72 :=
  run_from_eq row36647Orientation.signs 8 71 0x428782a6749676858675873232103176638563723210537631766385534276918541321081a963a842a63176a385a475716591a4637253427691a9617451854132403120431081a963a842a6a385a475716591a453427691a9617451405185413270312081a9a475716591a4704250427691a9617451425140515021327082a642a6a4967496a4757165216591a461849864865470427691745140515041 box36647_14_gram1071_run0_eq (run_from_eq row36647Orientation.signs 8 63 0x428782a6749676858675873232103176638563723210537631766385534276918541321081a963a842a63176a385a475716591a4637253427691a9617451854132403120431081a963a842a6a385a475716591a453427691a9617451405185413270312081a9a475716591a4704250427691a9617451425140515021327082a642a6a4967496a4757165216591a4 box36647_14_gram1071_run8_eq (run_from_eq row36647Orientation.signs 8 55 0x428782a6749676858675873232103176638563723210537631766385534276918541321081a963a842a63176a385a475716591a4637253427691a9617451854132403120431081a963a842a6a385a475716591a453427691a9617451405185413270312081a9a475716591a4704250427691a96174514251405150213270 box36647_14_gram1071_run16_eq (run_from_eq row36647Orientation.signs 8 47 0x428782a6749676858675873232103176638563723210537631766385534276918541321081a963a842a63176a385a475716591a4637253427691a9617451854132403120431081a963a842a6a385a475716591a453427691a9617451405185413270312081a9a475716591a47042 box36647_14_gram1071_run24_eq (run_from_eq row36647Orientation.signs 8 39 0x428782a6749676858675873232103176638563723210537631766385534276918541321081a963a842a63176a385a475716591a4637253427691a9617451854132403120431081a963a842a6a385a475716591a453427691a96174514051 box36647_14_gram1071_run32_eq (run_from_eq row36647Orientation.signs 8 31 0x428782a6749676858675873232103176638563723210537631766385534276918541321081a963a842a63176a385a475716591a4637253427691a9617451854132403120431081a963a842a6a385 box36647_14_gram1071_run40_eq (run_from_eq row36647Orientation.signs 8 23 0x428782a6749676858675873232103176638563723210537631766385534276918541321081a963a842a63176a385a475716591a4637253427691a9617451 box36647_14_gram1071_run48_eq (run_from_eq row36647Orientation.signs 8 15 0x428782a6749676858675873232103176638563723210537631766385534276918541321081a963a842a63176a385 box36647_14_gram1071_run56_eq (run_from_eq row36647Orientation.signs 8 7 0x428782a67496768586758732321031766385637232105376317663855342 box36647_14_gram1071_run64_eq (box36647_14_gram1071_run72_eq)))))))))

def box36647_14_gram1071 : Tree 11 := .close 79 0x428782a6749676858675873232103176638563723210537631766385534276918541321081a963a842a63176a385a475716591a4637253427691a9617451854132403120431081a963a842a6a385a475716591a453427691a9617451405185413270312081a9a475716591a4704250427691a9617451425140515021327082a642a6a4967496a4757165216591a461849864865470427691745140515041
private theorem box36647_14_gram1071_checked : box36647_14_gram1071.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1070_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1071_run (by decide +kernel)

private def box36647_14_gram1072_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1070_right.bind (run row36647Orientation.signs 8 0x817381434382437287323120321082a6317621766385876574657165769186418541312081a9716586a49864916461545342))).map Grid.toRows)
private def box36647_14_gram1072_run0 : Option (Grid 11) := box36647_14_gram1072_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1072_run0_eq : (box36647_14_gram1070_right.bind (run row36647Orientation.signs 8 0x817381434382437287323120321082a6317621766385876574657165769186418541312081a9716586a49864916461545342)) = box36647_14_gram1072_run0 := by decide +kernel

private def box36647_14_gram1072_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1072_run0.bind (run row36647Orientation.signs 8 0x817381434382437287323120321082a6317621766385876574657165769186418541))).map Grid.toRows)
private def box36647_14_gram1072_run8 : Option (Grid 11) := box36647_14_gram1072_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1072_run8_eq : (box36647_14_gram1072_run0.bind (run row36647Orientation.signs 8 0x817381434382437287323120321082a6317621766385876574657165769186418541)) = box36647_14_gram1072_run8 := by decide +kernel

private def box36647_14_gram1072_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1072_run8.bind (run row36647Orientation.signs 8 0x817381434382437287323120321082a63176))).map Grid.toRows)
private def box36647_14_gram1072_run16 : Option (Grid 11) := box36647_14_gram1072_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1072_run16_eq : (box36647_14_gram1072_run8.bind (run row36647Orientation.signs 8 0x817381434382437287323120321082a63176)) = box36647_14_gram1072_run16 := by decide +kernel

private def box36647_14_gram1072_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1072_run16.bind (run row36647Orientation.signs 1 0x8173))).map Grid.toRows)
private def box36647_14_gram1072_run24 : Option (Grid 11) := box36647_14_gram1072_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1072_run24_eq : (box36647_14_gram1072_run16.bind (run row36647Orientation.signs 1 0x8173)) = box36647_14_gram1072_run24 := by decide +kernel

private theorem box36647_14_gram1072_run : box36647_14_gram1070_right.bind (run row36647Orientation.signs 25 0x817381434382437287323120321082a6317621766385876574657165769186418541312081a9716586a49864916461545342) = box36647_14_gram1072_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x817381434382437287323120321082a6317621766385876574657165769186418541312081a9716586a49864916461545342 box36647_14_gram1072_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x817381434382437287323120321082a6317621766385876574657165769186418541 box36647_14_gram1072_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x817381434382437287323120321082a63176 box36647_14_gram1072_run16_eq (box36647_14_gram1072_run24_eq)))

def box36647_14_gram1072 : Tree 11 := .close 25 0x817381434382437287323120321082a6317621766385876574657165769186418541312081a9716586a49864916461545342
private theorem box36647_14_gram1072_checked : box36647_14_gram1072.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1070_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1072_run (by decide +kernel)

def box36647_14_gram1070 : Tree 11 := .split 47 0x7496a4757165504276917451716591a4769142a6a475716591a4769174514051a475716576917451716591a450427691a475716591a476917451a475a76571659154a7917691745195a671657691a9619561425121656184815471547451 4 6 (-163680793849423) box36647_14_gram1071 box36647_14_gram1072
private theorem box36647_14_gram1070_checked : box36647_14_gram1070.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1069_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1070_run box36647_14_gram1070_left_eq box36647_14_gram1070_right_eq box36647_14_gram1071_checked box36647_14_gram1072_checked

private def box36647_14_gram1073_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1069_right.bind (run row36647Orientation.signs 8 0x6487749676858675873276918541321081a93176638587657165637253427691a9613120321031766385716591a461845342769142518541312081a9a475716521656184a7917691a961745181a982a691a46184865481547154a4517451))).map Grid.toRows)
private def box36647_14_gram1073_run0 : Option (Grid 11) := box36647_14_gram1073_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1073_run0_eq : (box36647_14_gram1069_right.bind (run row36647Orientation.signs 8 0x6487749676858675873276918541321081a93176638587657165637253427691a9613120321031766385716591a461845342769142518541312081a9a475716521656184a7917691a961745181a982a691a46184865481547154a4517451)) = box36647_14_gram1073_run0 := by decide +kernel

private def box36647_14_gram1073_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1073_run0.bind (run row36647Orientation.signs 8 0x6487749676858675873276918541321081a93176638587657165637253427691a9613120321031766385716591a461845342769142518541312081a9a475716521656184a7917691a961745181a9))).map Grid.toRows)
private def box36647_14_gram1073_run8 : Option (Grid 11) := box36647_14_gram1073_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1073_run8_eq : (box36647_14_gram1073_run0.bind (run row36647Orientation.signs 8 0x6487749676858675873276918541321081a93176638587657165637253427691a9613120321031766385716591a461845342769142518541312081a9a475716521656184a7917691a961745181a9)) = box36647_14_gram1073_run8 := by decide +kernel

private def box36647_14_gram1073_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1073_run8.bind (run row36647Orientation.signs 8 0x6487749676858675873276918541321081a93176638587657165637253427691a9613120321031766385716591a461845342769142518541312081a9a475))).map Grid.toRows)
private def box36647_14_gram1073_run16 : Option (Grid 11) := box36647_14_gram1073_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1073_run16_eq : (box36647_14_gram1073_run8.bind (run row36647Orientation.signs 8 0x6487749676858675873276918541321081a93176638587657165637253427691a9613120321031766385716591a461845342769142518541312081a9a475)) = box36647_14_gram1073_run16 := by decide +kernel

private def box36647_14_gram1073_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1073_run16.bind (run row36647Orientation.signs 8 0x6487749676858675873276918541321081a93176638587657165637253427691a9613120321031766385716591a4))).map Grid.toRows)
private def box36647_14_gram1073_run24 : Option (Grid 11) := box36647_14_gram1073_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1073_run24_eq : (box36647_14_gram1073_run16.bind (run row36647Orientation.signs 8 0x6487749676858675873276918541321081a93176638587657165637253427691a9613120321031766385716591a4)) = box36647_14_gram1073_run24 := by decide +kernel

private def box36647_14_gram1073_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1073_run24.bind (run row36647Orientation.signs 8 0x6487749676858675873276918541321081a9317663858765716563725342))).map Grid.toRows)
private def box36647_14_gram1073_run32 : Option (Grid 11) := box36647_14_gram1073_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1073_run32_eq : (box36647_14_gram1073_run24.bind (run row36647Orientation.signs 8 0x6487749676858675873276918541321081a9317663858765716563725342)) = box36647_14_gram1073_run32 := by decide +kernel

private def box36647_14_gram1073_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1073_run32.bind (run row36647Orientation.signs 7 0x6487749676858675873276918541))).map Grid.toRows)
private def box36647_14_gram1073_run40 : Option (Grid 11) := box36647_14_gram1073_run40Rows.map Grid.ofRows
private theorem box36647_14_gram1073_run40_eq : (box36647_14_gram1073_run32.bind (run row36647Orientation.signs 7 0x6487749676858675873276918541)) = box36647_14_gram1073_run40 := by decide +kernel

private theorem box36647_14_gram1073_run : box36647_14_gram1069_right.bind (run row36647Orientation.signs 47 0x6487749676858675873276918541321081a93176638587657165637253427691a9613120321031766385716591a461845342769142518541312081a9a475716521656184a7917691a961745181a982a691a46184865481547154a4517451) = box36647_14_gram1073_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x6487749676858675873276918541321081a93176638587657165637253427691a9613120321031766385716591a461845342769142518541312081a9a475716521656184a7917691a961745181a982a691a46184865481547154a4517451 box36647_14_gram1073_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x6487749676858675873276918541321081a93176638587657165637253427691a9613120321031766385716591a461845342769142518541312081a9a475716521656184a7917691a961745181a9 box36647_14_gram1073_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x6487749676858675873276918541321081a93176638587657165637253427691a9613120321031766385716591a461845342769142518541312081a9a475 box36647_14_gram1073_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x6487749676858675873276918541321081a93176638587657165637253427691a9613120321031766385716591a4 box36647_14_gram1073_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x6487749676858675873276918541321081a9317663858765716563725342 box36647_14_gram1073_run32_eq (box36647_14_gram1073_run40_eq)))))

def box36647_14_gram1073 : Tree 11 := .close 47 0x6487749676858675873276918541321081a93176638587657165637253427691a9613120321031766385716591a461845342769142518541312081a9a475716521656184a7917691a961745181a982a691a46184865481547154a4517451
private theorem box36647_14_gram1073_checked : box36647_14_gram1073.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1069_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1073_run (by decide +kernel)

def box36647_14_gram1069 : Tree 11 := .split 4 0x81a9a961a2656152 4 5 (163680793849423) box36647_14_gram1070 box36647_14_gram1073
private theorem box36647_14_gram1069_checked : box36647_14_gram1069.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1068_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1069_run box36647_14_gram1069_left_eq box36647_14_gram1069_right_eq box36647_14_gram1070_checked box36647_14_gram1073_checked

private def box36647_14_gram1074_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1068_right.bind (run row36647Orientation.signs 8 0x7154749676915061745171547496769174517154605250417496769171547496769140515041715440515041749642857691854181a982547154a961425182a67465a2657165216586546152))).map Grid.toRows)
private def box36647_14_gram1074_run0 : Option (Grid 11) := box36647_14_gram1074_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1074_run0_eq : (box36647_14_gram1068_right.bind (run row36647Orientation.signs 8 0x7154749676915061745171547496769174517154605250417496769171547496769140515041715440515041749642857691854181a982547154a961425182a67465a2657165216586546152)) = box36647_14_gram1074_run0 := by decide +kernel

private def box36647_14_gram1074_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1074_run0.bind (run row36647Orientation.signs 8 0x7154749676915061745171547496769174517154605250417496769171547496769140515041715440515041749642857691854181a982547154a961))).map Grid.toRows)
private def box36647_14_gram1074_run8 : Option (Grid 11) := box36647_14_gram1074_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1074_run8_eq : (box36647_14_gram1074_run0.bind (run row36647Orientation.signs 8 0x7154749676915061745171547496769174517154605250417496769171547496769140515041715440515041749642857691854181a982547154a961)) = box36647_14_gram1074_run8 := by decide +kernel

private def box36647_14_gram1074_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1074_run8.bind (run row36647Orientation.signs 8 0x7154749676915061745171547496769174517154605250417496769171547496769140515041715440515041))).map Grid.toRows)
private def box36647_14_gram1074_run16 : Option (Grid 11) := box36647_14_gram1074_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1074_run16_eq : (box36647_14_gram1074_run8.bind (run row36647Orientation.signs 8 0x7154749676915061745171547496769174517154605250417496769171547496769140515041715440515041)) = box36647_14_gram1074_run16 := by decide +kernel

private def box36647_14_gram1074_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1074_run16.bind (run row36647Orientation.signs 8 0x71547496769150617451715474967691745171546052504174967691))).map Grid.toRows)
private def box36647_14_gram1074_run24 : Option (Grid 11) := box36647_14_gram1074_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1074_run24_eq : (box36647_14_gram1074_run16.bind (run row36647Orientation.signs 8 0x71547496769150617451715474967691745171546052504174967691)) = box36647_14_gram1074_run24 := by decide +kernel

private def box36647_14_gram1074_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1074_run24.bind (run row36647Orientation.signs 6 0x715474967691506174517154))).map Grid.toRows)
private def box36647_14_gram1074_run32 : Option (Grid 11) := box36647_14_gram1074_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1074_run32_eq : (box36647_14_gram1074_run24.bind (run row36647Orientation.signs 6 0x715474967691506174517154)) = box36647_14_gram1074_run32 := by decide +kernel

private theorem box36647_14_gram1074_run : box36647_14_gram1068_right.bind (run row36647Orientation.signs 38 0x7154749676915061745171547496769174517154605250417496769171547496769140515041715440515041749642857691854181a982547154a961425182a67465a2657165216586546152) = box36647_14_gram1074_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x7154749676915061745171547496769174517154605250417496769171547496769140515041715440515041749642857691854181a982547154a961425182a67465a2657165216586546152 box36647_14_gram1074_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x7154749676915061745171547496769174517154605250417496769171547496769140515041715440515041749642857691854181a982547154a961 box36647_14_gram1074_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x7154749676915061745171547496769174517154605250417496769171547496769140515041715440515041 box36647_14_gram1074_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x71547496769150617451715474967691745171546052504174967691 box36647_14_gram1074_run24_eq (box36647_14_gram1074_run32_eq))))

private def box36647_14_gram1074_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1074_run32 0 0 4 5 (163680793849423) false).map Grid.toRows)
private def box36647_14_gram1074_left : Option (Grid 11) := box36647_14_gram1074_leftRows.map Grid.ofRows
private theorem box36647_14_gram1074_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1074_run32 0 0 4 5 (163680793849423) false = box36647_14_gram1074_left := by decide +kernel

private def box36647_14_gram1074_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1074_run32 0 0 4 5 (163680793849423) true).map Grid.toRows)
private def box36647_14_gram1074_right : Option (Grid 11) := box36647_14_gram1074_rightRows.map Grid.ofRows
private theorem box36647_14_gram1074_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1074_run32 0 0 4 5 (163680793849423) true = box36647_14_gram1074_right := by decide +kernel

private def box36647_14_gram1075_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1074_left.bind (run row36647Orientation.signs 8 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382987285428732324074964296927692a4438276914051504132404296a475a76592a491a47154438243725042769174514051504132707496927672a54285a475a765825491547154956270626052854270425042a7917691956174514251405150417496927672a54285216592a461848154715485425042a791769142514051))).map Grid.toRows)
private def box36647_14_gram1075_run0 : Option (Grid 11) := box36647_14_gram1075_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1075_run0_eq : (box36647_14_gram1074_left.bind (run row36647Orientation.signs 8 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382987285428732324074964296927692a4438276914051504132404296a475a76592a491a47154438243725042769174514051504132707496927672a54285a475a765825491547154956270626052854270425042a7917691956174514251405150417496927672a54285216592a461848154715485425042a791769142514051)) = box36647_14_gram1075_run0 := by decide +kernel

private def box36647_14_gram1075_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1075_run0.bind (run row36647Orientation.signs 8 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382987285428732324074964296927692a4438276914051504132404296a475a76592a491a47154438243725042769174514051504132707496927672a54285a475a765825491547154956270626052854270425042a7917691956174514251405150417496927672a54285216592a46184))).map Grid.toRows)
private def box36647_14_gram1075_run8 : Option (Grid 11) := box36647_14_gram1075_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1075_run8_eq : (box36647_14_gram1075_run0.bind (run row36647Orientation.signs 8 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382987285428732324074964296927692a4438276914051504132404296a475a76592a491a47154438243725042769174514051504132707496927672a54285a475a765825491547154956270626052854270425042a7917691956174514251405150417496927672a54285216592a46184)) = box36647_14_gram1075_run8 := by decide +kernel

private def box36647_14_gram1075_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1075_run8.bind (run row36647Orientation.signs 8 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382987285428732324074964296927692a4438276914051504132404296a475a76592a491a47154438243725042769174514051504132707496927672a54285a475a765825491547154956270626052854270425042a79176919561745142514051))).map Grid.toRows)
private def box36647_14_gram1075_run16 : Option (Grid 11) := box36647_14_gram1075_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1075_run16_eq : (box36647_14_gram1075_run8.bind (run row36647Orientation.signs 8 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382987285428732324074964296927692a4438276914051504132404296a475a76592a491a47154438243725042769174514051504132707496927672a54285a475a765825491547154956270626052854270425042a79176919561745142514051)) = box36647_14_gram1075_run16 := by decide +kernel

private def box36647_14_gram1075_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1075_run16.bind (run row36647Orientation.signs 8 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382987285428732324074964296927692a4438276914051504132404296a475a76592a491a47154438243725042769174514051504132707496927672a54285a475a7658254915471549562706260528542))).map Grid.toRows)
private def box36647_14_gram1075_run24 : Option (Grid 11) := box36647_14_gram1075_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1075_run24_eq : (box36647_14_gram1075_run16.bind (run row36647Orientation.signs 8 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382987285428732324074964296927692a4438276914051504132404296a475a76592a491a47154438243725042769174514051504132707496927672a54285a475a7658254915471549562706260528542)) = box36647_14_gram1075_run24 := by decide +kernel

private def box36647_14_gram1075_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1075_run24.bind (run row36647Orientation.signs 8 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382987285428732324074964296927692a4438276914051504132404296a475a76592a491a47154438243725042769174514051504132707496927672a54285a475))).map Grid.toRows)
private def box36647_14_gram1075_run32 : Option (Grid 11) := box36647_14_gram1075_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1075_run32_eq : (box36647_14_gram1075_run24.bind (run row36647Orientation.signs 8 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382987285428732324074964296927692a4438276914051504132404296a475a76592a491a47154438243725042769174514051504132707496927672a54285a475)) = box36647_14_gram1075_run32 := by decide +kernel

private def box36647_14_gram1075_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1075_run32.bind (run row36647Orientation.signs 8 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382987285428732324074964296927692a4438276914051504132404296a475a76592a491a4715443824372504276917451))).map Grid.toRows)
private def box36647_14_gram1075_run40 : Option (Grid 11) := box36647_14_gram1075_run40Rows.map Grid.ofRows
private theorem box36647_14_gram1075_run40_eq : (box36647_14_gram1075_run32.bind (run row36647Orientation.signs 8 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382987285428732324074964296927692a4438276914051504132404296a475a76592a491a4715443824372504276917451)) = box36647_14_gram1075_run40 := by decide +kernel

private def box36647_14_gram1075_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1075_run40.bind (run row36647Orientation.signs 8 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382987285428732324074964296927692a4438276914051504132404296a475a765))).map Grid.toRows)
private def box36647_14_gram1075_run48 : Option (Grid 11) := box36647_14_gram1075_run48Rows.map Grid.ofRows
private theorem box36647_14_gram1075_run48_eq : (box36647_14_gram1075_run40.bind (run row36647Orientation.signs 8 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382987285428732324074964296927692a4438276914051504132404296a475a765)) = box36647_14_gram1075_run48 := by decide +kernel

private def box36647_14_gram1075_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1075_run48.bind (run row36647Orientation.signs 8 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382987285428732324074964296927692a4))).map Grid.toRows)
private def box36647_14_gram1075_run56 : Option (Grid 11) := box36647_14_gram1075_run56Rows.map Grid.ofRows
private theorem box36647_14_gram1075_run56_eq : (box36647_14_gram1075_run48.bind (run row36647Orientation.signs 8 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382987285428732324074964296927692a4)) = box36647_14_gram1075_run56 := by decide +kernel

private def box36647_14_gram1075_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1075_run56.bind (run row36647Orientation.signs 8 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382))).map Grid.toRows)
private def box36647_14_gram1075_run64 : Option (Grid 11) := box36647_14_gram1075_run64Rows.map Grid.ofRows
private theorem box36647_14_gram1075_run64_eq : (box36647_14_gram1075_run56.bind (run row36647Orientation.signs 8 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382)) = box36647_14_gram1075_run64 := by decide +kernel

private def box36647_14_gram1075_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1075_run64.bind (run row36647Orientation.signs 8 0x8743748243824372874287323240429782a674969276))).map Grid.toRows)
private def box36647_14_gram1075_run72 : Option (Grid 11) := box36647_14_gram1075_run72Rows.map Grid.ofRows
private theorem box36647_14_gram1075_run72_eq : (box36647_14_gram1075_run64.bind (run row36647Orientation.signs 8 0x8743748243824372874287323240429782a674969276)) = box36647_14_gram1075_run72 := by decide +kernel

private def box36647_14_gram1075_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1075_run72.bind (run row36647Orientation.signs 3 0x874374824382))).map Grid.toRows)
private def box36647_14_gram1075_run80 : Option (Grid 11) := box36647_14_gram1075_run80Rows.map Grid.ofRows
private theorem box36647_14_gram1075_run80_eq : (box36647_14_gram1075_run72.bind (run row36647Orientation.signs 3 0x874374824382)) = box36647_14_gram1075_run80 := by decide +kernel

private theorem box36647_14_gram1075_run : box36647_14_gram1074_left.bind (run row36647Orientation.signs 83 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382987285428732324074964296927692a4438276914051504132404296a475a76592a491a47154438243725042769174514051504132707496927672a54285a475a765825491547154956270626052854270425042a7917691956174514251405150417496927672a54285216592a461848154715485425042a791769142514051) = box36647_14_gram1075_run80 :=
  run_from_eq row36647Orientation.signs 8 75 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382987285428732324074964296927692a4438276914051504132404296a475a76592a491a47154438243725042769174514051504132707496927672a54285a475a765825491547154956270626052854270425042a7917691956174514251405150417496927672a54285216592a461848154715485425042a791769142514051 box36647_14_gram1075_run0_eq (run_from_eq row36647Orientation.signs 8 67 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382987285428732324074964296927692a4438276914051504132404296a475a76592a491a47154438243725042769174514051504132707496927672a54285a475a765825491547154956270626052854270425042a7917691956174514251405150417496927672a54285216592a46184 box36647_14_gram1075_run8_eq (run_from_eq row36647Orientation.signs 8 59 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382987285428732324074964296927692a4438276914051504132404296a475a76592a491a47154438243725042769174514051504132707496927672a54285a475a765825491547154956270626052854270425042a79176919561745142514051 box36647_14_gram1075_run16_eq (run_from_eq row36647Orientation.signs 8 51 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382987285428732324074964296927692a4438276914051504132404296a475a76592a491a47154438243725042769174514051504132707496927672a54285a475a7658254915471549562706260528542 box36647_14_gram1075_run24_eq (run_from_eq row36647Orientation.signs 8 43 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382987285428732324074964296927692a4438276914051504132404296a475a76592a491a47154438243725042769174514051504132707496927672a54285a475 box36647_14_gram1075_run32_eq (run_from_eq row36647Orientation.signs 8 35 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382987285428732324074964296927692a4438276914051504132404296a475a76592a491a4715443824372504276917451 box36647_14_gram1075_run40_eq (run_from_eq row36647Orientation.signs 8 27 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382987285428732324074964296927692a4438276914051504132404296a475a765 box36647_14_gram1075_run48_eq (run_from_eq row36647Orientation.signs 8 19 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382987285428732324074964296927692a4 box36647_14_gram1075_run56_eq (run_from_eq row36647Orientation.signs 8 11 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382 box36647_14_gram1075_run64_eq (run_from_eq row36647Orientation.signs 8 3 0x8743748243824372874287323240429782a674969276 box36647_14_gram1075_run72_eq (box36647_14_gram1075_run80_eq))))))))))

def box36647_14_gram1075 : Tree 11 := .close 83 0x8743748243824372874287323240429782a67496927676a572a5a785a7658694769474824382987285428732324074964296927692a4438276914051504132404296a475a76592a491a47154438243725042769174514051504132707496927672a54285a475a765825491547154956270626052854270425042a7917691956174514251405150417496927672a54285216592a461848154715485425042a791769142514051
private theorem box36647_14_gram1075_checked : box36647_14_gram1075.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1074_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1075_run (by decide +kernel)

private def box36647_14_gram1076_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1074_right.bind (run row36647Orientation.signs 8 0x31969376917676a5a7856184715471637482867263728732769132403120321063a891a431a42184715474824382a3428732405150413240749672a54285a475a7654382437285425042a7917691a96142514051312082a642857465216591a461848164865482548154715485425042a4517451))).map Grid.toRows)
private def box36647_14_gram1076_run0 : Option (Grid 11) := box36647_14_gram1076_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1076_run0_eq : (box36647_14_gram1074_right.bind (run row36647Orientation.signs 8 0x31969376917676a5a7856184715471637482867263728732769132403120321063a891a431a42184715474824382a3428732405150413240749672a54285a475a7654382437285425042a7917691a96142514051312082a642857465216591a461848164865482548154715485425042a4517451)) = box36647_14_gram1076_run0 := by decide +kernel

private def box36647_14_gram1076_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1076_run0.bind (run row36647Orientation.signs 8 0x31969376917676a5a7856184715471637482867263728732769132403120321063a891a431a42184715474824382a3428732405150413240749672a54285a475a7654382437285425042a7917691a96142514051312082a642857465216591a461848164))).map Grid.toRows)
private def box36647_14_gram1076_run8 : Option (Grid 11) := box36647_14_gram1076_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1076_run8_eq : (box36647_14_gram1076_run0.bind (run row36647Orientation.signs 8 0x31969376917676a5a7856184715471637482867263728732769132403120321063a891a431a42184715474824382a3428732405150413240749672a54285a475a7654382437285425042a7917691a96142514051312082a642857465216591a461848164)) = box36647_14_gram1076_run8 := by decide +kernel

private def box36647_14_gram1076_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1076_run8.bind (run row36647Orientation.signs 8 0x31969376917676a5a7856184715471637482867263728732769132403120321063a891a431a42184715474824382a3428732405150413240749672a54285a475a7654382437285425042a7917691a96142514051))).map Grid.toRows)
private def box36647_14_gram1076_run16 : Option (Grid 11) := box36647_14_gram1076_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1076_run16_eq : (box36647_14_gram1076_run8.bind (run row36647Orientation.signs 8 0x31969376917676a5a7856184715471637482867263728732769132403120321063a891a431a42184715474824382a3428732405150413240749672a54285a475a7654382437285425042a7917691a96142514051)) = box36647_14_gram1076_run16 := by decide +kernel

private def box36647_14_gram1076_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1076_run16.bind (run row36647Orientation.signs 8 0x31969376917676a5a7856184715471637482867263728732769132403120321063a891a431a42184715474824382a3428732405150413240749672a54285a475a7654382))).map Grid.toRows)
private def box36647_14_gram1076_run24 : Option (Grid 11) := box36647_14_gram1076_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1076_run24_eq : (box36647_14_gram1076_run16.bind (run row36647Orientation.signs 8 0x31969376917676a5a7856184715471637482867263728732769132403120321063a891a431a42184715474824382a3428732405150413240749672a54285a475a7654382)) = box36647_14_gram1076_run24 := by decide +kernel

private def box36647_14_gram1076_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1076_run24.bind (run row36647Orientation.signs 8 0x31969376917676a5a7856184715471637482867263728732769132403120321063a891a431a42184715474824382a34287324051))).map Grid.toRows)
private def box36647_14_gram1076_run32 : Option (Grid 11) := box36647_14_gram1076_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1076_run32_eq : (box36647_14_gram1076_run24.bind (run row36647Orientation.signs 8 0x31969376917676a5a7856184715471637482867263728732769132403120321063a891a431a42184715474824382a34287324051)) = box36647_14_gram1076_run32 := by decide +kernel

private def box36647_14_gram1076_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1076_run32.bind (run row36647Orientation.signs 8 0x31969376917676a5a7856184715471637482867263728732769132403120321063a891a4))).map Grid.toRows)
private def box36647_14_gram1076_run40 : Option (Grid 11) := box36647_14_gram1076_run40Rows.map Grid.ofRows
private theorem box36647_14_gram1076_run40_eq : (box36647_14_gram1076_run32.bind (run row36647Orientation.signs 8 0x31969376917676a5a7856184715471637482867263728732769132403120321063a891a4)) = box36647_14_gram1076_run40 := by decide +kernel

private def box36647_14_gram1076_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1076_run40.bind (run row36647Orientation.signs 8 0x31969376917676a5a78561847154716374828672))).map Grid.toRows)
private def box36647_14_gram1076_run48 : Option (Grid 11) := box36647_14_gram1076_run48Rows.map Grid.ofRows
private theorem box36647_14_gram1076_run48_eq : (box36647_14_gram1076_run40.bind (run row36647Orientation.signs 8 0x31969376917676a5a78561847154716374828672)) = box36647_14_gram1076_run48 := by decide +kernel

private def box36647_14_gram1076_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1076_run48.bind (run row36647Orientation.signs 2 0x31969376))).map Grid.toRows)
private def box36647_14_gram1076_run56 : Option (Grid 11) := box36647_14_gram1076_run56Rows.map Grid.ofRows
private theorem box36647_14_gram1076_run56_eq : (box36647_14_gram1076_run48.bind (run row36647Orientation.signs 2 0x31969376)) = box36647_14_gram1076_run56 := by decide +kernel

private theorem box36647_14_gram1076_run : box36647_14_gram1074_right.bind (run row36647Orientation.signs 58 0x31969376917676a5a7856184715471637482867263728732769132403120321063a891a431a42184715474824382a3428732405150413240749672a54285a475a7654382437285425042a7917691a96142514051312082a642857465216591a461848164865482548154715485425042a4517451) = box36647_14_gram1076_run56 :=
  run_from_eq row36647Orientation.signs 8 50 0x31969376917676a5a7856184715471637482867263728732769132403120321063a891a431a42184715474824382a3428732405150413240749672a54285a475a7654382437285425042a7917691a96142514051312082a642857465216591a461848164865482548154715485425042a4517451 box36647_14_gram1076_run0_eq (run_from_eq row36647Orientation.signs 8 42 0x31969376917676a5a7856184715471637482867263728732769132403120321063a891a431a42184715474824382a3428732405150413240749672a54285a475a7654382437285425042a7917691a96142514051312082a642857465216591a461848164 box36647_14_gram1076_run8_eq (run_from_eq row36647Orientation.signs 8 34 0x31969376917676a5a7856184715471637482867263728732769132403120321063a891a431a42184715474824382a3428732405150413240749672a54285a475a7654382437285425042a7917691a96142514051 box36647_14_gram1076_run16_eq (run_from_eq row36647Orientation.signs 8 26 0x31969376917676a5a7856184715471637482867263728732769132403120321063a891a431a42184715474824382a3428732405150413240749672a54285a475a7654382 box36647_14_gram1076_run24_eq (run_from_eq row36647Orientation.signs 8 18 0x31969376917676a5a7856184715471637482867263728732769132403120321063a891a431a42184715474824382a34287324051 box36647_14_gram1076_run32_eq (run_from_eq row36647Orientation.signs 8 10 0x31969376917676a5a7856184715471637482867263728732769132403120321063a891a4 box36647_14_gram1076_run40_eq (run_from_eq row36647Orientation.signs 8 2 0x31969376917676a5a78561847154716374828672 box36647_14_gram1076_run48_eq (box36647_14_gram1076_run56_eq)))))))

def box36647_14_gram1076 : Tree 11 := .close 58 0x31969376917676a5a7856184715471637482867263728732769132403120321063a891a431a42184715474824382a3428732405150413240749672a54285a475a7654382437285425042a7917691a96142514051312082a642857465216591a461848164865482548154715485425042a4517451
private theorem box36647_14_gram1076_checked : box36647_14_gram1076.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1074_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1076_run (by decide +kernel)

def box36647_14_gram1074 : Tree 11 := .split 38 0x7154749676915061745171547496769174517154605250417496769171547496769140515041715440515041749642857691854181a982547154a961425182a67465a2657165216586546152 4 5 (163680793849423) box36647_14_gram1075 box36647_14_gram1076
private theorem box36647_14_gram1074_checked : box36647_14_gram1074.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1068_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1074_run box36647_14_gram1074_left_eq box36647_14_gram1074_right_eq box36647_14_gram1075_checked box36647_14_gram1076_checked

def box36647_14_gram1068 : Tree 11 := .split 16 0x21a691a46184a96181a991a4a9616184615281a921a9927691a47694a9649864 5 6 (77382656350752) box36647_14_gram1069 box36647_14_gram1074
private theorem box36647_14_gram1068_checked : box36647_14_gram1068.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1062_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1068_run box36647_14_gram1068_left_eq box36647_14_gram1068_right_eq box36647_14_gram1069_checked box36647_14_gram1074_checked

def box36647_14_gram1062 : Tree 11 := .split 1 0x9154 4 6 (-176009099206376) box36647_14_gram1063 box36647_14_gram1068
private theorem box36647_14_gram1062_checked : box36647_14_gram1062.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1061_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1062_run box36647_14_gram1062_left_eq box36647_14_gram1062_right_eq box36647_14_gram1063_checked box36647_14_gram1068_checked

private def box36647_14_gram1077_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1061_right.bind (run row36647Orientation.signs 8 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a9719595846184986495a1a96164a981a9538791a4859461849864874295a1a961425164a981a9a475216591a461842184986482546152a791a961425164a981a921a9428591a485946184615295a1a96164a981a921a9a98691a4618498647154615264a981a921a998a682a6a9869276746598a491a4a964865491548154a4519541))).map Grid.toRows)
private def box36647_14_gram1077_run0 : Option (Grid 11) := box36647_14_gram1077_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1077_run0_eq : (box36647_14_gram1061_right.bind (run row36647Orientation.signs 8 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a9719595846184986495a1a96164a981a9538791a4859461849864874295a1a961425164a981a9a475216591a461842184986482546152a791a961425164a981a921a9428591a485946184615295a1a96164a981a921a9a98691a4618498647154615264a981a921a998a682a6a9869276746598a491a4a964865491548154a4519541)) = box36647_14_gram1077_run0 := by decide +kernel

private def box36647_14_gram1077_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1077_run0.bind (run row36647Orientation.signs 8 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a9719595846184986495a1a96164a981a9538791a4859461849864874295a1a961425164a981a9a475216591a461842184986482546152a791a961425164a981a921a9428591a485946184615295a1a96164a981a921a9a98691a4618498647154615264a981a921a998a682a6a98692767465))).map Grid.toRows)
private def box36647_14_gram1077_run8 : Option (Grid 11) := box36647_14_gram1077_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1077_run8_eq : (box36647_14_gram1077_run0.bind (run row36647Orientation.signs 8 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a9719595846184986495a1a96164a981a9538791a4859461849864874295a1a961425164a981a9a475216591a461842184986482546152a791a961425164a981a921a9428591a485946184615295a1a96164a981a921a9a98691a4618498647154615264a981a921a998a682a6a98692767465)) = box36647_14_gram1077_run8 := by decide +kernel

private def box36647_14_gram1077_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1077_run8.bind (run row36647Orientation.signs 8 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a9719595846184986495a1a96164a981a9538791a4859461849864874295a1a961425164a981a9a475216591a461842184986482546152a791a961425164a981a921a9428591a485946184615295a1a96164a981a921a9a98691a46184986471546152))).map Grid.toRows)
private def box36647_14_gram1077_run16 : Option (Grid 11) := box36647_14_gram1077_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1077_run16_eq : (box36647_14_gram1077_run8.bind (run row36647Orientation.signs 8 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a9719595846184986495a1a96164a981a9538791a4859461849864874295a1a961425164a981a9a475216591a461842184986482546152a791a961425164a981a921a9428591a485946184615295a1a96164a981a921a9a98691a46184986471546152)) = box36647_14_gram1077_run16 := by decide +kernel

private def box36647_14_gram1077_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1077_run16.bind (run row36647Orientation.signs 8 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a9719595846184986495a1a96164a981a9538791a4859461849864874295a1a961425164a981a9a475216591a461842184986482546152a791a961425164a981a921a9428591a485946184615295a1a96164a9))).map Grid.toRows)
private def box36647_14_gram1077_run24 : Option (Grid 11) := box36647_14_gram1077_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1077_run24_eq : (box36647_14_gram1077_run16.bind (run row36647Orientation.signs 8 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a9719595846184986495a1a96164a981a9538791a4859461849864874295a1a961425164a981a9a475216591a461842184986482546152a791a961425164a981a921a9428591a485946184615295a1a96164a9)) = box36647_14_gram1077_run24 := by decide +kernel

private def box36647_14_gram1077_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1077_run24.bind (run row36647Orientation.signs 8 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a9719595846184986495a1a96164a981a9538791a4859461849864874295a1a961425164a981a9a475216591a461842184986482546152a791a961425164a981a921a9))).map Grid.toRows)
private def box36647_14_gram1077_run32 : Option (Grid 11) := box36647_14_gram1077_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1077_run32_eq : (box36647_14_gram1077_run24.bind (run row36647Orientation.signs 8 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a9719595846184986495a1a96164a981a9538791a4859461849864874295a1a961425164a981a9a475216591a461842184986482546152a791a961425164a981a921a9)) = box36647_14_gram1077_run32 := by decide +kernel

private def box36647_14_gram1077_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1077_run32.bind (run row36647Orientation.signs 8 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a9719595846184986495a1a96164a981a9538791a4859461849864874295a1a961425164a981a9a475216591a4618421849864))).map Grid.toRows)
private def box36647_14_gram1077_run40 : Option (Grid 11) := box36647_14_gram1077_run40Rows.map Grid.ofRows
private theorem box36647_14_gram1077_run40_eq : (box36647_14_gram1077_run32.bind (run row36647Orientation.signs 8 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a9719595846184986495a1a96164a981a9538791a4859461849864874295a1a961425164a981a9a475216591a4618421849864)) = box36647_14_gram1077_run40 := by decide +kernel

private def box36647_14_gram1077_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1077_run40.bind (run row36647Orientation.signs 8 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a9719595846184986495a1a96164a981a9538791a4859461849864874295a1a9614251))).map Grid.toRows)
private def box36647_14_gram1077_run48 : Option (Grid 11) := box36647_14_gram1077_run48Rows.map Grid.ofRows
private theorem box36647_14_gram1077_run48_eq : (box36647_14_gram1077_run40.bind (run row36647Orientation.signs 8 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a9719595846184986495a1a96164a981a9538791a4859461849864874295a1a9614251)) = box36647_14_gram1077_run48 := by decide +kernel

private def box36647_14_gram1077_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1077_run48.bind (run row36647Orientation.signs 8 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a9719595846184986495a1a96164a981a95387))).map Grid.toRows)
private def box36647_14_gram1077_run56 : Option (Grid 11) := box36647_14_gram1077_run56Rows.map Grid.ofRows
private theorem box36647_14_gram1077_run56_eq : (box36647_14_gram1077_run48.bind (run row36647Orientation.signs 8 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a9719595846184986495a1a96164a981a95387)) = box36647_14_gram1077_run56 := by decide +kernel

private def box36647_14_gram1077_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1077_run56.bind (run row36647Orientation.signs 8 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a97195))).map Grid.toRows)
private def box36647_14_gram1077_run64 : Option (Grid 11) := box36647_14_gram1077_run64Rows.map Grid.ofRows
private theorem box36647_14_gram1077_run64_eq : (box36647_14_gram1077_run56.bind (run row36647Orientation.signs 8 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a97195)) = box36647_14_gram1077_run64 := by decide +kernel

private def box36647_14_gram1077_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1077_run64.bind (run row36647Orientation.signs 8 0x81a963a85397a385a96193618541312081a963a821767195a3859584))).map Grid.toRows)
private def box36647_14_gram1077_run72 : Option (Grid 11) := box36647_14_gram1077_run72Rows.map Grid.ofRows
private theorem box36647_14_gram1077_run72_eq : (box36647_14_gram1077_run64.bind (run row36647Orientation.signs 8 0x81a963a85397a385a96193618541312081a963a821767195a3859584)) = box36647_14_gram1077_run72 := by decide +kernel

private def box36647_14_gram1077_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1077_run72.bind (run row36647Orientation.signs 6 0x81a963a85397a385a9619361))).map Grid.toRows)
private def box36647_14_gram1077_run80 : Option (Grid 11) := box36647_14_gram1077_run80Rows.map Grid.ofRows
private theorem box36647_14_gram1077_run80_eq : (box36647_14_gram1077_run72.bind (run row36647Orientation.signs 6 0x81a963a85397a385a9619361)) = box36647_14_gram1077_run80 := by decide +kernel

private theorem box36647_14_gram1077_run : box36647_14_gram1061_right.bind (run row36647Orientation.signs 86 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a9719595846184986495a1a96164a981a9538791a4859461849864874295a1a961425164a981a9a475216591a461842184986482546152a791a961425164a981a921a9428591a485946184615295a1a96164a981a921a9a98691a4618498647154615264a981a921a998a682a6a9869276746598a491a4a964865491548154a4519541) = box36647_14_gram1077_run80 :=
  run_from_eq row36647Orientation.signs 8 78 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a9719595846184986495a1a96164a981a9538791a4859461849864874295a1a961425164a981a9a475216591a461842184986482546152a791a961425164a981a921a9428591a485946184615295a1a96164a981a921a9a98691a4618498647154615264a981a921a998a682a6a9869276746598a491a4a964865491548154a4519541 box36647_14_gram1077_run0_eq (run_from_eq row36647Orientation.signs 8 70 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a9719595846184986495a1a96164a981a9538791a4859461849864874295a1a961425164a981a9a475216591a461842184986482546152a791a961425164a981a921a9428591a485946184615295a1a96164a981a921a9a98691a4618498647154615264a981a921a998a682a6a98692767465 box36647_14_gram1077_run8_eq (run_from_eq row36647Orientation.signs 8 62 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a9719595846184986495a1a96164a981a9538791a4859461849864874295a1a961425164a981a9a475216591a461842184986482546152a791a961425164a981a921a9428591a485946184615295a1a96164a981a921a9a98691a46184986471546152 box36647_14_gram1077_run16_eq (run_from_eq row36647Orientation.signs 8 54 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a9719595846184986495a1a96164a981a9538791a4859461849864874295a1a961425164a981a9a475216591a461842184986482546152a791a961425164a981a921a9428591a485946184615295a1a96164a9 box36647_14_gram1077_run24_eq (run_from_eq row36647Orientation.signs 8 46 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a9719595846184986495a1a96164a981a9538791a4859461849864874295a1a961425164a981a9a475216591a461842184986482546152a791a961425164a981a921a9 box36647_14_gram1077_run32_eq (run_from_eq row36647Orientation.signs 8 38 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a9719595846184986495a1a96164a981a9538791a4859461849864874295a1a961425164a981a9a475216591a4618421849864 box36647_14_gram1077_run40_eq (run_from_eq row36647Orientation.signs 8 30 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a9719595846184986495a1a96164a981a9538791a4859461849864874295a1a9614251 box36647_14_gram1077_run48_eq (run_from_eq row36647Orientation.signs 8 22 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a9719595846184986495a1a96164a981a95387 box36647_14_gram1077_run56_eq (run_from_eq row36647Orientation.signs 8 14 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a97195 box36647_14_gram1077_run64_eq (run_from_eq row36647Orientation.signs 8 6 0x81a963a85397a385a96193618541312081a963a821767195a3859584 box36647_14_gram1077_run72_eq (box36647_14_gram1077_run80_eq))))))))))

private def box36647_14_gram1077_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1077_run80 0 0 5 6 (77382656350752) false).map Grid.toRows)
private def box36647_14_gram1077_left : Option (Grid 11) := box36647_14_gram1077_leftRows.map Grid.ofRows
private theorem box36647_14_gram1077_left_eq : splitChild? row36647Orientation.signs box36647_14_gram1077_run80 0 0 5 6 (77382656350752) false = box36647_14_gram1077_left := by decide +kernel

private def box36647_14_gram1077_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram1077_run80 0 0 5 6 (77382656350752) true).map Grid.toRows)
private def box36647_14_gram1077_right : Option (Grid 11) := box36647_14_gram1077_rightRows.map Grid.ofRows
private theorem box36647_14_gram1077_right_eq : splitChild? row36647Orientation.signs box36647_14_gram1077_run80 0 0 5 6 (77382656350752) true = box36647_14_gram1077_right := by decide +kernel

private def box36647_14_gram1078_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1077_left.bind (run row36647Orientation.signs 8 0x917676858675716561848653538263728732853276913210537631766385716591a46184637276913120321064a982a6537631766385a475a7657465a26571652165615276918541))).map Grid.toRows)
private def box36647_14_gram1078_run0 : Option (Grid 11) := box36647_14_gram1078_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1078_run0_eq : (box36647_14_gram1077_left.bind (run row36647Orientation.signs 8 0x917676858675716561848653538263728732853276913210537631766385716591a46184637276913120321064a982a6537631766385a475a7657465a26571652165615276918541)) = box36647_14_gram1078_run0 := by decide +kernel

private def box36647_14_gram1078_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1078_run0.bind (run row36647Orientation.signs 8 0x917676858675716561848653538263728732853276913210537631766385716591a46184637276913120321064a982a6537631766385a475))).map Grid.toRows)
private def box36647_14_gram1078_run8 : Option (Grid 11) := box36647_14_gram1078_run8Rows.map Grid.ofRows
private theorem box36647_14_gram1078_run8_eq : (box36647_14_gram1078_run0.bind (run row36647Orientation.signs 8 0x917676858675716561848653538263728732853276913210537631766385716591a46184637276913120321064a982a6537631766385a475)) = box36647_14_gram1078_run8 := by decide +kernel

private def box36647_14_gram1078_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1078_run8.bind (run row36647Orientation.signs 8 0x917676858675716561848653538263728732853276913210537631766385716591a4618463727691))).map Grid.toRows)
private def box36647_14_gram1078_run16 : Option (Grid 11) := box36647_14_gram1078_run16Rows.map Grid.ofRows
private theorem box36647_14_gram1078_run16_eq : (box36647_14_gram1078_run8.bind (run row36647Orientation.signs 8 0x917676858675716561848653538263728732853276913210537631766385716591a4618463727691)) = box36647_14_gram1078_run16 := by decide +kernel

private def box36647_14_gram1078_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1078_run16.bind (run row36647Orientation.signs 8 0x917676858675716561848653538263728732853276913210))).map Grid.toRows)
private def box36647_14_gram1078_run24 : Option (Grid 11) := box36647_14_gram1078_run24Rows.map Grid.ofRows
private theorem box36647_14_gram1078_run24_eq : (box36647_14_gram1078_run16.bind (run row36647Orientation.signs 8 0x917676858675716561848653538263728732853276913210)) = box36647_14_gram1078_run24 := by decide +kernel

private def box36647_14_gram1078_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1078_run24.bind (run row36647Orientation.signs 4 0x9176768586757165))).map Grid.toRows)
private def box36647_14_gram1078_run32 : Option (Grid 11) := box36647_14_gram1078_run32Rows.map Grid.ofRows
private theorem box36647_14_gram1078_run32_eq : (box36647_14_gram1078_run24.bind (run row36647Orientation.signs 4 0x9176768586757165)) = box36647_14_gram1078_run32 := by decide +kernel

private theorem box36647_14_gram1078_run : box36647_14_gram1077_left.bind (run row36647Orientation.signs 36 0x917676858675716561848653538263728732853276913210537631766385716591a46184637276913120321064a982a6537631766385a475a7657465a26571652165615276918541) = box36647_14_gram1078_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x917676858675716561848653538263728732853276913210537631766385716591a46184637276913120321064a982a6537631766385a475a7657465a26571652165615276918541 box36647_14_gram1078_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x917676858675716561848653538263728732853276913210537631766385716591a46184637276913120321064a982a6537631766385a475 box36647_14_gram1078_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x917676858675716561848653538263728732853276913210537631766385716591a4618463727691 box36647_14_gram1078_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x917676858675716561848653538263728732853276913210 box36647_14_gram1078_run24_eq (box36647_14_gram1078_run32_eq))))

def box36647_14_gram1078 : Tree 11 := .close 36 0x917676858675716561848653538263728732853276913210537631766385716591a46184637276913120321064a982a6537631766385a475a7657465a26571652165615276918541
private theorem box36647_14_gram1078_checked : box36647_14_gram1078.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1077_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1078_run (by decide +kernel)

private def box36647_14_gram1079_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram1077_right.bind (run row36647Orientation.signs 1 0x8654))).map Grid.toRows)
private def box36647_14_gram1079_run0 : Option (Grid 11) := box36647_14_gram1079_run0Rows.map Grid.ofRows
private theorem box36647_14_gram1079_run0_eq : (box36647_14_gram1077_right.bind (run row36647Orientation.signs 1 0x8654)) = box36647_14_gram1079_run0 := by decide +kernel

private theorem box36647_14_gram1079_run : box36647_14_gram1077_right.bind (run row36647Orientation.signs 1 0x8654) = box36647_14_gram1079_run0 :=
  box36647_14_gram1079_run0_eq

def box36647_14_gram1079 : Tree 11 := .close 1 0x8654
private theorem box36647_14_gram1079_checked : box36647_14_gram1079.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1077_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram1079_run (by decide +kernel)

def box36647_14_gram1077 : Tree 11 := .split 86 0x81a963a85397a385a96193618541312081a963a821767195a3859584618498647691a961854164a981a9719595846184986495a1a96164a981a9538791a4859461849864874295a1a961425164a981a9a475216591a461842184986482546152a791a961425164a981a921a9428591a485946184615295a1a96164a981a921a9a98691a4618498647154615264a981a921a998a682a6a9869276746598a491a4a964865491548154a4519541 5 6 (77382656350752) box36647_14_gram1078 box36647_14_gram1079
private theorem box36647_14_gram1077_checked : box36647_14_gram1077.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1061_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1077_run box36647_14_gram1077_left_eq box36647_14_gram1077_right_eq box36647_14_gram1078_checked box36647_14_gram1079_checked

def box36647_14_gram1061 : Tree 11 := .split 1 0xa265 4 5 (176009099206376) box36647_14_gram1062 box36647_14_gram1077
theorem box36647_14_gram1061_checked : box36647_14_gram1061.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram1055_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram1061_run box36647_14_gram1061_left_eq box36647_14_gram1061_right_eq box36647_14_gram1062_checked box36647_14_gram1077_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
