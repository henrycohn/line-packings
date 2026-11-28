module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box03.Bounds

/-! # Gram checks for row 36647 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_3_gram124_run : box36647_3_gram108_right.bind (run row36647Orientation.signs 0 0x0) = box36647_3_gram108_right :=
  run_from_zero row36647Orientation.signs 0 box36647_3_gram108_right

private def box36647_3_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram108_right 0 0 4 6 (-170209619367750) false).map Grid.toRows)
private def box36647_3_gram124_left : Option (Grid 11) := box36647_3_gram124_leftRows.map Grid.ofRows
private theorem box36647_3_gram124_left_eq : splitChild? row36647Orientation.signs box36647_3_gram108_right 0 0 4 6 (-170209619367750) false = box36647_3_gram124_left := by decide +kernel

private def box36647_3_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram108_right 0 0 4 6 (-170209619367750) true).map Grid.toRows)
private def box36647_3_gram124_right : Option (Grid 11) := box36647_3_gram124_rightRows.map Grid.ofRows
private theorem box36647_3_gram124_right_eq : splitChild? row36647Orientation.signs box36647_3_gram108_right 0 0 4 6 (-170209619367750) true = box36647_3_gram124_right := by decide +kernel

private def box36647_3_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram124_left.bind (run row36647Orientation.signs 3 0x9864a4968694))).map Grid.toRows)
private def box36647_3_gram125_run0 : Option (Grid 11) := box36647_3_gram125_run0Rows.map Grid.ofRows
private theorem box36647_3_gram125_run0_eq : (box36647_3_gram124_left.bind (run row36647Orientation.signs 3 0x9864a4968694)) = box36647_3_gram125_run0 := by decide +kernel

private theorem box36647_3_gram125_run : box36647_3_gram124_left.bind (run row36647Orientation.signs 3 0x9864a4968694) = box36647_3_gram125_run0 :=
  box36647_3_gram125_run0_eq

private def box36647_3_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram125_run0 0 0 5 6 (118754469714581) false).map Grid.toRows)
private def box36647_3_gram125_left : Option (Grid 11) := box36647_3_gram125_leftRows.map Grid.ofRows
private theorem box36647_3_gram125_left_eq : splitChild? row36647Orientation.signs box36647_3_gram125_run0 0 0 5 6 (118754469714581) false = box36647_3_gram125_left := by decide +kernel

private def box36647_3_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram125_run0 0 0 5 6 (118754469714581) true).map Grid.toRows)
private def box36647_3_gram125_right : Option (Grid 11) := box36647_3_gram125_rightRows.map Grid.ofRows
private theorem box36647_3_gram125_right_eq : splitChild? row36647Orientation.signs box36647_3_gram125_run0 0 0 5 6 (118754469714581) true = box36647_3_gram125_right := by decide +kernel

private def box36647_3_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram125_left.bind (run row36647Orientation.signs 3 0x42a69276a265))).map Grid.toRows)
private def box36647_3_gram126_run0 : Option (Grid 11) := box36647_3_gram126_run0Rows.map Grid.ofRows
private theorem box36647_3_gram126_run0_eq : (box36647_3_gram125_left.bind (run row36647Orientation.signs 3 0x42a69276a265)) = box36647_3_gram126_run0 := by decide +kernel

private theorem box36647_3_gram126_run : box36647_3_gram125_left.bind (run row36647Orientation.signs 3 0x42a69276a265) = box36647_3_gram126_run0 :=
  box36647_3_gram126_run0_eq

private def box36647_3_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram126_run0 0 0 4 5 (80163107474706) false).map Grid.toRows)
private def box36647_3_gram126_left : Option (Grid 11) := box36647_3_gram126_leftRows.map Grid.ofRows
private theorem box36647_3_gram126_left_eq : splitChild? row36647Orientation.signs box36647_3_gram126_run0 0 0 4 5 (80163107474706) false = box36647_3_gram126_left := by decide +kernel

private def box36647_3_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram126_run0 0 0 4 5 (80163107474706) true).map Grid.toRows)
private def box36647_3_gram126_right : Option (Grid 11) := box36647_3_gram126_rightRows.map Grid.ofRows
private theorem box36647_3_gram126_right_eq : splitChild? row36647Orientation.signs box36647_3_gram126_run0 0 0 4 5 (80163107474706) true = box36647_3_gram126_right := by decide +kernel

private def box36647_3_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram126_left.bind (run row36647Orientation.signs 8 0x31208541321082a642a681a6a465a16561546452615260522154a0525021312042a6a46586942154a4526452425121a66194915442659564))).map Grid.toRows)
private def box36647_3_gram127_run0 : Option (Grid 11) := box36647_3_gram127_run0Rows.map Grid.ofRows
private theorem box36647_3_gram127_run0_eq : (box36647_3_gram126_left.bind (run row36647Orientation.signs 8 0x31208541321082a642a681a6a465a16561546452615260522154a0525021312042a6a46586942154a4526452425121a66194915442659564)) = box36647_3_gram127_run0 := by decide +kernel

private def box36647_3_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram127_run0.bind (run row36647Orientation.signs 8 0x31208541321082a642a681a6a465a16561546452615260522154a0525021312042a6a46586942154))).map Grid.toRows)
private def box36647_3_gram127_run8 : Option (Grid 11) := box36647_3_gram127_run8Rows.map Grid.ofRows
private theorem box36647_3_gram127_run8_eq : (box36647_3_gram127_run0.bind (run row36647Orientation.signs 8 0x31208541321082a642a681a6a465a16561546452615260522154a0525021312042a6a46586942154)) = box36647_3_gram127_run8 := by decide +kernel

private def box36647_3_gram127_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram127_run8.bind (run row36647Orientation.signs 8 0x31208541321082a642a681a6a465a1656154645261526052))).map Grid.toRows)
private def box36647_3_gram127_run16 : Option (Grid 11) := box36647_3_gram127_run16Rows.map Grid.ofRows
private theorem box36647_3_gram127_run16_eq : (box36647_3_gram127_run8.bind (run row36647Orientation.signs 8 0x31208541321082a642a681a6a465a1656154645261526052)) = box36647_3_gram127_run16 := by decide +kernel

private def box36647_3_gram127_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram127_run16.bind (run row36647Orientation.signs 4 0x31208541321082a6))).map Grid.toRows)
private def box36647_3_gram127_run24 : Option (Grid 11) := box36647_3_gram127_run24Rows.map Grid.ofRows
private theorem box36647_3_gram127_run24_eq : (box36647_3_gram127_run16.bind (run row36647Orientation.signs 4 0x31208541321082a6)) = box36647_3_gram127_run24 := by decide +kernel

private theorem box36647_3_gram127_run : box36647_3_gram126_left.bind (run row36647Orientation.signs 28 0x31208541321082a642a681a6a465a16561546452615260522154a0525021312042a6a46586942154a4526452425121a66194915442659564) = box36647_3_gram127_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x31208541321082a642a681a6a465a16561546452615260522154a0525021312042a6a46586942154a4526452425121a66194915442659564 box36647_3_gram127_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x31208541321082a642a681a6a465a16561546452615260522154a0525021312042a6a46586942154 box36647_3_gram127_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x31208541321082a642a681a6a465a1656154645261526052 box36647_3_gram127_run16_eq (box36647_3_gram127_run24_eq)))

private def box36647_3_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram127_run24 0 0 5 6 (106225664930832) false).map Grid.toRows)
private def box36647_3_gram127_left : Option (Grid 11) := box36647_3_gram127_leftRows.map Grid.ofRows
private theorem box36647_3_gram127_left_eq : splitChild? row36647Orientation.signs box36647_3_gram127_run24 0 0 5 6 (106225664930832) false = box36647_3_gram127_left := by decide +kernel

private def box36647_3_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram127_run24 0 0 5 6 (106225664930832) true).map Grid.toRows)
private def box36647_3_gram127_right : Option (Grid 11) := box36647_3_gram127_rightRows.map Grid.ofRows
private theorem box36647_3_gram127_right_eq : splitChild? row36647Orientation.signs box36647_3_gram127_run24 0 0 5 6 (106225664930832) true = box36647_3_gram127_right := by decide +kernel

private def box36647_3_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram127_left.bind (run row36647Orientation.signs 3 0x546161546152))).map Grid.toRows)
private def box36647_3_gram128_run0 : Option (Grid 11) := box36647_3_gram128_run0Rows.map Grid.ofRows
private theorem box36647_3_gram128_run0_eq : (box36647_3_gram127_left.bind (run row36647Orientation.signs 3 0x546161546152)) = box36647_3_gram128_run0 := by decide +kernel

private theorem box36647_3_gram128_run : box36647_3_gram127_left.bind (run row36647Orientation.signs 3 0x546161546152) = box36647_3_gram128_run0 :=
  box36647_3_gram128_run0_eq

def box36647_3_gram128 : Tree 11 := .close 3 0x546161546152
private theorem box36647_3_gram128_checked : box36647_3_gram128.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram127_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram128_run (by decide +kernel)

private def box36647_3_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram127_right.bind (run row36647Orientation.signs 8 0xa432a461324043a840a842a6a465a084a392a462645293a192a1a961806140518041a0215021321042a681a6927686a5a465a265a165216586949154615464526152605285429561506176514051502131203210))).map Grid.toRows)
private def box36647_3_gram129_run0 : Option (Grid 11) := box36647_3_gram129_run0Rows.map Grid.ofRows
private theorem box36647_3_gram129_run0_eq : (box36647_3_gram127_right.bind (run row36647Orientation.signs 8 0xa432a461324043a840a842a6a465a084a392a462645293a192a1a961806140518041a0215021321042a681a6927686a5a465a265a165216586949154615464526152605285429561506176514051502131203210)) = box36647_3_gram129_run0 := by decide +kernel

private def box36647_3_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram129_run0.bind (run row36647Orientation.signs 8 0xa432a461324043a840a842a6a465a084a392a462645293a192a1a961806140518041a0215021321042a681a6927686a5a465a265a1652165869491546154645261526052))).map Grid.toRows)
private def box36647_3_gram129_run8 : Option (Grid 11) := box36647_3_gram129_run8Rows.map Grid.ofRows
private theorem box36647_3_gram129_run8_eq : (box36647_3_gram129_run0.bind (run row36647Orientation.signs 8 0xa432a461324043a840a842a6a465a084a392a462645293a192a1a961806140518041a0215021321042a681a6927686a5a465a265a1652165869491546154645261526052)) = box36647_3_gram129_run8 := by decide +kernel

private def box36647_3_gram129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram129_run8.bind (run row36647Orientation.signs 8 0xa432a461324043a840a842a6a465a084a392a462645293a192a1a961806140518041a0215021321042a681a6927686a5a465a265))).map Grid.toRows)
private def box36647_3_gram129_run16 : Option (Grid 11) := box36647_3_gram129_run16Rows.map Grid.ofRows
private theorem box36647_3_gram129_run16_eq : (box36647_3_gram129_run8.bind (run row36647Orientation.signs 8 0xa432a461324043a840a842a6a465a084a392a462645293a192a1a961806140518041a0215021321042a681a6927686a5a465a265)) = box36647_3_gram129_run16 := by decide +kernel

private def box36647_3_gram129_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram129_run16.bind (run row36647Orientation.signs 8 0xa432a461324043a840a842a6a465a084a392a462645293a192a1a961806140518041a021))).map Grid.toRows)
private def box36647_3_gram129_run24 : Option (Grid 11) := box36647_3_gram129_run24Rows.map Grid.ofRows
private theorem box36647_3_gram129_run24_eq : (box36647_3_gram129_run16.bind (run row36647Orientation.signs 8 0xa432a461324043a840a842a6a465a084a392a462645293a192a1a961806140518041a021)) = box36647_3_gram129_run24 := by decide +kernel

private def box36647_3_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram129_run24.bind (run row36647Orientation.signs 8 0xa432a461324043a840a842a6a465a084a392a462))).map Grid.toRows)
private def box36647_3_gram129_run32 : Option (Grid 11) := box36647_3_gram129_run32Rows.map Grid.ofRows
private theorem box36647_3_gram129_run32_eq : (box36647_3_gram129_run24.bind (run row36647Orientation.signs 8 0xa432a461324043a840a842a6a465a084a392a462)) = box36647_3_gram129_run32 := by decide +kernel

private def box36647_3_gram129_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram129_run32.bind (run row36647Orientation.signs 2 0xa432a461))).map Grid.toRows)
private def box36647_3_gram129_run40 : Option (Grid 11) := box36647_3_gram129_run40Rows.map Grid.ofRows
private theorem box36647_3_gram129_run40_eq : (box36647_3_gram129_run32.bind (run row36647Orientation.signs 2 0xa432a461)) = box36647_3_gram129_run40 := by decide +kernel

private theorem box36647_3_gram129_run : box36647_3_gram127_right.bind (run row36647Orientation.signs 42 0xa432a461324043a840a842a6a465a084a392a462645293a192a1a961806140518041a0215021321042a681a6927686a5a465a265a165216586949154615464526152605285429561506176514051502131203210) = box36647_3_gram129_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0xa432a461324043a840a842a6a465a084a392a462645293a192a1a961806140518041a0215021321042a681a6927686a5a465a265a165216586949154615464526152605285429561506176514051502131203210 box36647_3_gram129_run0_eq (run_from_eq row36647Orientation.signs 8 26 0xa432a461324043a840a842a6a465a084a392a462645293a192a1a961806140518041a0215021321042a681a6927686a5a465a265a1652165869491546154645261526052 box36647_3_gram129_run8_eq (run_from_eq row36647Orientation.signs 8 18 0xa432a461324043a840a842a6a465a084a392a462645293a192a1a961806140518041a0215021321042a681a6927686a5a465a265 box36647_3_gram129_run16_eq (run_from_eq row36647Orientation.signs 8 10 0xa432a461324043a840a842a6a465a084a392a462645293a192a1a961806140518041a021 box36647_3_gram129_run24_eq (run_from_eq row36647Orientation.signs 8 2 0xa432a461324043a840a842a6a465a084a392a462 box36647_3_gram129_run32_eq (box36647_3_gram129_run40_eq)))))

def box36647_3_gram129 : Tree 11 := .close 42 0xa432a461324043a840a842a6a465a084a392a462645293a192a1a961806140518041a0215021321042a681a6927686a5a465a265a165216586949154615464526152605285429561506176514051502131203210
private theorem box36647_3_gram129_checked : box36647_3_gram129.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram127_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram129_run (by decide +kernel)

def box36647_3_gram127 : Tree 11 := .split 28 0x31208541321082a642a681a6a465a16561546452615260522154a0525021312042a6a46586942154a4526452425121a66194915442659564 5 6 (106225664930832) box36647_3_gram128 box36647_3_gram129
private theorem box36647_3_gram127_checked : box36647_3_gram127.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram126_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram127_run box36647_3_gram127_left_eq box36647_3_gram127_right_eq box36647_3_gram128_checked box36647_3_gram129_checked

private def box36647_3_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram126_right.bind (run row36647Orientation.signs 3 0x9154a4659564))).map Grid.toRows)
private def box36647_3_gram130_run0 : Option (Grid 11) := box36647_3_gram130_run0Rows.map Grid.ofRows
private theorem box36647_3_gram130_run0_eq : (box36647_3_gram126_right.bind (run row36647Orientation.signs 3 0x9154a4659564)) = box36647_3_gram130_run0 := by decide +kernel

private theorem box36647_3_gram130_run : box36647_3_gram126_right.bind (run row36647Orientation.signs 3 0x9154a4659564) = box36647_3_gram130_run0 :=
  box36647_3_gram130_run0_eq

private def box36647_3_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram130_run0 0 0 4 6 (-183073406781042) false).map Grid.toRows)
private def box36647_3_gram130_left : Option (Grid 11) := box36647_3_gram130_leftRows.map Grid.ofRows
private theorem box36647_3_gram130_left_eq : splitChild? row36647Orientation.signs box36647_3_gram130_run0 0 0 4 6 (-183073406781042) false = box36647_3_gram130_left := by decide +kernel

private def box36647_3_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram130_run0 0 0 4 6 (-183073406781042) true).map Grid.toRows)
private def box36647_3_gram130_right : Option (Grid 11) := box36647_3_gram130_rightRows.map Grid.ofRows
private theorem box36647_3_gram130_right_eq : splitChild? row36647Orientation.signs box36647_3_gram130_run0 0 0 4 6 (-183073406781042) true = box36647_3_gram130_right := by decide +kernel

private def box36647_3_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram130_left.bind (run row36647Orientation.signs 8 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8539785a682a64296927686a57195a165216561843184986491547692956293a192a18691a96195614051854150213120321081a9927686a5a1659864916491546154a9619561765131203210618481548542312082a686a582542154615285424251854181a921a9a9649154715482a642a6a4969276a4657465869495647654))).map Grid.toRows)
private def box36647_3_gram131_run0 : Option (Grid 11) := box36647_3_gram131_run0Rows.map Grid.ofRows
private theorem box36647_3_gram131_run0_eq : (box36647_3_gram130_left.bind (run row36647Orientation.signs 8 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8539785a682a64296927686a57195a165216561843184986491547692956293a192a18691a96195614051854150213120321081a9927686a5a1659864916491546154a9619561765131203210618481548542312082a686a582542154615285424251854181a921a9a9649154715482a642a6a4969276a4657465869495647654)) = box36647_3_gram131_run0 := by decide +kernel

private def box36647_3_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram131_run0.bind (run row36647Orientation.signs 8 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8539785a682a64296927686a57195a165216561843184986491547692956293a192a18691a96195614051854150213120321081a9927686a5a1659864916491546154a9619561765131203210618481548542312082a686a582542154615285424251854181a921a9a9649154715482a6))).map Grid.toRows)
private def box36647_3_gram131_run8 : Option (Grid 11) := box36647_3_gram131_run8Rows.map Grid.ofRows
private theorem box36647_3_gram131_run8_eq : (box36647_3_gram131_run0.bind (run row36647Orientation.signs 8 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8539785a682a64296927686a57195a165216561843184986491547692956293a192a18691a96195614051854150213120321081a9927686a5a1659864916491546154a9619561765131203210618481548542312082a686a582542154615285424251854181a921a9a9649154715482a6)) = box36647_3_gram131_run8 := by decide +kernel

private def box36647_3_gram131_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram131_run8.bind (run row36647Orientation.signs 8 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8539785a682a64296927686a57195a165216561843184986491547692956293a192a18691a96195614051854150213120321081a9927686a5a1659864916491546154a9619561765131203210618481548542312082a686a58254215461528542))).map Grid.toRows)
private def box36647_3_gram131_run16 : Option (Grid 11) := box36647_3_gram131_run16Rows.map Grid.ofRows
private theorem box36647_3_gram131_run16_eq : (box36647_3_gram131_run8.bind (run row36647Orientation.signs 8 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8539785a682a64296927686a57195a165216561843184986491547692956293a192a18691a96195614051854150213120321081a9927686a5a1659864916491546154a9619561765131203210618481548542312082a686a58254215461528542)) = box36647_3_gram131_run16 := by decide +kernel

private def box36647_3_gram131_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram131_run16.bind (run row36647Orientation.signs 8 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8539785a682a64296927686a57195a165216561843184986491547692956293a192a18691a96195614051854150213120321081a9927686a5a1659864916491546154a961956176513120321061848154))).map Grid.toRows)
private def box36647_3_gram131_run24 : Option (Grid 11) := box36647_3_gram131_run24Rows.map Grid.ofRows
private theorem box36647_3_gram131_run24_eq : (box36647_3_gram131_run16.bind (run row36647Orientation.signs 8 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8539785a682a64296927686a57195a165216561843184986491547692956293a192a18691a96195614051854150213120321081a9927686a5a1659864916491546154a961956176513120321061848154)) = box36647_3_gram131_run24 := by decide +kernel

private def box36647_3_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram131_run24.bind (run row36647Orientation.signs 8 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8539785a682a64296927686a57195a165216561843184986491547692956293a192a18691a96195614051854150213120321081a9927686a5a165986491649154))).map Grid.toRows)
private def box36647_3_gram131_run32 : Option (Grid 11) := box36647_3_gram131_run32Rows.map Grid.ofRows
private theorem box36647_3_gram131_run32_eq : (box36647_3_gram131_run24.bind (run row36647Orientation.signs 8 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8539785a682a64296927686a57195a165216561843184986491547692956293a192a18691a96195614051854150213120321081a9927686a5a165986491649154)) = box36647_3_gram131_run32 := by decide +kernel

private def box36647_3_gram131_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram131_run32.bind (run row36647Orientation.signs 8 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8539785a682a64296927686a57195a165216561843184986491547692956293a192a18691a96195614051854150213120))).map Grid.toRows)
private def box36647_3_gram131_run40 : Option (Grid 11) := box36647_3_gram131_run40Rows.map Grid.ofRows
private theorem box36647_3_gram131_run40_eq : (box36647_3_gram131_run32.bind (run row36647Orientation.signs 8 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8539785a682a64296927686a57195a165216561843184986491547692956293a192a18691a96195614051854150213120)) = box36647_3_gram131_run40 := by decide +kernel

private def box36647_3_gram131_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram131_run40.bind (run row36647Orientation.signs 8 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8539785a682a64296927686a57195a165216561843184986491547692956293a1))).map Grid.toRows)
private def box36647_3_gram131_run48 : Option (Grid 11) := box36647_3_gram131_run48Rows.map Grid.ofRows
private theorem box36647_3_gram131_run48_eq : (box36647_3_gram131_run40.bind (run row36647Orientation.signs 8 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8539785a682a64296927686a57195a165216561843184986491547692956293a1)) = box36647_3_gram131_run48 := by decide +kernel

private def box36647_3_gram131_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram131_run48.bind (run row36647Orientation.signs 8 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8539785a682a64296927686a57195a165))).map Grid.toRows)
private def box36647_3_gram131_run56 : Option (Grid 11) := box36647_3_gram131_run56Rows.map Grid.ofRows
private theorem box36647_3_gram131_run56_eq : (box36647_3_gram131_run48.bind (run row36647Orientation.signs 8 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8539785a682a64296927686a57195a165)) = box36647_3_gram131_run56 := by decide +kernel

private def box36647_3_gram131_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram131_run56.bind (run row36647Orientation.signs 8 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8))).map Grid.toRows)
private def box36647_3_gram131_run64 : Option (Grid 11) := box36647_3_gram131_run64Rows.map Grid.ofRows
private theorem box36647_3_gram131_run64_eq : (box36647_3_gram131_run56.bind (run row36647Orientation.signs 8 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8)) = box36647_3_gram131_run64 := by decide +kernel

private def box36647_3_gram131_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram131_run64.bind (run row36647Orientation.signs 8 0x5320321053973297927672a593543154215450834382937280425042a79176914081))).map Grid.toRows)
private def box36647_3_gram131_run72 : Option (Grid 11) := box36647_3_gram131_run72Rows.map Grid.ofRows
private theorem box36647_3_gram131_run72_eq : (box36647_3_gram131_run64.bind (run row36647Orientation.signs 8 0x5320321053973297927672a593543154215450834382937280425042a79176914081)) = box36647_3_gram131_run72 := by decide +kernel

private def box36647_3_gram131_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram131_run72.bind (run row36647Orientation.signs 8 0x5320321053973297927672a5935431542154))).map Grid.toRows)
private def box36647_3_gram131_run80 : Option (Grid 11) := box36647_3_gram131_run80Rows.map Grid.ofRows
private theorem box36647_3_gram131_run80_eq : (box36647_3_gram131_run72.bind (run row36647Orientation.signs 8 0x5320321053973297927672a5935431542154)) = box36647_3_gram131_run80 := by decide +kernel

private def box36647_3_gram131_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram131_run80.bind (run row36647Orientation.signs 1 0x5320))).map Grid.toRows)
private def box36647_3_gram131_run88 : Option (Grid 11) := box36647_3_gram131_run88Rows.map Grid.ofRows
private theorem box36647_3_gram131_run88_eq : (box36647_3_gram131_run80.bind (run row36647Orientation.signs 1 0x5320)) = box36647_3_gram131_run88 := by decide +kernel

private theorem box36647_3_gram131_run : box36647_3_gram130_left.bind (run row36647Orientation.signs 89 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8539785a682a64296927686a57195a165216561843184986491547692956293a192a18691a96195614051854150213120321081a9927686a5a1659864916491546154a9619561765131203210618481548542312082a686a582542154615285424251854181a921a9a9649154715482a642a6a4969276a4657465869495647654) = box36647_3_gram131_run88 :=
  run_from_eq row36647Orientation.signs 8 81 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8539785a682a64296927686a57195a165216561843184986491547692956293a192a18691a96195614051854150213120321081a9927686a5a1659864916491546154a9619561765131203210618481548542312082a686a582542154615285424251854181a921a9a9649154715482a642a6a4969276a4657465869495647654 box36647_3_gram131_run0_eq (run_from_eq row36647Orientation.signs 8 73 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8539785a682a64296927686a57195a165216561843184986491547692956293a192a18691a96195614051854150213120321081a9927686a5a1659864916491546154a9619561765131203210618481548542312082a686a582542154615285424251854181a921a9a9649154715482a6 box36647_3_gram131_run8_eq (run_from_eq row36647Orientation.signs 8 65 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8539785a682a64296927686a57195a165216561843184986491547692956293a192a18691a96195614051854150213120321081a9927686a5a1659864916491546154a9619561765131203210618481548542312082a686a58254215461528542 box36647_3_gram131_run16_eq (run_from_eq row36647Orientation.signs 8 57 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8539785a682a64296927686a57195a165216561843184986491547692956293a192a18691a96195614051854150213120321081a9927686a5a1659864916491546154a961956176513120321061848154 box36647_3_gram131_run24_eq (run_from_eq row36647Orientation.signs 8 49 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8539785a682a64296927686a57195a165216561843184986491547692956293a192a18691a96195614051854150213120321081a9927686a5a165986491649154 box36647_3_gram131_run32_eq (run_from_eq row36647Orientation.signs 8 41 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8539785a682a64296927686a57195a165216561843184986491547692956293a192a18691a96195614051854150213120 box36647_3_gram131_run40_eq (run_from_eq row36647Orientation.signs 8 33 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8539785a682a64296927686a57195a165216561843184986491547692956293a1 box36647_3_gram131_run48_eq (run_from_eq row36647Orientation.signs 8 25 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8539785a682a64296927686a57195a165 box36647_3_gram131_run56_eq (run_from_eq row36647Orientation.signs 8 17 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8 box36647_3_gram131_run64_eq (run_from_eq row36647Orientation.signs 8 9 0x5320321053973297927672a593543154215450834382937280425042a79176914081 box36647_3_gram131_run72_eq (run_from_eq row36647Orientation.signs 8 1 0x5320321053973297927672a5935431542154 box36647_3_gram131_run80_eq (box36647_3_gram131_run88_eq)))))))))))

def box36647_3_gram131 : Tree 11 := .close 89 0x5320321053973297927672a593543154215450834382937280425042a79176914081a961956180413120321085a981a995a8539785a682a64296927686a57195a165216561843184986491547692956293a192a18691a96195614051854150213120321081a9927686a5a1659864916491546154a9619561765131203210618481548542312082a686a582542154615285424251854181a921a9a9649154715482a642a6a4969276a4657465869495647654
private theorem box36647_3_gram131_checked : box36647_3_gram131.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram130_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram131_run (by decide +kernel)

private def box36647_3_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram130_right.bind (run row36647Orientation.signs 8 0x654242512154425121a942a6a465a964))).map Grid.toRows)
private def box36647_3_gram132_run0 : Option (Grid 11) := box36647_3_gram132_run0Rows.map Grid.ofRows
private theorem box36647_3_gram132_run0_eq : (box36647_3_gram130_right.bind (run row36647Orientation.signs 8 0x654242512154425121a942a6a465a964)) = box36647_3_gram132_run0 := by decide +kernel

private theorem box36647_3_gram132_run : box36647_3_gram130_right.bind (run row36647Orientation.signs 8 0x654242512154425121a942a6a465a964) = box36647_3_gram132_run0 :=
  box36647_3_gram132_run0_eq

def box36647_3_gram132 : Tree 11 := .close 8 0x654242512154425121a942a6a465a964
private theorem box36647_3_gram132_checked : box36647_3_gram132.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram130_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram132_run (by decide +kernel)

def box36647_3_gram130 : Tree 11 := .split 3 0x9154a4659564 4 6 (-183073406781042) box36647_3_gram131 box36647_3_gram132
private theorem box36647_3_gram130_checked : box36647_3_gram130.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram126_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram130_run box36647_3_gram130_left_eq box36647_3_gram130_right_eq box36647_3_gram131_checked box36647_3_gram132_checked

def box36647_3_gram126 : Tree 11 := .split 3 0x42a69276a265 4 5 (80163107474706) box36647_3_gram127 box36647_3_gram130
private theorem box36647_3_gram126_checked : box36647_3_gram126.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram125_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram126_run box36647_3_gram126_left_eq box36647_3_gram126_right_eq box36647_3_gram127_checked box36647_3_gram130_checked

private def box36647_3_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram125_right.bind (run row36647Orientation.signs 8 0x81a921a9a964a452425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a14251a9649154927621a5a26595647652))).map Grid.toRows)
private def box36647_3_gram133_run0 : Option (Grid 11) := box36647_3_gram133_run0Rows.map Grid.ofRows
private theorem box36647_3_gram133_run0_eq : (box36647_3_gram125_right.bind (run row36647Orientation.signs 8 0x81a921a9a964a452425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a14251a9649154927621a5a26595647652)) = box36647_3_gram133_run0 := by decide +kernel

private def box36647_3_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram133_run0.bind (run row36647Orientation.signs 8 0x81a921a9a964a452425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a1))).map Grid.toRows)
private def box36647_3_gram133_run8 : Option (Grid 11) := box36647_3_gram133_run8Rows.map Grid.ofRows
private theorem box36647_3_gram133_run8_eq : (box36647_3_gram133_run0.bind (run row36647Orientation.signs 8 0x81a921a9a964a452425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a1)) = box36647_3_gram133_run8 := by decide +kernel

private def box36647_3_gram133_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram133_run8.bind (run row36647Orientation.signs 8 0x81a921a9a964a452425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964))).map Grid.toRows)
private def box36647_3_gram133_run16 : Option (Grid 11) := box36647_3_gram133_run16Rows.map Grid.ofRows
private theorem box36647_3_gram133_run16_eq : (box36647_3_gram133_run8.bind (run row36647Orientation.signs 8 0x81a921a9a964a452425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964)) = box36647_3_gram133_run16 := by decide +kernel

private def box36647_3_gram133_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram133_run16.bind (run row36647Orientation.signs 8 0x81a921a9a964a452425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9))).map Grid.toRows)
private def box36647_3_gram133_run24 : Option (Grid 11) := box36647_3_gram133_run24Rows.map Grid.ofRows
private theorem box36647_3_gram133_run24_eq : (box36647_3_gram133_run16.bind (run row36647Orientation.signs 8 0x81a921a9a964a452425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9)) = box36647_3_gram133_run24 := by decide +kernel

private def box36647_3_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram133_run24.bind (run row36647Orientation.signs 8 0x81a921a9a964a452425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1))).map Grid.toRows)
private def box36647_3_gram133_run32 : Option (Grid 11) := box36647_3_gram133_run32Rows.map Grid.ofRows
private theorem box36647_3_gram133_run32_eq : (box36647_3_gram133_run24.bind (run row36647Orientation.signs 8 0x81a921a9a964a452425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1)) = box36647_3_gram133_run32 := by decide +kernel

private def box36647_3_gram133_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram133_run32.bind (run row36647Orientation.signs 8 0x81a921a9a964a452425121a94296a964a45292a1425121a94296a964))).map Grid.toRows)
private def box36647_3_gram133_run40 : Option (Grid 11) := box36647_3_gram133_run40Rows.map Grid.ofRows
private theorem box36647_3_gram133_run40_eq : (box36647_3_gram133_run32.bind (run row36647Orientation.signs 8 0x81a921a9a964a452425121a94296a964a45292a1425121a94296a964)) = box36647_3_gram133_run40 := by decide +kernel

private def box36647_3_gram133_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram133_run40.bind (run row36647Orientation.signs 6 0x81a921a9a964a452425121a9))).map Grid.toRows)
private def box36647_3_gram133_run48 : Option (Grid 11) := box36647_3_gram133_run48Rows.map Grid.ofRows
private theorem box36647_3_gram133_run48_eq : (box36647_3_gram133_run40.bind (run row36647Orientation.signs 6 0x81a921a9a964a452425121a9)) = box36647_3_gram133_run48 := by decide +kernel

private theorem box36647_3_gram133_run : box36647_3_gram125_right.bind (run row36647Orientation.signs 54 0x81a921a9a964a452425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a14251a9649154927621a5a26595647652) = box36647_3_gram133_run48 :=
  run_from_eq row36647Orientation.signs 8 46 0x81a921a9a964a452425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a14251a9649154927621a5a26595647652 box36647_3_gram133_run0_eq (run_from_eq row36647Orientation.signs 8 38 0x81a921a9a964a452425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a1 box36647_3_gram133_run8_eq (run_from_eq row36647Orientation.signs 8 30 0x81a921a9a964a452425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964 box36647_3_gram133_run16_eq (run_from_eq row36647Orientation.signs 8 22 0x81a921a9a964a452425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9 box36647_3_gram133_run24_eq (run_from_eq row36647Orientation.signs 8 14 0x81a921a9a964a452425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1 box36647_3_gram133_run32_eq (run_from_eq row36647Orientation.signs 8 6 0x81a921a9a964a452425121a94296a964a45292a1425121a94296a964 box36647_3_gram133_run40_eq (box36647_3_gram133_run48_eq))))))

private def box36647_3_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram133_run48 0 0 4 5 (80163107474706) false).map Grid.toRows)
private def box36647_3_gram133_left : Option (Grid 11) := box36647_3_gram133_leftRows.map Grid.ofRows
private theorem box36647_3_gram133_left_eq : splitChild? row36647Orientation.signs box36647_3_gram133_run48 0 0 4 5 (80163107474706) false = box36647_3_gram133_left := by decide +kernel

private def box36647_3_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram133_run48 0 0 4 5 (80163107474706) true).map Grid.toRows)
private def box36647_3_gram133_right : Option (Grid 11) := box36647_3_gram133_rightRows.map Grid.ofRows
private theorem box36647_3_gram133_right_eq : splitChild? row36647Orientation.signs box36647_3_gram133_run48 0 0 4 5 (80163107474706) true = box36647_3_gram133_right := by decide +kernel

private def box36647_3_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram133_left.bind (run row36647Orientation.signs 8 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a642969276985491547692a492a3929562954293a192a1a9614051a02150213120321085a98254915421549562a452615292a1a961854181a942969154215495626152a05292a1a9615021312032104296915421549562615292a1a961425131204296619491542154615292a1a961425121a96194a96495649154a45261524251))).map Grid.toRows)
private def box36647_3_gram134_run0 : Option (Grid 11) := box36647_3_gram134_run0Rows.map Grid.ofRows
private theorem box36647_3_gram134_run0_eq : (box36647_3_gram133_left.bind (run row36647Orientation.signs 8 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a642969276985491547692a492a3929562954293a192a1a9614051a02150213120321085a98254915421549562a452615292a1a961854181a942969154215495626152a05292a1a9615021312032104296915421549562615292a1a961425131204296619491542154615292a1a961425121a96194a96495649154a45261524251)) = box36647_3_gram134_run0 := by decide +kernel

private def box36647_3_gram134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram134_run0.bind (run row36647Orientation.signs 8 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a642969276985491547692a492a3929562954293a192a1a9614051a02150213120321085a98254915421549562a452615292a1a961854181a942969154215495626152a05292a1a9615021312032104296915421549562615292a1a961425131204296619491542154615292a1a9614251))).map Grid.toRows)
private def box36647_3_gram134_run8 : Option (Grid 11) := box36647_3_gram134_run8Rows.map Grid.ofRows
private theorem box36647_3_gram134_run8_eq : (box36647_3_gram134_run0.bind (run row36647Orientation.signs 8 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a642969276985491547692a492a3929562954293a192a1a9614051a02150213120321085a98254915421549562a452615292a1a961854181a942969154215495626152a05292a1a9615021312032104296915421549562615292a1a961425131204296619491542154615292a1a9614251)) = box36647_3_gram134_run8 := by decide +kernel

private def box36647_3_gram134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram134_run8.bind (run row36647Orientation.signs 8 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a642969276985491547692a492a3929562954293a192a1a9614051a02150213120321085a98254915421549562a452615292a1a961854181a942969154215495626152a05292a1a9615021312032104296915421549562615292a1a96142513120))).map Grid.toRows)
private def box36647_3_gram134_run16 : Option (Grid 11) := box36647_3_gram134_run16Rows.map Grid.ofRows
private theorem box36647_3_gram134_run16_eq : (box36647_3_gram134_run8.bind (run row36647Orientation.signs 8 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a642969276985491547692a492a3929562954293a192a1a9614051a02150213120321085a98254915421549562a452615292a1a961854181a942969154215495626152a05292a1a9615021312032104296915421549562615292a1a96142513120)) = box36647_3_gram134_run16 := by decide +kernel

private def box36647_3_gram134_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram134_run16.bind (run row36647Orientation.signs 8 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a642969276985491547692a492a3929562954293a192a1a9614051a02150213120321085a98254915421549562a452615292a1a961854181a942969154215495626152a05292a1a9615021312032104296))).map Grid.toRows)
private def box36647_3_gram134_run24 : Option (Grid 11) := box36647_3_gram134_run24Rows.map Grid.ofRows
private theorem box36647_3_gram134_run24_eq : (box36647_3_gram134_run16.bind (run row36647Orientation.signs 8 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a642969276985491547692a492a3929562954293a192a1a9614051a02150213120321085a98254915421549562a452615292a1a961854181a942969154215495626152a05292a1a9615021312032104296)) = box36647_3_gram134_run24 := by decide +kernel

private def box36647_3_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram134_run24.bind (run row36647Orientation.signs 8 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a642969276985491547692a492a3929562954293a192a1a9614051a02150213120321085a98254915421549562a452615292a1a961854181a94296915421549562))).map Grid.toRows)
private def box36647_3_gram134_run32 : Option (Grid 11) := box36647_3_gram134_run32Rows.map Grid.ofRows
private theorem box36647_3_gram134_run32_eq : (box36647_3_gram134_run24.bind (run row36647Orientation.signs 8 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a642969276985491547692a492a3929562954293a192a1a9614051a02150213120321085a98254915421549562a452615292a1a961854181a94296915421549562)) = box36647_3_gram134_run32 := by decide +kernel

private def box36647_3_gram134_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram134_run32.bind (run row36647Orientation.signs 8 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a642969276985491547692a492a3929562954293a192a1a9614051a02150213120321085a98254915421549562a4526152))).map Grid.toRows)
private def box36647_3_gram134_run40 : Option (Grid 11) := box36647_3_gram134_run40Rows.map Grid.ofRows
private theorem box36647_3_gram134_run40_eq : (box36647_3_gram134_run32.bind (run row36647Orientation.signs 8 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a642969276985491547692a492a3929562954293a192a1a9614051a02150213120321085a98254915421549562a4526152)) = box36647_3_gram134_run40 := by decide +kernel

private def box36647_3_gram134_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram134_run40.bind (run row36647Orientation.signs 8 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a642969276985491547692a492a3929562954293a192a1a9614051a02150213120))).map Grid.toRows)
private def box36647_3_gram134_run48 : Option (Grid 11) := box36647_3_gram134_run48Rows.map Grid.ofRows
private theorem box36647_3_gram134_run48_eq : (box36647_3_gram134_run40.bind (run row36647Orientation.signs 8 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a642969276985491547692a492a3929562954293a192a1a9614051a02150213120)) = box36647_3_gram134_run48 := by decide +kernel

private def box36647_3_gram134_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram134_run48.bind (run row36647Orientation.signs 8 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a642969276985491547692a492a3929562))).map Grid.toRows)
private def box36647_3_gram134_run56 : Option (Grid 11) := box36647_3_gram134_run56Rows.map Grid.ofRows
private theorem box36647_3_gram134_run56_eq : (box36647_3_gram134_run48.bind (run row36647Orientation.signs 8 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a642969276985491547692a492a3929562)) = box36647_3_gram134_run56 := by decide +kernel

private def box36647_3_gram134_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram134_run56.bind (run row36647Orientation.signs 8 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a6))).map Grid.toRows)
private def box36647_3_gram134_run64 : Option (Grid 11) := box36647_3_gram134_run64Rows.map Grid.ofRows
private theorem box36647_3_gram134_run64_eq : (box36647_3_gram134_run56.bind (run row36647Orientation.signs 8 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a6)) = box36647_3_gram134_run64 := by decide +kernel

private def box36647_3_gram134_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram134_run64.bind (run row36647Orientation.signs 8 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1))).map Grid.toRows)
private def box36647_3_gram134_run72 : Option (Grid 11) := box36647_3_gram134_run72Rows.map Grid.ofRows
private theorem box36647_3_gram134_run72_eq : (box36647_3_gram134_run64.bind (run row36647Orientation.signs 8 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1)) = box36647_3_gram134_run72 := by decide +kernel

private def box36647_3_gram134_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram134_run72.bind (run row36647Orientation.signs 8 0xa68286528230a210321085a982a986a532a4318498548154))).map Grid.toRows)
private def box36647_3_gram134_run80 : Option (Grid 11) := box36647_3_gram134_run80Rows.map Grid.ofRows
private theorem box36647_3_gram134_run80_eq : (box36647_3_gram134_run72.bind (run row36647Orientation.signs 8 0xa68286528230a210321085a982a986a532a4318498548154)) = box36647_3_gram134_run80 := by decide +kernel

private def box36647_3_gram134_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram134_run80.bind (run row36647Orientation.signs 4 0xa68286528230a210))).map Grid.toRows)
private def box36647_3_gram134_run88 : Option (Grid 11) := box36647_3_gram134_run88Rows.map Grid.ofRows
private theorem box36647_3_gram134_run88_eq : (box36647_3_gram134_run80.bind (run row36647Orientation.signs 4 0xa68286528230a210)) = box36647_3_gram134_run88 := by decide +kernel

private theorem box36647_3_gram134_run : box36647_3_gram133_left.bind (run row36647Orientation.signs 92 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a642969276985491547692a492a3929562954293a192a1a9614051a02150213120321085a98254915421549562a452615292a1a961854181a942969154215495626152a05292a1a9615021312032104296915421549562615292a1a961425131204296619491542154615292a1a961425121a96194a96495649154a45261524251) = box36647_3_gram134_run88 :=
  run_from_eq row36647Orientation.signs 8 84 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a642969276985491547692a492a3929562954293a192a1a9614051a02150213120321085a98254915421549562a452615292a1a961854181a942969154215495626152a05292a1a9615021312032104296915421549562615292a1a961425131204296619491542154615292a1a961425121a96194a96495649154a45261524251 box36647_3_gram134_run0_eq (run_from_eq row36647Orientation.signs 8 76 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a642969276985491547692a492a3929562954293a192a1a9614051a02150213120321085a98254915421549562a452615292a1a961854181a942969154215495626152a05292a1a9615021312032104296915421549562615292a1a961425131204296619491542154615292a1a9614251 box36647_3_gram134_run8_eq (run_from_eq row36647Orientation.signs 8 68 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a642969276985491547692a492a3929562954293a192a1a9614051a02150213120321085a98254915421549562a452615292a1a961854181a942969154215495626152a05292a1a9615021312032104296915421549562615292a1a96142513120 box36647_3_gram134_run16_eq (run_from_eq row36647Orientation.signs 8 60 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a642969276985491547692a492a3929562954293a192a1a9614051a02150213120321085a98254915421549562a452615292a1a961854181a942969154215495626152a05292a1a9615021312032104296 box36647_3_gram134_run24_eq (run_from_eq row36647Orientation.signs 8 52 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a642969276985491547692a492a3929562954293a192a1a9614051a02150213120321085a98254915421549562a452615292a1a961854181a94296915421549562 box36647_3_gram134_run32_eq (run_from_eq row36647Orientation.signs 8 44 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a642969276985491547692a492a3929562954293a192a1a9614051a02150213120321085a98254915421549562a4526152 box36647_3_gram134_run40_eq (run_from_eq row36647Orientation.signs 8 36 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a642969276985491547692a492a3929562954293a192a1a9614051a02150213120 box36647_3_gram134_run48_eq (run_from_eq row36647Orientation.signs 8 28 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a642969276985491547692a492a3929562 box36647_3_gram134_run56_eq (run_from_eq row36647Orientation.signs 8 20 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a6 box36647_3_gram134_run64_eq (run_from_eq row36647Orientation.signs 8 12 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1 box36647_3_gram134_run72_eq (run_from_eq row36647Orientation.signs 8 4 0xa68286528230a210321085a982a986a532a4318498548154 box36647_3_gram134_run80_eq (box36647_3_gram134_run88_eq)))))))))))

def box36647_3_gram134 : Tree 11 := .close 92 0xa68286528230a210321085a982a986a532a4318498548154a083a49243829562a4529542a34292a1a9618041321085a982a981a943a882a642969276985491547692a492a3929562954293a192a1a9614051a02150213120321085a98254915421549562a452615292a1a961854181a942969154215495626152a05292a1a9615021312032104296915421549562615292a1a961425131204296619491542154615292a1a961425121a96194a96495649154a45261524251
private theorem box36647_3_gram134_checked : box36647_3_gram134.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram133_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram134_run (by decide +kernel)

private def box36647_3_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram133_right.bind (run row36647Orientation.signs 8 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a39295628652a4526152605295428542504293a192a1a961405150213120321082a64296927686a5618486548254915481542154769295626152854292a1a9618541312081a982a6429686a592a46184a964865491542154a4929562a4526152854292a1a9614251854181a921a982a6429692a46184a964986486549154a45261524251))).map Grid.toRows)
private def box36647_3_gram135_run0 : Option (Grid 11) := box36647_3_gram135_run0Rows.map Grid.ofRows
private theorem box36647_3_gram135_run0_eq : (box36647_3_gram133_right.bind (run row36647Orientation.signs 8 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a39295628652a4526152605295428542504293a192a1a961405150213120321082a64296927686a5618486548254915481542154769295626152854292a1a9618541312081a982a6429686a592a46184a964865491542154a4929562a4526152854292a1a9614251854181a921a982a6429692a46184a964986486549154a45261524251)) = box36647_3_gram135_run0 := by decide +kernel

private def box36647_3_gram135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram135_run0.bind (run row36647Orientation.signs 8 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a39295628652a4526152605295428542504293a192a1a961405150213120321082a64296927686a5618486548254915481542154769295626152854292a1a9618541312081a982a6429686a592a46184a964865491542154a4929562a4526152854292a1a9614251854181a921a982a6429692a4))).map Grid.toRows)
private def box36647_3_gram135_run8 : Option (Grid 11) := box36647_3_gram135_run8Rows.map Grid.ofRows
private theorem box36647_3_gram135_run8_eq : (box36647_3_gram135_run0.bind (run row36647Orientation.signs 8 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a39295628652a4526152605295428542504293a192a1a961405150213120321082a64296927686a5618486548254915481542154769295626152854292a1a9618541312081a982a6429686a592a46184a964865491542154a4929562a4526152854292a1a9614251854181a921a982a6429692a4)) = box36647_3_gram135_run8 := by decide +kernel

private def box36647_3_gram135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram135_run8.bind (run row36647Orientation.signs 8 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a39295628652a4526152605295428542504293a192a1a961405150213120321082a64296927686a5618486548254915481542154769295626152854292a1a9618541312081a982a6429686a592a46184a964865491542154a4929562a4526152854292a1))).map Grid.toRows)
private def box36647_3_gram135_run16 : Option (Grid 11) := box36647_3_gram135_run16Rows.map Grid.ofRows
private theorem box36647_3_gram135_run16_eq : (box36647_3_gram135_run8.bind (run row36647Orientation.signs 8 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a39295628652a4526152605295428542504293a192a1a961405150213120321082a64296927686a5618486548254915481542154769295626152854292a1a9618541312081a982a6429686a592a46184a964865491542154a4929562a4526152854292a1)) = box36647_3_gram135_run16 := by decide +kernel

private def box36647_3_gram135_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram135_run16.bind (run row36647Orientation.signs 8 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a39295628652a4526152605295428542504293a192a1a961405150213120321082a64296927686a5618486548254915481542154769295626152854292a1a9618541312081a982a6429686a592a46184a9648654))).map Grid.toRows)
private def box36647_3_gram135_run24 : Option (Grid 11) := box36647_3_gram135_run24Rows.map Grid.ofRows
private theorem box36647_3_gram135_run24_eq : (box36647_3_gram135_run16.bind (run row36647Orientation.signs 8 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a39295628652a4526152605295428542504293a192a1a961405150213120321082a64296927686a5618486548254915481542154769295626152854292a1a9618541312081a982a6429686a592a46184a9648654)) = box36647_3_gram135_run24 := by decide +kernel

private def box36647_3_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram135_run24.bind (run row36647Orientation.signs 8 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a39295628652a4526152605295428542504293a192a1a961405150213120321082a64296927686a5618486548254915481542154769295626152854292a1a96185413120))).map Grid.toRows)
private def box36647_3_gram135_run32 : Option (Grid 11) := box36647_3_gram135_run32Rows.map Grid.ofRows
private theorem box36647_3_gram135_run32_eq : (box36647_3_gram135_run24.bind (run row36647Orientation.signs 8 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a39295628652a4526152605295428542504293a192a1a961405150213120321082a64296927686a5618486548254915481542154769295626152854292a1a96185413120)) = box36647_3_gram135_run32 := by decide +kernel

private def box36647_3_gram135_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram135_run32.bind (run row36647Orientation.signs 8 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a39295628652a4526152605295428542504293a192a1a961405150213120321082a64296927686a5618486548254915481542154))).map Grid.toRows)
private def box36647_3_gram135_run40 : Option (Grid 11) := box36647_3_gram135_run40Rows.map Grid.ofRows
private theorem box36647_3_gram135_run40_eq : (box36647_3_gram135_run32.bind (run row36647Orientation.signs 8 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a39295628652a4526152605295428542504293a192a1a961405150213120321082a64296927686a5618486548254915481542154)) = box36647_3_gram135_run40 := by decide +kernel

private def box36647_3_gram135_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram135_run40.bind (run row36647Orientation.signs 8 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a39295628652a4526152605295428542504293a192a1a961405150213120321082a64296))).map Grid.toRows)
private def box36647_3_gram135_run48 : Option (Grid 11) := box36647_3_gram135_run48Rows.map Grid.ofRows
private theorem box36647_3_gram135_run48_eq : (box36647_3_gram135_run40.bind (run row36647Orientation.signs 8 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a39295628652a4526152605295428542504293a192a1a961405150213120321082a64296)) = box36647_3_gram135_run48 := by decide +kernel

private def box36647_3_gram135_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram135_run48.bind (run row36647Orientation.signs 8 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a39295628652a4526152605295428542504293a1))).map Grid.toRows)
private def box36647_3_gram135_run56 : Option (Grid 11) := box36647_3_gram135_run56Rows.map Grid.ofRows
private theorem box36647_3_gram135_run56_eq : (box36647_3_gram135_run48.bind (run row36647Orientation.signs 8 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a39295628652a4526152605295428542504293a1)) = box36647_3_gram135_run56 := by decide +kernel

private def box36647_3_gram135_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram135_run56.bind (run row36647Orientation.signs 8 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a3929562))).map Grid.toRows)
private def box36647_3_gram135_run64 : Option (Grid 11) := box36647_3_gram135_run64Rows.map Grid.ofRows
private theorem box36647_3_gram135_run64_eq : (box36647_3_gram135_run56.bind (run row36647Orientation.signs 8 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a3929562)) = box36647_3_gram135_run64 := by decide +kernel

private def box36647_3_gram135_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram135_run64.bind (run row36647Orientation.signs 8 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a5749571957165806561849264))).map Grid.toRows)
private def box36647_3_gram135_run72 : Option (Grid 11) := box36647_3_gram135_run72Rows.map Grid.ofRows
private theorem box36647_3_gram135_run72_eq : (box36647_3_gram135_run64.bind (run row36647Orientation.signs 8 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a5749571957165806561849264)) = box36647_3_gram135_run72 := by decide +kernel

private def box36647_3_gram135_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram135_run72.bind (run row36647Orientation.signs 8 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296))).map Grid.toRows)
private def box36647_3_gram135_run80 : Option (Grid 11) := box36647_3_gram135_run80Rows.map Grid.ofRows
private theorem box36647_3_gram135_run80_eq : (box36647_3_gram135_run72.bind (run row36647Orientation.signs 8 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296)) = box36647_3_gram135_run80 := by decide +kernel

private def box36647_3_gram135_run88Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram135_run80.bind (run row36647Orientation.signs 8 0x5086507686a560a5a0837083508380735082865260528742a3425042769180617061765174514051))).map Grid.toRows)
private def box36647_3_gram135_run88 : Option (Grid 11) := box36647_3_gram135_run88Rows.map Grid.ofRows
private theorem box36647_3_gram135_run88_eq : (box36647_3_gram135_run80.bind (run row36647Orientation.signs 8 0x5086507686a560a5a0837083508380735082865260528742a3425042769180617061765174514051)) = box36647_3_gram135_run88 := by decide +kernel

private def box36647_3_gram135_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram135_run88.bind (run row36647Orientation.signs 8 0x5086507686a560a5a0837083508380735082865260528742))).map Grid.toRows)
private def box36647_3_gram135_run96 : Option (Grid 11) := box36647_3_gram135_run96Rows.map Grid.ofRows
private theorem box36647_3_gram135_run96_eq : (box36647_3_gram135_run88.bind (run row36647Orientation.signs 8 0x5086507686a560a5a0837083508380735082865260528742)) = box36647_3_gram135_run96 := by decide +kernel

private def box36647_3_gram135_run104Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram135_run96.bind (run row36647Orientation.signs 4 0x5086507686a560a5))).map Grid.toRows)
private def box36647_3_gram135_run104 : Option (Grid 11) := box36647_3_gram135_run104Rows.map Grid.ofRows
private theorem box36647_3_gram135_run104_eq : (box36647_3_gram135_run96.bind (run row36647Orientation.signs 4 0x5086507686a560a5)) = box36647_3_gram135_run104 := by decide +kernel

private theorem box36647_3_gram135_run : box36647_3_gram133_right.bind (run row36647Orientation.signs 108 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a39295628652a4526152605295428542504293a192a1a961405150213120321082a64296927686a5618486548254915481542154769295626152854292a1a9618541312081a982a6429686a592a46184a964865491542154a4929562a4526152854292a1a9614251854181a921a982a6429692a46184a964986486549154a45261524251) = box36647_3_gram135_run104 :=
  run_from_eq row36647Orientation.signs 8 100 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a39295628652a4526152605295428542504293a192a1a961405150213120321082a64296927686a5618486548254915481542154769295626152854292a1a9618541312081a982a6429686a592a46184a964865491542154a4929562a4526152854292a1a9614251854181a921a982a6429692a46184a964986486549154a45261524251 box36647_3_gram135_run0_eq (run_from_eq row36647Orientation.signs 8 92 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a39295628652a4526152605295428542504293a192a1a961405150213120321082a64296927686a5618486548254915481542154769295626152854292a1a9618541312081a982a6429686a592a46184a964865491542154a4929562a4526152854292a1a9614251854181a921a982a6429692a4 box36647_3_gram135_run8_eq (run_from_eq row36647Orientation.signs 8 84 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a39295628652a4526152605295428542504293a192a1a961405150213120321082a64296927686a5618486548254915481542154769295626152854292a1a9618541312081a982a6429686a592a46184a964865491542154a4929562a4526152854292a1 box36647_3_gram135_run16_eq (run_from_eq row36647Orientation.signs 8 76 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a39295628652a4526152605295428542504293a192a1a961405150213120321082a64296927686a5618486548254915481542154769295626152854292a1a9618541312081a982a6429686a592a46184a9648654 box36647_3_gram135_run24_eq (run_from_eq row36647Orientation.signs 8 68 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a39295628652a4526152605295428542504293a192a1a961405150213120321082a64296927686a5618486548254915481542154769295626152854292a1a96185413120 box36647_3_gram135_run32_eq (run_from_eq row36647Orientation.signs 8 60 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a39295628652a4526152605295428542504293a192a1a961405150213120321082a64296927686a5618486548254915481542154 box36647_3_gram135_run40_eq (run_from_eq row36647Orientation.signs 8 52 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a39295628652a4526152605295428542504293a192a1a961405150213120321082a64296 box36647_3_gram135_run48_eq (run_from_eq row36647Orientation.signs 8 44 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a39295628652a4526152605295428542504293a1 box36647_3_gram135_run56_eq (run_from_eq row36647Orientation.signs 8 36 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a3929562 box36647_3_gram135_run64_eq (run_from_eq row36647Orientation.signs 8 28 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a5749571957165806561849264 box36647_3_gram135_run72_eq (run_from_eq row36647Orientation.signs 8 20 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296 box36647_3_gram135_run80_eq (run_from_eq row36647Orientation.signs 8 12 0x5086507686a560a5a0837083508380735082865260528742a3425042769180617061765174514051 box36647_3_gram135_run88_eq (run_from_eq row36647Orientation.signs 8 4 0x5086507686a560a5a0837083508380735082865260528742 box36647_3_gram135_run96_eq (box36647_3_gram135_run104_eq)))))))))))))

def box36647_3_gram135 : Tree 11 := .close 108 0x5086507686a560a5a0837083508380735082865260528742a34250427691806170617651745140515021321085a981a943a8539782a64296927686a574957195716580656184926498549154815421547692a492a39295628652a4526152605295428542504293a192a1a961405150213120321082a64296927686a5618486548254915481542154769295626152854292a1a9618541312081a982a6429686a592a46184a964865491542154a4929562a4526152854292a1a9614251854181a921a982a6429692a46184a964986486549154a45261524251
private theorem box36647_3_gram135_checked : box36647_3_gram135.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram133_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram135_run (by decide +kernel)

def box36647_3_gram133 : Tree 11 := .split 54 0x81a921a9a964a452425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a94296a964a45292a1425121a9a964a452429692a14251a9649154927621a5a26595647652 4 5 (80163107474706) box36647_3_gram134 box36647_3_gram135
private theorem box36647_3_gram133_checked : box36647_3_gram133.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram125_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram133_run box36647_3_gram133_left_eq box36647_3_gram133_right_eq box36647_3_gram134_checked box36647_3_gram135_checked

def box36647_3_gram125 : Tree 11 := .split 3 0x9864a4968694 5 6 (118754469714581) box36647_3_gram126 box36647_3_gram133
private theorem box36647_3_gram125_checked : box36647_3_gram125.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram124_left = true :=
  Tree.checkToFrom_split_eq box36647_3_gram125_run box36647_3_gram125_left_eq box36647_3_gram125_right_eq box36647_3_gram126_checked box36647_3_gram133_checked

private theorem box36647_3_gram136_run : box36647_3_gram124_right.bind (run row36647Orientation.signs 0 0x0) = box36647_3_gram124_right :=
  run_from_zero row36647Orientation.signs 0 box36647_3_gram124_right

private def box36647_3_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram124_right 0 0 5 6 (118754469714581) false).map Grid.toRows)
private def box36647_3_gram136_left : Option (Grid 11) := box36647_3_gram136_leftRows.map Grid.ofRows
private theorem box36647_3_gram136_left_eq : splitChild? row36647Orientation.signs box36647_3_gram124_right 0 0 5 6 (118754469714581) false = box36647_3_gram136_left := by decide +kernel

private def box36647_3_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram124_right 0 0 5 6 (118754469714581) true).map Grid.toRows)
private def box36647_3_gram136_right : Option (Grid 11) := box36647_3_gram136_rightRows.map Grid.ofRows
private theorem box36647_3_gram136_right_eq : splitChild? row36647Orientation.signs box36647_3_gram124_right 0 0 5 6 (118754469714581) true = box36647_3_gram136_right := by decide +kernel

private def box36647_3_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram136_left.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a6a2659564))).map Grid.toRows)
private def box36647_3_gram137_run0 : Option (Grid 11) := box36647_3_gram137_run0Rows.map Grid.ofRows
private theorem box36647_3_gram137_run0_eq : (box36647_3_gram136_left.bind (run row36647Orientation.signs 8 0x6542425121a642656194915442a6a2659564)) = box36647_3_gram137_run0 := by decide +kernel

private def box36647_3_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram137_run0.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_3_gram137_run8 : Option (Grid 11) := box36647_3_gram137_run8Rows.map Grid.ofRows
private theorem box36647_3_gram137_run8_eq : (box36647_3_gram137_run0.bind (run row36647Orientation.signs 1 0x6542)) = box36647_3_gram137_run8 := by decide +kernel

private theorem box36647_3_gram137_run : box36647_3_gram136_left.bind (run row36647Orientation.signs 9 0x6542425121a642656194915442a6a2659564) = box36647_3_gram137_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x6542425121a642656194915442a6a2659564 box36647_3_gram137_run0_eq (box36647_3_gram137_run8_eq)

def box36647_3_gram137 : Tree 11 := .close 9 0x6542425121a642656194915442a6a2659564
private theorem box36647_3_gram137_checked : box36647_3_gram137.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram136_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram137_run (by decide +kernel)

private def box36647_3_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram136_right.bind (run row36647Orientation.signs 8 0x429692a1a9649154a4526152425142a6927621a5a26595647652))).map Grid.toRows)
private def box36647_3_gram138_run0 : Option (Grid 11) := box36647_3_gram138_run0Rows.map Grid.ofRows
private theorem box36647_3_gram138_run0_eq : (box36647_3_gram136_right.bind (run row36647Orientation.signs 8 0x429692a1a9649154a4526152425142a6927621a5a26595647652)) = box36647_3_gram138_run0 := by decide +kernel

private def box36647_3_gram138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram138_run0.bind (run row36647Orientation.signs 5 0x429692a1a9649154a452))).map Grid.toRows)
private def box36647_3_gram138_run8 : Option (Grid 11) := box36647_3_gram138_run8Rows.map Grid.ofRows
private theorem box36647_3_gram138_run8_eq : (box36647_3_gram138_run0.bind (run row36647Orientation.signs 5 0x429692a1a9649154a452)) = box36647_3_gram138_run8 := by decide +kernel

private theorem box36647_3_gram138_run : box36647_3_gram136_right.bind (run row36647Orientation.signs 13 0x429692a1a9649154a4526152425142a6927621a5a26595647652) = box36647_3_gram138_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x429692a1a9649154a4526152425142a6927621a5a26595647652 box36647_3_gram138_run0_eq (box36647_3_gram138_run8_eq)

private def box36647_3_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram138_run8 0 0 4 5 (80163107474706) false).map Grid.toRows)
private def box36647_3_gram138_left : Option (Grid 11) := box36647_3_gram138_leftRows.map Grid.ofRows
private theorem box36647_3_gram138_left_eq : splitChild? row36647Orientation.signs box36647_3_gram138_run8 0 0 4 5 (80163107474706) false = box36647_3_gram138_left := by decide +kernel

private def box36647_3_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_3_gram138_run8 0 0 4 5 (80163107474706) true).map Grid.toRows)
private def box36647_3_gram138_right : Option (Grid 11) := box36647_3_gram138_rightRows.map Grid.ofRows
private theorem box36647_3_gram138_right_eq : splitChild? row36647Orientation.signs box36647_3_gram138_run8 0 0 4 5 (80163107474706) true = box36647_3_gram138_right := by decide +kernel

private def box36647_3_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram138_left.bind (run row36647Orientation.signs 4 0x5264645242654251))).map Grid.toRows)
private def box36647_3_gram139_run0 : Option (Grid 11) := box36647_3_gram139_run0Rows.map Grid.ofRows
private theorem box36647_3_gram139_run0_eq : (box36647_3_gram138_left.bind (run row36647Orientation.signs 4 0x5264645242654251)) = box36647_3_gram139_run0 := by decide +kernel

private theorem box36647_3_gram139_run : box36647_3_gram138_left.bind (run row36647Orientation.signs 4 0x5264645242654251) = box36647_3_gram139_run0 :=
  box36647_3_gram139_run0_eq

def box36647_3_gram139 : Tree 11 := .close 4 0x5264645242654251
private theorem box36647_3_gram139_checked : box36647_3_gram139.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram138_left = true :=
  Tree.checkToFrom_close_eq box36647_3_gram139_run (by decide +kernel)

private def box36647_3_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram138_right.bind (run row36647Orientation.signs 8 0x65424251429692a42154a462a452a961425121a96194a9649154a4524251))).map Grid.toRows)
private def box36647_3_gram140_run0 : Option (Grid 11) := box36647_3_gram140_run0Rows.map Grid.ofRows
private theorem box36647_3_gram140_run0_eq : (box36647_3_gram138_right.bind (run row36647Orientation.signs 8 0x65424251429692a42154a462a452a961425121a96194a9649154a4524251)) = box36647_3_gram140_run0 := by decide +kernel

private def box36647_3_gram140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_3_gram140_run0.bind (run row36647Orientation.signs 7 0x65424251429692a42154a462a452))).map Grid.toRows)
private def box36647_3_gram140_run8 : Option (Grid 11) := box36647_3_gram140_run8Rows.map Grid.ofRows
private theorem box36647_3_gram140_run8_eq : (box36647_3_gram140_run0.bind (run row36647Orientation.signs 7 0x65424251429692a42154a462a452)) = box36647_3_gram140_run8 := by decide +kernel

private theorem box36647_3_gram140_run : box36647_3_gram138_right.bind (run row36647Orientation.signs 15 0x65424251429692a42154a462a452a961425121a96194a9649154a4524251) = box36647_3_gram140_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x65424251429692a42154a462a452a961425121a96194a9649154a4524251 box36647_3_gram140_run0_eq (box36647_3_gram140_run8_eq)

def box36647_3_gram140 : Tree 11 := .close 15 0x65424251429692a42154a462a452a961425121a96194a9649154a4524251
private theorem box36647_3_gram140_checked : box36647_3_gram140.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram138_right = true :=
  Tree.checkToFrom_close_eq box36647_3_gram140_run (by decide +kernel)

def box36647_3_gram138 : Tree 11 := .split 13 0x429692a1a9649154a4526152425142a6927621a5a26595647652 4 5 (80163107474706) box36647_3_gram139 box36647_3_gram140
private theorem box36647_3_gram138_checked : box36647_3_gram138.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram136_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram138_run box36647_3_gram138_left_eq box36647_3_gram138_right_eq box36647_3_gram139_checked box36647_3_gram140_checked

def box36647_3_gram136 : Tree 11 := .split 0 0x0 5 6 (118754469714581) box36647_3_gram137 box36647_3_gram138
private theorem box36647_3_gram136_checked : box36647_3_gram136.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram124_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram136_run box36647_3_gram136_left_eq box36647_3_gram136_right_eq box36647_3_gram137_checked box36647_3_gram138_checked

def box36647_3_gram124 : Tree 11 := .split 0 0x0 4 6 (-170209619367750) box36647_3_gram125 box36647_3_gram136
theorem box36647_3_gram124_checked : box36647_3_gram124.checkToFrom row36647Orientation.signs (fun _ => false) box36647_3_gram108_right = true :=
  Tree.checkToFrom_split_eq box36647_3_gram124_run box36647_3_gram124_left_eq box36647_3_gram124_right_eq box36647_3_gram125_checked box36647_3_gram136_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
