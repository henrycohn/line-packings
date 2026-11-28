module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box06.Bounds

/-! # Gram checks for row 36647 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_6_gram70_run : box36647_6_gram60_right.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram60_right :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram60_right

private def box36647_6_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram60_right 0 0 4 5 (70029626330934) false).map Grid.toRows)
private def box36647_6_gram70_left : Option (Grid 11) := box36647_6_gram70_leftRows.map Grid.ofRows
private theorem box36647_6_gram70_left_eq : splitChild? row36647Orientation.signs box36647_6_gram60_right 0 0 4 5 (70029626330934) false = box36647_6_gram70_left := by decide +kernel

private def box36647_6_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram60_right 0 0 4 5 (70029626330934) true).map Grid.toRows)
private def box36647_6_gram70_right : Option (Grid 11) := box36647_6_gram70_rightRows.map Grid.ofRows
private theorem box36647_6_gram70_right_eq : splitChild? row36647Orientation.signs box36647_6_gram60_right 0 0 4 5 (70029626330934) true = box36647_6_gram70_right := by decide +kernel

private def box36647_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram70_left.bind (run row36647Orientation.signs 3 0x619491549564))).map Grid.toRows)
private def box36647_6_gram71_run0 : Option (Grid 11) := box36647_6_gram71_run0Rows.map Grid.ofRows
private theorem box36647_6_gram71_run0_eq : (box36647_6_gram70_left.bind (run row36647Orientation.signs 3 0x619491549564)) = box36647_6_gram71_run0 := by decide +kernel

private theorem box36647_6_gram71_run : box36647_6_gram70_left.bind (run row36647Orientation.signs 3 0x619491549564) = box36647_6_gram71_run0 :=
  box36647_6_gram71_run0_eq

private def box36647_6_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram71_run0 0 0 5 6 (70029626330934) false).map Grid.toRows)
private def box36647_6_gram71_left : Option (Grid 11) := box36647_6_gram71_leftRows.map Grid.ofRows
private theorem box36647_6_gram71_left_eq : splitChild? row36647Orientation.signs box36647_6_gram71_run0 0 0 5 6 (70029626330934) false = box36647_6_gram71_left := by decide +kernel

private def box36647_6_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram71_run0 0 0 5 6 (70029626330934) true).map Grid.toRows)
private def box36647_6_gram71_right : Option (Grid 11) := box36647_6_gram71_rightRows.map Grid.ofRows
private theorem box36647_6_gram71_right_eq : splitChild? row36647Orientation.signs box36647_6_gram71_run0 0 0 5 6 (70029626330934) true = box36647_6_gram71_right := by decide +kernel

private def box36647_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram71_left.bind (run row36647Orientation.signs 8 0x3120321031203210312021656154615221a661949154615221a6a2659564))).map Grid.toRows)
private def box36647_6_gram72_run0 : Option (Grid 11) := box36647_6_gram72_run0Rows.map Grid.ofRows
private theorem box36647_6_gram72_run0_eq : (box36647_6_gram71_left.bind (run row36647Orientation.signs 8 0x3120321031203210312021656154615221a661949154615221a6a2659564)) = box36647_6_gram72_run0 := by decide +kernel

private def box36647_6_gram72_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram72_run0.bind (run row36647Orientation.signs 7 0x3120321031203210312021656154))).map Grid.toRows)
private def box36647_6_gram72_run8 : Option (Grid 11) := box36647_6_gram72_run8Rows.map Grid.ofRows
private theorem box36647_6_gram72_run8_eq : (box36647_6_gram72_run0.bind (run row36647Orientation.signs 7 0x3120321031203210312021656154)) = box36647_6_gram72_run8 := by decide +kernel

private theorem box36647_6_gram72_run : box36647_6_gram71_left.bind (run row36647Orientation.signs 15 0x3120321031203210312021656154615221a661949154615221a6a2659564) = box36647_6_gram72_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x3120321031203210312021656154615221a661949154615221a6a2659564 box36647_6_gram72_run0_eq (box36647_6_gram72_run8_eq)

private def box36647_6_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram72_run8 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram72_left : Option (Grid 11) := box36647_6_gram72_leftRows.map Grid.ofRows
private theorem box36647_6_gram72_left_eq : splitChild? row36647Orientation.signs box36647_6_gram72_run8 0 0 4 6 (-171787356780043) false = box36647_6_gram72_left := by decide +kernel

private def box36647_6_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram72_run8 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram72_right : Option (Grid 11) := box36647_6_gram72_rightRows.map Grid.ofRows
private theorem box36647_6_gram72_right_eq : splitChild? row36647Orientation.signs box36647_6_gram72_run8 0 0 4 6 (-171787356780043) true = box36647_6_gram72_right := by decide +kernel

private def box36647_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram72_left.bind (run row36647Orientation.signs 3 0xa49686943210))).map Grid.toRows)
private def box36647_6_gram73_run0 : Option (Grid 11) := box36647_6_gram73_run0Rows.map Grid.ofRows
private theorem box36647_6_gram73_run0_eq : (box36647_6_gram72_left.bind (run row36647Orientation.signs 3 0xa49686943210)) = box36647_6_gram73_run0 := by decide +kernel

private theorem box36647_6_gram73_run : box36647_6_gram72_left.bind (run row36647Orientation.signs 3 0xa49686943210) = box36647_6_gram73_run0 :=
  box36647_6_gram73_run0_eq

private def box36647_6_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram73_run0 0 0 4 5 (57309910024795) false).map Grid.toRows)
private def box36647_6_gram73_left : Option (Grid 11) := box36647_6_gram73_leftRows.map Grid.ofRows
private theorem box36647_6_gram73_left_eq : splitChild? row36647Orientation.signs box36647_6_gram73_run0 0 0 4 5 (57309910024795) false = box36647_6_gram73_left := by decide +kernel

private def box36647_6_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram73_run0 0 0 4 5 (57309910024795) true).map Grid.toRows)
private def box36647_6_gram73_right : Option (Grid 11) := box36647_6_gram73_rightRows.map Grid.ofRows
private theorem box36647_6_gram73_right_eq : splitChild? row36647Orientation.signs box36647_6_gram73_run0 0 0 4 5 (57309910024795) true = box36647_6_gram73_right := by decide +kernel

private def box36647_6_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram73_left.bind (run row36647Orientation.signs 8 0x82737492874272548273749287427254827387428273749287427254749272547492725474924051502182a686a4925421547495a465426595644251))).map Grid.toRows)
private def box36647_6_gram74_run0 : Option (Grid 11) := box36647_6_gram74_run0Rows.map Grid.ofRows
private theorem box36647_6_gram74_run0_eq : (box36647_6_gram73_left.bind (run row36647Orientation.signs 8 0x82737492874272548273749287427254827387428273749287427254749272547492725474924051502182a686a4925421547495a465426595644251)) = box36647_6_gram74_run0 := by decide +kernel

private def box36647_6_gram74_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram74_run0.bind (run row36647Orientation.signs 8 0x82737492874272548273749287427254827387428273749287427254749272547492725474924051502182a6))).map Grid.toRows)
private def box36647_6_gram74_run8 : Option (Grid 11) := box36647_6_gram74_run8Rows.map Grid.ofRows
private theorem box36647_6_gram74_run8_eq : (box36647_6_gram74_run0.bind (run row36647Orientation.signs 8 0x82737492874272548273749287427254827387428273749287427254749272547492725474924051502182a6)) = box36647_6_gram74_run8 := by decide +kernel

private def box36647_6_gram74_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram74_run8.bind (run row36647Orientation.signs 8 0x82737492874272548273749287427254827387428273749287427254))).map Grid.toRows)
private def box36647_6_gram74_run16 : Option (Grid 11) := box36647_6_gram74_run16Rows.map Grid.ofRows
private theorem box36647_6_gram74_run16_eq : (box36647_6_gram74_run8.bind (run row36647Orientation.signs 8 0x82737492874272548273749287427254827387428273749287427254)) = box36647_6_gram74_run16 := by decide +kernel

private def box36647_6_gram74_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram74_run16.bind (run row36647Orientation.signs 6 0x827374928742725482737492))).map Grid.toRows)
private def box36647_6_gram74_run24 : Option (Grid 11) := box36647_6_gram74_run24Rows.map Grid.ofRows
private theorem box36647_6_gram74_run24_eq : (box36647_6_gram74_run16.bind (run row36647Orientation.signs 6 0x827374928742725482737492)) = box36647_6_gram74_run24 := by decide +kernel

private theorem box36647_6_gram74_run : box36647_6_gram73_left.bind (run row36647Orientation.signs 30 0x82737492874272548273749287427254827387428273749287427254749272547492725474924051502182a686a4925421547495a465426595644251) = box36647_6_gram74_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x82737492874272548273749287427254827387428273749287427254749272547492725474924051502182a686a4925421547495a465426595644251 box36647_6_gram74_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x82737492874272548273749287427254827387428273749287427254749272547492725474924051502182a6 box36647_6_gram74_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x82737492874272548273749287427254827387428273749287427254 box36647_6_gram74_run16_eq (box36647_6_gram74_run24_eq)))

private def box36647_6_gram74_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram74_run24 0 0 5 6 (57309910024795) false).map Grid.toRows)
private def box36647_6_gram74_left : Option (Grid 11) := box36647_6_gram74_leftRows.map Grid.ofRows
private theorem box36647_6_gram74_left_eq : splitChild? row36647Orientation.signs box36647_6_gram74_run24 0 0 5 6 (57309910024795) false = box36647_6_gram74_left := by decide +kernel

private def box36647_6_gram74_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram74_run24 0 0 5 6 (57309910024795) true).map Grid.toRows)
private def box36647_6_gram74_right : Option (Grid 11) := box36647_6_gram74_rightRows.map Grid.ofRows
private theorem box36647_6_gram74_right_eq : splitChild? row36647Orientation.signs box36647_6_gram74_run24 0 0 5 6 (57309910024795) true = box36647_6_gram74_right := by decide +kernel

private def box36647_6_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram74_left.bind (run row36647Orientation.signs 8 0x207172517021217071207210725471547054708374928742804182a681a686a492547254827374924052874240515021a46542652165956472546154827361528742))).map Grid.toRows)
private def box36647_6_gram75_run0 : Option (Grid 11) := box36647_6_gram75_run0Rows.map Grid.ofRows
private theorem box36647_6_gram75_run0_eq : (box36647_6_gram74_left.bind (run row36647Orientation.signs 8 0x207172517021217071207210725471547054708374928742804182a681a686a492547254827374924052874240515021a46542652165956472546154827361528742)) = box36647_6_gram75_run0 := by decide +kernel

private def box36647_6_gram75_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram75_run0.bind (run row36647Orientation.signs 8 0x207172517021217071207210725471547054708374928742804182a681a686a492547254827374924052874240515021a465))).map Grid.toRows)
private def box36647_6_gram75_run8 : Option (Grid 11) := box36647_6_gram75_run8Rows.map Grid.ofRows
private theorem box36647_6_gram75_run8_eq : (box36647_6_gram75_run0.bind (run row36647Orientation.signs 8 0x207172517021217071207210725471547054708374928742804182a681a686a492547254827374924052874240515021a465)) = box36647_6_gram75_run8 := by decide +kernel

private def box36647_6_gram75_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram75_run8.bind (run row36647Orientation.signs 8 0x207172517021217071207210725471547054708374928742804182a681a686a49254))).map Grid.toRows)
private def box36647_6_gram75_run16 : Option (Grid 11) := box36647_6_gram75_run16Rows.map Grid.ofRows
private theorem box36647_6_gram75_run16_eq : (box36647_6_gram75_run8.bind (run row36647Orientation.signs 8 0x207172517021217071207210725471547054708374928742804182a681a686a49254)) = box36647_6_gram75_run16 := by decide +kernel

private def box36647_6_gram75_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram75_run16.bind (run row36647Orientation.signs 8 0x207172517021217071207210725471547054))).map Grid.toRows)
private def box36647_6_gram75_run24 : Option (Grid 11) := box36647_6_gram75_run24Rows.map Grid.ofRows
private theorem box36647_6_gram75_run24_eq : (box36647_6_gram75_run16.bind (run row36647Orientation.signs 8 0x207172517021217071207210725471547054)) = box36647_6_gram75_run24 := by decide +kernel

private def box36647_6_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram75_run24.bind (run row36647Orientation.signs 1 0x2071))).map Grid.toRows)
private def box36647_6_gram75_run32 : Option (Grid 11) := box36647_6_gram75_run32Rows.map Grid.ofRows
private theorem box36647_6_gram75_run32_eq : (box36647_6_gram75_run24.bind (run row36647Orientation.signs 1 0x2071)) = box36647_6_gram75_run32 := by decide +kernel

private theorem box36647_6_gram75_run : box36647_6_gram74_left.bind (run row36647Orientation.signs 33 0x207172517021217071207210725471547054708374928742804182a681a686a492547254827374924052874240515021a46542652165956472546154827361528742) = box36647_6_gram75_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x207172517021217071207210725471547054708374928742804182a681a686a492547254827374924052874240515021a46542652165956472546154827361528742 box36647_6_gram75_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x207172517021217071207210725471547054708374928742804182a681a686a492547254827374924052874240515021a465 box36647_6_gram75_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x207172517021217071207210725471547054708374928742804182a681a686a49254 box36647_6_gram75_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x207172517021217071207210725471547054 box36647_6_gram75_run24_eq (box36647_6_gram75_run32_eq))))

def box36647_6_gram75 : Tree 11 := .close 33 0x207172517021217071207210725471547054708374928742804182a681a686a492547254827374924052874240515021a46542652165956472546154827361528742
private theorem box36647_6_gram75_checked : box36647_6_gram75.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram74_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram75_run (by decide +kernel)

private def box36647_6_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram74_right.bind (run row36647Orientation.signs 8 0x6075706576945074765470838073749280724072605287425061745180417021712082a686a492547254708382737492a452605240528742405180417021502182a681a6a465a2654265a165716521657654725471546154827361528742))).map Grid.toRows)
private def box36647_6_gram76_run0 : Option (Grid 11) := box36647_6_gram76_run0Rows.map Grid.ofRows
private theorem box36647_6_gram76_run0_eq : (box36647_6_gram74_right.bind (run row36647Orientation.signs 8 0x6075706576945074765470838073749280724072605287425061745180417021712082a686a492547254708382737492a452605240528742405180417021502182a681a6a465a2654265a165716521657654725471546154827361528742)) = box36647_6_gram76_run0 := by decide +kernel

private def box36647_6_gram76_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram76_run0.bind (run row36647Orientation.signs 8 0x6075706576945074765470838073749280724072605287425061745180417021712082a686a492547254708382737492a452605240528742405180417021502182a681a6a465a2654265a1657165))).map Grid.toRows)
private def box36647_6_gram76_run8 : Option (Grid 11) := box36647_6_gram76_run8Rows.map Grid.ofRows
private theorem box36647_6_gram76_run8_eq : (box36647_6_gram76_run0.bind (run row36647Orientation.signs 8 0x6075706576945074765470838073749280724072605287425061745180417021712082a686a492547254708382737492a452605240528742405180417021502182a681a6a465a2654265a1657165)) = box36647_6_gram76_run8 := by decide +kernel

private def box36647_6_gram76_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram76_run8.bind (run row36647Orientation.signs 8 0x6075706576945074765470838073749280724072605287425061745180417021712082a686a492547254708382737492a452605240528742405180417021))).map Grid.toRows)
private def box36647_6_gram76_run16 : Option (Grid 11) := box36647_6_gram76_run16Rows.map Grid.ofRows
private theorem box36647_6_gram76_run16_eq : (box36647_6_gram76_run8.bind (run row36647Orientation.signs 8 0x6075706576945074765470838073749280724072605287425061745180417021712082a686a492547254708382737492a452605240528742405180417021)) = box36647_6_gram76_run16 := by decide +kernel

private def box36647_6_gram76_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram76_run16.bind (run row36647Orientation.signs 8 0x6075706576945074765470838073749280724072605287425061745180417021712082a686a49254725470838273))).map Grid.toRows)
private def box36647_6_gram76_run24 : Option (Grid 11) := box36647_6_gram76_run24Rows.map Grid.ofRows
private theorem box36647_6_gram76_run24_eq : (box36647_6_gram76_run16.bind (run row36647Orientation.signs 8 0x6075706576945074765470838073749280724072605287425061745180417021712082a686a49254725470838273)) = box36647_6_gram76_run24 := by decide +kernel

private def box36647_6_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram76_run24.bind (run row36647Orientation.signs 8 0x607570657694507476547083807374928072407260528742506174518041))).map Grid.toRows)
private def box36647_6_gram76_run32 : Option (Grid 11) := box36647_6_gram76_run32Rows.map Grid.ofRows
private theorem box36647_6_gram76_run32_eq : (box36647_6_gram76_run24.bind (run row36647Orientation.signs 8 0x607570657694507476547083807374928072407260528742506174518041)) = box36647_6_gram76_run32 := by decide +kernel

private def box36647_6_gram76_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram76_run32.bind (run row36647Orientation.signs 7 0x6075706576945074765470838073))).map Grid.toRows)
private def box36647_6_gram76_run40 : Option (Grid 11) := box36647_6_gram76_run40Rows.map Grid.ofRows
private theorem box36647_6_gram76_run40_eq : (box36647_6_gram76_run32.bind (run row36647Orientation.signs 7 0x6075706576945074765470838073)) = box36647_6_gram76_run40 := by decide +kernel

private theorem box36647_6_gram76_run : box36647_6_gram74_right.bind (run row36647Orientation.signs 47 0x6075706576945074765470838073749280724072605287425061745180417021712082a686a492547254708382737492a452605240528742405180417021502182a681a6a465a2654265a165716521657654725471546154827361528742) = box36647_6_gram76_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x6075706576945074765470838073749280724072605287425061745180417021712082a686a492547254708382737492a452605240528742405180417021502182a681a6a465a2654265a165716521657654725471546154827361528742 box36647_6_gram76_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x6075706576945074765470838073749280724072605287425061745180417021712082a686a492547254708382737492a452605240528742405180417021502182a681a6a465a2654265a1657165 box36647_6_gram76_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x6075706576945074765470838073749280724072605287425061745180417021712082a686a492547254708382737492a452605240528742405180417021 box36647_6_gram76_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x6075706576945074765470838073749280724072605287425061745180417021712082a686a49254725470838273 box36647_6_gram76_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x607570657694507476547083807374928072407260528742506174518041 box36647_6_gram76_run32_eq (box36647_6_gram76_run40_eq)))))

def box36647_6_gram76 : Tree 11 := .close 47 0x6075706576945074765470838073749280724072605287425061745180417021712082a686a492547254708382737492a452605240528742405180417021502182a681a6a465a2654265a165716521657654725471546154827361528742
private theorem box36647_6_gram76_checked : box36647_6_gram76.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram74_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram76_run (by decide +kernel)

def box36647_6_gram74 : Tree 11 := .split 30 0x82737492874272548273749287427254827387428273749287427254749272547492725474924051502182a686a4925421547495a465426595644251 5 6 (57309910024795) box36647_6_gram75 box36647_6_gram76
private theorem box36647_6_gram74_checked : box36647_6_gram74.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram73_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram74_run box36647_6_gram74_left_eq box36647_6_gram74_right_eq box36647_6_gram75_checked box36647_6_gram76_checked

private def box36647_6_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram73_right.bind (run row36647Orientation.signs 8 0x725474927254749292547495426595644251))).map Grid.toRows)
private def box36647_6_gram77_run0 : Option (Grid 11) := box36647_6_gram77_run0Rows.map Grid.ofRows
private theorem box36647_6_gram77_run0_eq : (box36647_6_gram73_right.bind (run row36647Orientation.signs 8 0x725474927254749292547495426595644251)) = box36647_6_gram77_run0 := by decide +kernel

private def box36647_6_gram77_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram77_run0.bind (run row36647Orientation.signs 1 0x7254))).map Grid.toRows)
private def box36647_6_gram77_run8 : Option (Grid 11) := box36647_6_gram77_run8Rows.map Grid.ofRows
private theorem box36647_6_gram77_run8_eq : (box36647_6_gram77_run0.bind (run row36647Orientation.signs 1 0x7254)) = box36647_6_gram77_run8 := by decide +kernel

private theorem box36647_6_gram77_run : box36647_6_gram73_right.bind (run row36647Orientation.signs 9 0x725474927254749292547495426595644251) = box36647_6_gram77_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x725474927254749292547495426595644251 box36647_6_gram77_run0_eq (box36647_6_gram77_run8_eq)

private def box36647_6_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram77_run8 0 0 5 6 (57309910024795) false).map Grid.toRows)
private def box36647_6_gram77_left : Option (Grid 11) := box36647_6_gram77_leftRows.map Grid.ofRows
private theorem box36647_6_gram77_left_eq : splitChild? row36647Orientation.signs box36647_6_gram77_run8 0 0 5 6 (57309910024795) false = box36647_6_gram77_left := by decide +kernel

private def box36647_6_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram77_run8 0 0 5 6 (57309910024795) true).map Grid.toRows)
private def box36647_6_gram77_right : Option (Grid 11) := box36647_6_gram77_rightRows.map Grid.ofRows
private theorem box36647_6_gram77_right_eq : splitChild? row36647Orientation.signs box36647_6_gram77_run8 0 0 5 6 (57309910024795) true = box36647_6_gram77_right := by decide +kernel

private def box36647_6_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram77_left.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a4758073749290728742a75170217120986472547154705470838273749287429041804182a681a686a4a964925472547492a0626052504240515021a465a2654265216595647254615474926152))).map Grid.toRows)
private def box36647_6_gram78_run0 : Option (Grid 11) := box36647_6_gram78_run0Rows.map Grid.ofRows
private theorem box36647_6_gram78_run0_eq : (box36647_6_gram77_left.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a4758073749290728742a75170217120986472547154705470838273749287429041804182a681a686a4a964925472547492a0626052504240515021a465a2654265216595647254615474926152)) = box36647_6_gram78_run0 := by decide +kernel

private def box36647_6_gram78_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram78_run0.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a4758073749290728742a75170217120986472547154705470838273749287429041804182a681a686a4a964925472547492a0626052504240515021a465))).map Grid.toRows)
private def box36647_6_gram78_run8 : Option (Grid 11) := box36647_6_gram78_run8Rows.map Grid.ofRows
private theorem box36647_6_gram78_run8_eq : (box36647_6_gram78_run0.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a4758073749290728742a75170217120986472547154705470838273749287429041804182a681a686a4a964925472547492a0626052504240515021a465)) = box36647_6_gram78_run8 := by decide +kernel

private def box36647_6_gram78_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram78_run8.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a4758073749290728742a75170217120986472547154705470838273749287429041804182a681a686a4a9649254))).map Grid.toRows)
private def box36647_6_gram78_run16 : Option (Grid 11) := box36647_6_gram78_run16Rows.map Grid.ofRows
private theorem box36647_6_gram78_run16_eq : (box36647_6_gram78_run8.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a4758073749290728742a75170217120986472547154705470838273749287429041804182a681a686a4a9649254)) = box36647_6_gram78_run16 := by decide +kernel

private def box36647_6_gram78_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram78_run16.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a4758073749290728742a751702171209864725471547054708382737492))).map Grid.toRows)
private def box36647_6_gram78_run24 : Option (Grid 11) := box36647_6_gram78_run24Rows.map Grid.ofRows
private theorem box36647_6_gram78_run24_eq : (box36647_6_gram78_run16.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a4758073749290728742a751702171209864725471547054708382737492)) = box36647_6_gram78_run24 := by decide +kernel

private def box36647_6_gram78_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram78_run24.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a4758073749290728742a7517021))).map Grid.toRows)
private def box36647_6_gram78_run32 : Option (Grid 11) := box36647_6_gram78_run32Rows.map Grid.ofRows
private theorem box36647_6_gram78_run32_eq : (box36647_6_gram78_run24.bind (run row36647Orientation.signs 8 0x40a990a840a8a098a4758073749290728742a7517021)) = box36647_6_gram78_run32 := by decide +kernel

private def box36647_6_gram78_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram78_run32.bind (run row36647Orientation.signs 3 0x40a990a840a8))).map Grid.toRows)
private def box36647_6_gram78_run40 : Option (Grid 11) := box36647_6_gram78_run40Rows.map Grid.ofRows
private theorem box36647_6_gram78_run40_eq : (box36647_6_gram78_run32.bind (run row36647Orientation.signs 3 0x40a990a840a8)) = box36647_6_gram78_run40 := by decide +kernel

private theorem box36647_6_gram78_run : box36647_6_gram77_left.bind (run row36647Orientation.signs 43 0x40a990a840a8a098a4758073749290728742a75170217120986472547154705470838273749287429041804182a681a686a4a964925472547492a0626052504240515021a465a2654265216595647254615474926152) = box36647_6_gram78_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x40a990a840a8a098a4758073749290728742a75170217120986472547154705470838273749287429041804182a681a686a4a964925472547492a0626052504240515021a465a2654265216595647254615474926152 box36647_6_gram78_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x40a990a840a8a098a4758073749290728742a75170217120986472547154705470838273749287429041804182a681a686a4a964925472547492a0626052504240515021a465 box36647_6_gram78_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x40a990a840a8a098a4758073749290728742a75170217120986472547154705470838273749287429041804182a681a686a4a9649254 box36647_6_gram78_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x40a990a840a8a098a4758073749290728742a751702171209864725471547054708382737492 box36647_6_gram78_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x40a990a840a8a098a4758073749290728742a7517021 box36647_6_gram78_run32_eq (box36647_6_gram78_run40_eq)))))

def box36647_6_gram78 : Tree 11 := .close 43 0x40a990a840a8a098a4758073749290728742a75170217120986472547154705470838273749287429041804182a681a686a4a964925472547492a0626052504240515021a465a2654265216595647254615474926152
private theorem box36647_6_gram78_checked : box36647_6_gram78.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram77_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram78_run (by decide +kernel)

private def box36647_6_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram77_right.bind (run row36647Orientation.signs 8 0x87428732327087307254705470838273749287428041327082a681a6a16586a486949254725470547492a452645240515021a265426521657254615474926152))).map Grid.toRows)
private def box36647_6_gram79_run0 : Option (Grid 11) := box36647_6_gram79_run0Rows.map Grid.ofRows
private theorem box36647_6_gram79_run0_eq : (box36647_6_gram77_right.bind (run row36647Orientation.signs 8 0x87428732327087307254705470838273749287428041327082a681a6a16586a486949254725470547492a452645240515021a265426521657254615474926152)) = box36647_6_gram79_run0 := by decide +kernel

private def box36647_6_gram79_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram79_run0.bind (run row36647Orientation.signs 8 0x87428732327087307254705470838273749287428041327082a681a6a16586a486949254725470547492a45264524051))).map Grid.toRows)
private def box36647_6_gram79_run8 : Option (Grid 11) := box36647_6_gram79_run8Rows.map Grid.ofRows
private theorem box36647_6_gram79_run8_eq : (box36647_6_gram79_run0.bind (run row36647Orientation.signs 8 0x87428732327087307254705470838273749287428041327082a681a6a16586a486949254725470547492a45264524051)) = box36647_6_gram79_run8 := by decide +kernel

private def box36647_6_gram79_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram79_run8.bind (run row36647Orientation.signs 8 0x87428732327087307254705470838273749287428041327082a681a6a16586a4))).map Grid.toRows)
private def box36647_6_gram79_run16 : Option (Grid 11) := box36647_6_gram79_run16Rows.map Grid.ofRows
private theorem box36647_6_gram79_run16_eq : (box36647_6_gram79_run8.bind (run row36647Orientation.signs 8 0x87428732327087307254705470838273749287428041327082a681a6a16586a4)) = box36647_6_gram79_run16 := by decide +kernel

private def box36647_6_gram79_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram79_run16.bind (run row36647Orientation.signs 8 0x87428732327087307254705470838273))).map Grid.toRows)
private def box36647_6_gram79_run24 : Option (Grid 11) := box36647_6_gram79_run24Rows.map Grid.ofRows
private theorem box36647_6_gram79_run24_eq : (box36647_6_gram79_run16.bind (run row36647Orientation.signs 8 0x87428732327087307254705470838273)) = box36647_6_gram79_run24 := by decide +kernel

private theorem box36647_6_gram79_run : box36647_6_gram77_right.bind (run row36647Orientation.signs 32 0x87428732327087307254705470838273749287428041327082a681a6a16586a486949254725470547492a452645240515021a265426521657254615474926152) = box36647_6_gram79_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x87428732327087307254705470838273749287428041327082a681a6a16586a486949254725470547492a452645240515021a265426521657254615474926152 box36647_6_gram79_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x87428732327087307254705470838273749287428041327082a681a6a16586a486949254725470547492a45264524051 box36647_6_gram79_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x87428732327087307254705470838273749287428041327082a681a6a16586a4 box36647_6_gram79_run16_eq (box36647_6_gram79_run24_eq)))

def box36647_6_gram79 : Tree 11 := .close 32 0x87428732327087307254705470838273749287428041327082a681a6a16586a486949254725470547492a452645240515021a265426521657254615474926152
private theorem box36647_6_gram79_checked : box36647_6_gram79.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram77_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram79_run (by decide +kernel)

def box36647_6_gram77 : Tree 11 := .split 9 0x725474927254749292547495426595644251 5 6 (57309910024795) box36647_6_gram78 box36647_6_gram79
private theorem box36647_6_gram77_checked : box36647_6_gram77.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram73_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram77_run box36647_6_gram77_left_eq box36647_6_gram77_right_eq box36647_6_gram78_checked box36647_6_gram79_checked

def box36647_6_gram73 : Tree 11 := .split 3 0xa49686943210 4 5 (57309910024795) box36647_6_gram74 box36647_6_gram77
private theorem box36647_6_gram73_checked : box36647_6_gram73.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram72_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram73_run box36647_6_gram73_left_eq box36647_6_gram73_right_eq box36647_6_gram74_checked box36647_6_gram77_checked

private def box36647_6_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram72_right.bind (run row36647Orientation.signs 5 0x65416152654161526541))).map Grid.toRows)
private def box36647_6_gram80_run0 : Option (Grid 11) := box36647_6_gram80_run0Rows.map Grid.ofRows
private theorem box36647_6_gram80_run0_eq : (box36647_6_gram72_right.bind (run row36647Orientation.signs 5 0x65416152654161526541)) = box36647_6_gram80_run0 := by decide +kernel

private theorem box36647_6_gram80_run : box36647_6_gram72_right.bind (run row36647Orientation.signs 5 0x65416152654161526541) = box36647_6_gram80_run0 :=
  box36647_6_gram80_run0_eq

def box36647_6_gram80 : Tree 11 := .close 5 0x65416152654161526541
private theorem box36647_6_gram80_checked : box36647_6_gram80.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram72_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram80_run (by decide +kernel)

def box36647_6_gram72 : Tree 11 := .split 15 0x3120321031203210312021656154615221a661949154615221a6a2659564 4 6 (-171787356780043) box36647_6_gram73 box36647_6_gram80
private theorem box36647_6_gram72_checked : box36647_6_gram72.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram71_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram72_run box36647_6_gram72_left_eq box36647_6_gram72_right_eq box36647_6_gram73_checked box36647_6_gram80_checked

private def box36647_6_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram71_right.bind (run row36647Orientation.signs 2 0x21a6a265))).map Grid.toRows)
private def box36647_6_gram81_run0 : Option (Grid 11) := box36647_6_gram81_run0Rows.map Grid.ofRows
private theorem box36647_6_gram81_run0_eq : (box36647_6_gram71_right.bind (run row36647Orientation.signs 2 0x21a6a265)) = box36647_6_gram81_run0 := by decide +kernel

private theorem box36647_6_gram81_run : box36647_6_gram71_right.bind (run row36647Orientation.signs 2 0x21a6a265) = box36647_6_gram81_run0 :=
  box36647_6_gram81_run0_eq

private def box36647_6_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram81_run0 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram81_left : Option (Grid 11) := box36647_6_gram81_leftRows.map Grid.ofRows
private theorem box36647_6_gram81_left_eq : splitChild? row36647Orientation.signs box36647_6_gram81_run0 0 0 4 6 (-171787356780043) false = box36647_6_gram81_left := by decide +kernel

private def box36647_6_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram81_run0 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram81_right : Option (Grid 11) := box36647_6_gram81_rightRows.map Grid.ofRows
private theorem box36647_6_gram81_right_eq : splitChild? row36647Orientation.signs box36647_6_gram81_run0 0 0 4 6 (-171787356780043) true = box36647_6_gram81_right := by decide +kernel

private def box36647_6_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram81_left.bind (run row36647Orientation.signs 6 0x2165615242a621a6a4966194))).map Grid.toRows)
private def box36647_6_gram82_run0 : Option (Grid 11) := box36647_6_gram82_run0Rows.map Grid.ofRows
private theorem box36647_6_gram82_run0_eq : (box36647_6_gram81_left.bind (run row36647Orientation.signs 6 0x2165615242a621a6a4966194)) = box36647_6_gram82_run0 := by decide +kernel

private theorem box36647_6_gram82_run : box36647_6_gram81_left.bind (run row36647Orientation.signs 6 0x2165615242a621a6a4966194) = box36647_6_gram82_run0 :=
  box36647_6_gram82_run0_eq

private def box36647_6_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram82_run0 0 0 4 5 (57309910024795) false).map Grid.toRows)
private def box36647_6_gram82_left : Option (Grid 11) := box36647_6_gram82_leftRows.map Grid.ofRows
private theorem box36647_6_gram82_left_eq : splitChild? row36647Orientation.signs box36647_6_gram82_run0 0 0 4 5 (57309910024795) false = box36647_6_gram82_left := by decide +kernel

private def box36647_6_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram82_run0 0 0 4 5 (57309910024795) true).map Grid.toRows)
private def box36647_6_gram82_right : Option (Grid 11) := box36647_6_gram82_rightRows.map Grid.ofRows
private theorem box36647_6_gram82_right_eq : splitChild? row36647Orientation.signs box36647_6_gram82_run0 0 0 4 5 (57309910024795) true = box36647_6_gram82_right := by decide +kernel

private def box36647_6_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram82_left.bind (run row36647Orientation.signs 2 0x42654251))).map Grid.toRows)
private def box36647_6_gram83_run0 : Option (Grid 11) := box36647_6_gram83_run0Rows.map Grid.ofRows
private theorem box36647_6_gram83_run0_eq : (box36647_6_gram82_left.bind (run row36647Orientation.signs 2 0x42654251)) = box36647_6_gram83_run0 := by decide +kernel

private theorem box36647_6_gram83_run : box36647_6_gram82_left.bind (run row36647Orientation.signs 2 0x42654251) = box36647_6_gram83_run0 :=
  box36647_6_gram83_run0_eq

private def box36647_6_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram83_run0 0 0 5 6 (82749342637072) false).map Grid.toRows)
private def box36647_6_gram83_left : Option (Grid 11) := box36647_6_gram83_leftRows.map Grid.ofRows
private theorem box36647_6_gram83_left_eq : splitChild? row36647Orientation.signs box36647_6_gram83_run0 0 0 5 6 (82749342637072) false = box36647_6_gram83_left := by decide +kernel

private def box36647_6_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram83_run0 0 0 5 6 (82749342637072) true).map Grid.toRows)
private def box36647_6_gram83_right : Option (Grid 11) := box36647_6_gram83_rightRows.map Grid.ofRows
private theorem box36647_6_gram83_right_eq : splitChild? row36647Orientation.signs box36647_6_gram83_run0 0 0 5 6 (82749342637072) true = box36647_6_gram83_right := by decide +kernel

private def box36647_6_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram83_left.bind (run row36647Orientation.signs 8 0x7210708380738742804172547154705474924051502182a681a67495a165216586949564925461546452a265426595646152))).map Grid.toRows)
private def box36647_6_gram84_run0 : Option (Grid 11) := box36647_6_gram84_run0Rows.map Grid.ofRows
private theorem box36647_6_gram84_run0_eq : (box36647_6_gram83_left.bind (run row36647Orientation.signs 8 0x7210708380738742804172547154705474924051502182a681a67495a165216586949564925461546452a265426595646152)) = box36647_6_gram84_run0 := by decide +kernel

private def box36647_6_gram84_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram84_run0.bind (run row36647Orientation.signs 8 0x7210708380738742804172547154705474924051502182a681a67495a16521658694))).map Grid.toRows)
private def box36647_6_gram84_run8 : Option (Grid 11) := box36647_6_gram84_run8Rows.map Grid.ofRows
private theorem box36647_6_gram84_run8_eq : (box36647_6_gram84_run0.bind (run row36647Orientation.signs 8 0x7210708380738742804172547154705474924051502182a681a67495a16521658694)) = box36647_6_gram84_run8 := by decide +kernel

private def box36647_6_gram84_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram84_run8.bind (run row36647Orientation.signs 8 0x721070838073874280417254715470547492))).map Grid.toRows)
private def box36647_6_gram84_run16 : Option (Grid 11) := box36647_6_gram84_run16Rows.map Grid.ofRows
private theorem box36647_6_gram84_run16_eq : (box36647_6_gram84_run8.bind (run row36647Orientation.signs 8 0x721070838073874280417254715470547492)) = box36647_6_gram84_run16 := by decide +kernel

private def box36647_6_gram84_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram84_run16.bind (run row36647Orientation.signs 1 0x7210))).map Grid.toRows)
private def box36647_6_gram84_run24 : Option (Grid 11) := box36647_6_gram84_run24Rows.map Grid.ofRows
private theorem box36647_6_gram84_run24_eq : (box36647_6_gram84_run16.bind (run row36647Orientation.signs 1 0x7210)) = box36647_6_gram84_run24 := by decide +kernel

private theorem box36647_6_gram84_run : box36647_6_gram83_left.bind (run row36647Orientation.signs 25 0x7210708380738742804172547154705474924051502182a681a67495a165216586949564925461546452a265426595646152) = box36647_6_gram84_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x7210708380738742804172547154705474924051502182a681a67495a165216586949564925461546452a265426595646152 box36647_6_gram84_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x7210708380738742804172547154705474924051502182a681a67495a16521658694 box36647_6_gram84_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x721070838073874280417254715470547492 box36647_6_gram84_run16_eq (box36647_6_gram84_run24_eq)))

def box36647_6_gram84 : Tree 11 := .close 25 0x7210708380738742804172547154705474924051502182a681a67495a165216586949564925461546452a265426595646152
private theorem box36647_6_gram84_checked : box36647_6_gram84.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram83_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram84_run (by decide +kernel)

private def box36647_6_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram83_right.bind (run row36647Orientation.signs 8 0x4075507470838073749287428210925472547054749240518041502142a681a621a674958694956492546154a45264524051502121a6a2654265a1659564615464526152))).map Grid.toRows)
private def box36647_6_gram85_run0 : Option (Grid 11) := box36647_6_gram85_run0Rows.map Grid.ofRows
private theorem box36647_6_gram85_run0_eq : (box36647_6_gram83_right.bind (run row36647Orientation.signs 8 0x4075507470838073749287428210925472547054749240518041502142a681a621a674958694956492546154a45264524051502121a6a2654265a1659564615464526152)) = box36647_6_gram85_run0 := by decide +kernel

private def box36647_6_gram85_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram85_run0.bind (run row36647Orientation.signs 8 0x4075507470838073749287428210925472547054749240518041502142a681a621a674958694956492546154a452645240515021))).map Grid.toRows)
private def box36647_6_gram85_run8 : Option (Grid 11) := box36647_6_gram85_run8Rows.map Grid.ofRows
private theorem box36647_6_gram85_run8_eq : (box36647_6_gram85_run0.bind (run row36647Orientation.signs 8 0x4075507470838073749287428210925472547054749240518041502142a681a621a674958694956492546154a452645240515021)) = box36647_6_gram85_run8 := by decide +kernel

private def box36647_6_gram85_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram85_run8.bind (run row36647Orientation.signs 8 0x4075507470838073749287428210925472547054749240518041502142a681a621a67495))).map Grid.toRows)
private def box36647_6_gram85_run16 : Option (Grid 11) := box36647_6_gram85_run16Rows.map Grid.ofRows
private theorem box36647_6_gram85_run16_eq : (box36647_6_gram85_run8.bind (run row36647Orientation.signs 8 0x4075507470838073749287428210925472547054749240518041502142a681a621a67495)) = box36647_6_gram85_run16 := by decide +kernel

private def box36647_6_gram85_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram85_run16.bind (run row36647Orientation.signs 8 0x4075507470838073749287428210925472547054))).map Grid.toRows)
private def box36647_6_gram85_run24 : Option (Grid 11) := box36647_6_gram85_run24Rows.map Grid.ofRows
private theorem box36647_6_gram85_run24_eq : (box36647_6_gram85_run16.bind (run row36647Orientation.signs 8 0x4075507470838073749287428210925472547054)) = box36647_6_gram85_run24 := by decide +kernel

private def box36647_6_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram85_run24.bind (run row36647Orientation.signs 2 0x40755074))).map Grid.toRows)
private def box36647_6_gram85_run32 : Option (Grid 11) := box36647_6_gram85_run32Rows.map Grid.ofRows
private theorem box36647_6_gram85_run32_eq : (box36647_6_gram85_run24.bind (run row36647Orientation.signs 2 0x40755074)) = box36647_6_gram85_run32 := by decide +kernel

private theorem box36647_6_gram85_run : box36647_6_gram83_right.bind (run row36647Orientation.signs 34 0x4075507470838073749287428210925472547054749240518041502142a681a621a674958694956492546154a45264524051502121a6a2654265a1659564615464526152) = box36647_6_gram85_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x4075507470838073749287428210925472547054749240518041502142a681a621a674958694956492546154a45264524051502121a6a2654265a1659564615464526152 box36647_6_gram85_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x4075507470838073749287428210925472547054749240518041502142a681a621a674958694956492546154a452645240515021 box36647_6_gram85_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x4075507470838073749287428210925472547054749240518041502142a681a621a67495 box36647_6_gram85_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x4075507470838073749287428210925472547054 box36647_6_gram85_run24_eq (box36647_6_gram85_run32_eq))))

def box36647_6_gram85 : Tree 11 := .close 34 0x4075507470838073749287428210925472547054749240518041502142a681a621a674958694956492546154a45264524051502121a6a2654265a1659564615464526152
private theorem box36647_6_gram85_checked : box36647_6_gram85.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram83_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram85_run (by decide +kernel)

def box36647_6_gram83 : Tree 11 := .split 2 0x42654251 5 6 (82749342637072) box36647_6_gram84 box36647_6_gram85
private theorem box36647_6_gram83_checked : box36647_6_gram83.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram82_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram83_run box36647_6_gram83_left_eq box36647_6_gram83_right_eq box36647_6_gram84_checked box36647_6_gram85_checked

private def box36647_6_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram82_right.bind (run row36647Orientation.signs 6 0x42a6a45242a6a45242654251))).map Grid.toRows)
private def box36647_6_gram86_run0 : Option (Grid 11) := box36647_6_gram86_run0Rows.map Grid.ofRows
private theorem box36647_6_gram86_run0_eq : (box36647_6_gram82_right.bind (run row36647Orientation.signs 6 0x42a6a45242a6a45242654251)) = box36647_6_gram86_run0 := by decide +kernel

private theorem box36647_6_gram86_run : box36647_6_gram82_right.bind (run row36647Orientation.signs 6 0x42a6a45242a6a45242654251) = box36647_6_gram86_run0 :=
  box36647_6_gram86_run0_eq

private def box36647_6_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram86_run0 0 0 5 6 (82749342637072) false).map Grid.toRows)
private def box36647_6_gram86_left : Option (Grid 11) := box36647_6_gram86_leftRows.map Grid.ofRows
private theorem box36647_6_gram86_left_eq : splitChild? row36647Orientation.signs box36647_6_gram86_run0 0 0 5 6 (82749342637072) false = box36647_6_gram86_left := by decide +kernel

private def box36647_6_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram86_run0 0 0 5 6 (82749342637072) true).map Grid.toRows)
private def box36647_6_gram86_right : Option (Grid 11) := box36647_6_gram86_rightRows.map Grid.ofRows
private theorem box36647_6_gram86_right_eq : splitChild? row36647Orientation.signs box36647_6_gram86_run0 0 0 5 6 (82749342637072) true = box36647_6_gram86_right := by decide +kernel

private def box36647_6_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram86_left.bind (run row36647Orientation.signs 8 0x40755074708374928742804182a681a6925472547492405150217495a165216586949564925461546452a2654265956464526152))).map Grid.toRows)
private def box36647_6_gram87_run0 : Option (Grid 11) := box36647_6_gram87_run0Rows.map Grid.ofRows
private theorem box36647_6_gram87_run0_eq : (box36647_6_gram86_left.bind (run row36647Orientation.signs 8 0x40755074708374928742804182a681a6925472547492405150217495a165216586949564925461546452a2654265956464526152)) = box36647_6_gram87_run0 := by decide +kernel

private def box36647_6_gram87_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram87_run0.bind (run row36647Orientation.signs 8 0x40755074708374928742804182a681a6925472547492405150217495a165216586949564))).map Grid.toRows)
private def box36647_6_gram87_run8 : Option (Grid 11) := box36647_6_gram87_run8Rows.map Grid.ofRows
private theorem box36647_6_gram87_run8_eq : (box36647_6_gram87_run0.bind (run row36647Orientation.signs 8 0x40755074708374928742804182a681a6925472547492405150217495a165216586949564)) = box36647_6_gram87_run8 := by decide +kernel

private def box36647_6_gram87_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram87_run8.bind (run row36647Orientation.signs 8 0x40755074708374928742804182a681a692547254))).map Grid.toRows)
private def box36647_6_gram87_run16 : Option (Grid 11) := box36647_6_gram87_run16Rows.map Grid.ofRows
private theorem box36647_6_gram87_run16_eq : (box36647_6_gram87_run8.bind (run row36647Orientation.signs 8 0x40755074708374928742804182a681a692547254)) = box36647_6_gram87_run16 := by decide +kernel

private def box36647_6_gram87_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram87_run16.bind (run row36647Orientation.signs 2 0x40755074))).map Grid.toRows)
private def box36647_6_gram87_run24 : Option (Grid 11) := box36647_6_gram87_run24Rows.map Grid.ofRows
private theorem box36647_6_gram87_run24_eq : (box36647_6_gram87_run16.bind (run row36647Orientation.signs 2 0x40755074)) = box36647_6_gram87_run24 := by decide +kernel

private theorem box36647_6_gram87_run : box36647_6_gram86_left.bind (run row36647Orientation.signs 26 0x40755074708374928742804182a681a6925472547492405150217495a165216586949564925461546452a2654265956464526152) = box36647_6_gram87_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x40755074708374928742804182a681a6925472547492405150217495a165216586949564925461546452a2654265956464526152 box36647_6_gram87_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x40755074708374928742804182a681a6925472547492405150217495a165216586949564 box36647_6_gram87_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x40755074708374928742804182a681a692547254 box36647_6_gram87_run16_eq (box36647_6_gram87_run24_eq)))

def box36647_6_gram87 : Tree 11 := .close 26 0x40755074708374928742804182a681a6925472547492405150217495a165216586949564925461546452a2654265956464526152
private theorem box36647_6_gram87_checked : box36647_6_gram87.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram86_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram87_run (by decide +kernel)

private def box36647_6_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram86_right.bind (run row36647Orientation.signs 8 0x408540757083807374925462874265427042405180415021821085a682a642a681a621a67495806586a48694956492546154a4526452605240518541502142a681a621a6a265a16586949564615464526152))).map Grid.toRows)
private def box36647_6_gram88_run0 : Option (Grid 11) := box36647_6_gram88_run0Rows.map Grid.ofRows
private theorem box36647_6_gram88_run0_eq : (box36647_6_gram86_right.bind (run row36647Orientation.signs 8 0x408540757083807374925462874265427042405180415021821085a682a642a681a621a67495806586a48694956492546154a4526452605240518541502142a681a621a6a265a16586949564615464526152)) = box36647_6_gram88_run0 := by decide +kernel

private def box36647_6_gram88_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram88_run0.bind (run row36647Orientation.signs 8 0x408540757083807374925462874265427042405180415021821085a682a642a681a621a67495806586a48694956492546154a4526452605240518541502142a681a6))).map Grid.toRows)
private def box36647_6_gram88_run8 : Option (Grid 11) := box36647_6_gram88_run8Rows.map Grid.ofRows
private theorem box36647_6_gram88_run8_eq : (box36647_6_gram88_run0.bind (run row36647Orientation.signs 8 0x408540757083807374925462874265427042405180415021821085a682a642a681a621a67495806586a48694956492546154a4526452605240518541502142a681a6)) = box36647_6_gram88_run8 := by decide +kernel

private def box36647_6_gram88_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram88_run8.bind (run row36647Orientation.signs 8 0x408540757083807374925462874265427042405180415021821085a682a642a681a621a67495806586a48694956492546154))).map Grid.toRows)
private def box36647_6_gram88_run16 : Option (Grid 11) := box36647_6_gram88_run16Rows.map Grid.ofRows
private theorem box36647_6_gram88_run16_eq : (box36647_6_gram88_run8.bind (run row36647Orientation.signs 8 0x408540757083807374925462874265427042405180415021821085a682a642a681a621a67495806586a48694956492546154)) = box36647_6_gram88_run16 := by decide +kernel

private def box36647_6_gram88_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram88_run16.bind (run row36647Orientation.signs 8 0x408540757083807374925462874265427042405180415021821085a682a642a681a6))).map Grid.toRows)
private def box36647_6_gram88_run24 : Option (Grid 11) := box36647_6_gram88_run24Rows.map Grid.ofRows
private theorem box36647_6_gram88_run24_eq : (box36647_6_gram88_run16.bind (run row36647Orientation.signs 8 0x408540757083807374925462874265427042405180415021821085a682a642a681a6)) = box36647_6_gram88_run24 := by decide +kernel

private def box36647_6_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram88_run24.bind (run row36647Orientation.signs 8 0x408540757083807374925462874265427042))).map Grid.toRows)
private def box36647_6_gram88_run32 : Option (Grid 11) := box36647_6_gram88_run32Rows.map Grid.ofRows
private theorem box36647_6_gram88_run32_eq : (box36647_6_gram88_run24.bind (run row36647Orientation.signs 8 0x408540757083807374925462874265427042)) = box36647_6_gram88_run32 := by decide +kernel

private def box36647_6_gram88_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram88_run32.bind (run row36647Orientation.signs 1 0x4085))).map Grid.toRows)
private def box36647_6_gram88_run40 : Option (Grid 11) := box36647_6_gram88_run40Rows.map Grid.ofRows
private theorem box36647_6_gram88_run40_eq : (box36647_6_gram88_run32.bind (run row36647Orientation.signs 1 0x4085)) = box36647_6_gram88_run40 := by decide +kernel

private theorem box36647_6_gram88_run : box36647_6_gram86_right.bind (run row36647Orientation.signs 41 0x408540757083807374925462874265427042405180415021821085a682a642a681a621a67495806586a48694956492546154a4526452605240518541502142a681a621a6a265a16586949564615464526152) = box36647_6_gram88_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x408540757083807374925462874265427042405180415021821085a682a642a681a621a67495806586a48694956492546154a4526452605240518541502142a681a621a6a265a16586949564615464526152 box36647_6_gram88_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x408540757083807374925462874265427042405180415021821085a682a642a681a621a67495806586a48694956492546154a4526452605240518541502142a681a6 box36647_6_gram88_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x408540757083807374925462874265427042405180415021821085a682a642a681a621a67495806586a48694956492546154 box36647_6_gram88_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x408540757083807374925462874265427042405180415021821085a682a642a681a6 box36647_6_gram88_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x408540757083807374925462874265427042 box36647_6_gram88_run32_eq (box36647_6_gram88_run40_eq)))))

def box36647_6_gram88 : Tree 11 := .close 41 0x408540757083807374925462874265427042405180415021821085a682a642a681a621a67495806586a48694956492546154a4526452605240518541502142a681a621a6a265a16586949564615464526152
private theorem box36647_6_gram88_checked : box36647_6_gram88.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram86_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram88_run (by decide +kernel)

def box36647_6_gram86 : Tree 11 := .split 6 0x42a6a45242a6a45242654251 5 6 (82749342637072) box36647_6_gram87 box36647_6_gram88
private theorem box36647_6_gram86_checked : box36647_6_gram86.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram82_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram86_run box36647_6_gram86_left_eq box36647_6_gram86_right_eq box36647_6_gram87_checked box36647_6_gram88_checked

def box36647_6_gram82 : Tree 11 := .split 6 0x2165615242a621a6a4966194 4 5 (57309910024795) box36647_6_gram83 box36647_6_gram86
private theorem box36647_6_gram82_checked : box36647_6_gram82.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram81_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram82_run box36647_6_gram82_left_eq box36647_6_gram82_right_eq box36647_6_gram83_checked box36647_6_gram86_checked

private def box36647_6_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram81_right.bind (run row36647Orientation.signs 4 0x54626542425142a6))).map Grid.toRows)
private def box36647_6_gram89_run0 : Option (Grid 11) := box36647_6_gram89_run0Rows.map Grid.ofRows
private theorem box36647_6_gram89_run0_eq : (box36647_6_gram81_right.bind (run row36647Orientation.signs 4 0x54626542425142a6)) = box36647_6_gram89_run0 := by decide +kernel

private theorem box36647_6_gram89_run : box36647_6_gram81_right.bind (run row36647Orientation.signs 4 0x54626542425142a6) = box36647_6_gram89_run0 :=
  box36647_6_gram89_run0_eq

def box36647_6_gram89 : Tree 11 := .close 4 0x54626542425142a6
private theorem box36647_6_gram89_checked : box36647_6_gram89.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram81_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram89_run (by decide +kernel)

def box36647_6_gram81 : Tree 11 := .split 2 0x21a6a265 4 6 (-171787356780043) box36647_6_gram82 box36647_6_gram89
private theorem box36647_6_gram81_checked : box36647_6_gram81.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram71_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram81_run box36647_6_gram81_left_eq box36647_6_gram81_right_eq box36647_6_gram82_checked box36647_6_gram89_checked

def box36647_6_gram71 : Tree 11 := .split 3 0x619491549564 5 6 (70029626330934) box36647_6_gram72 box36647_6_gram81
private theorem box36647_6_gram71_checked : box36647_6_gram71.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram70_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram71_run box36647_6_gram71_left_eq box36647_6_gram71_right_eq box36647_6_gram72_checked box36647_6_gram81_checked

private theorem box36647_6_gram90_run : box36647_6_gram70_right.bind (run row36647Orientation.signs 0 0x0) = box36647_6_gram70_right :=
  run_from_zero row36647Orientation.signs 0 box36647_6_gram70_right

private def box36647_6_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram70_right 0 0 5 6 (70029626330934) false).map Grid.toRows)
private def box36647_6_gram90_left : Option (Grid 11) := box36647_6_gram90_leftRows.map Grid.ofRows
private theorem box36647_6_gram90_left_eq : splitChild? row36647Orientation.signs box36647_6_gram70_right 0 0 5 6 (70029626330934) false = box36647_6_gram90_left := by decide +kernel

private def box36647_6_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram70_right 0 0 5 6 (70029626330934) true).map Grid.toRows)
private def box36647_6_gram90_right : Option (Grid 11) := box36647_6_gram90_rightRows.map Grid.ofRows
private theorem box36647_6_gram90_right_eq : splitChild? row36647Orientation.signs box36647_6_gram70_right 0 0 5 6 (70029626330934) true = box36647_6_gram90_right := by decide +kernel

private def box36647_6_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram90_left.bind (run row36647Orientation.signs 8 0x21a6615221a6615221a661949154a2659564))).map Grid.toRows)
private def box36647_6_gram91_run0 : Option (Grid 11) := box36647_6_gram91_run0Rows.map Grid.ofRows
private theorem box36647_6_gram91_run0_eq : (box36647_6_gram90_left.bind (run row36647Orientation.signs 8 0x21a6615221a6615221a661949154a2659564)) = box36647_6_gram91_run0 := by decide +kernel

private def box36647_6_gram91_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram91_run0.bind (run row36647Orientation.signs 1 0x21a6))).map Grid.toRows)
private def box36647_6_gram91_run8 : Option (Grid 11) := box36647_6_gram91_run8Rows.map Grid.ofRows
private theorem box36647_6_gram91_run8_eq : (box36647_6_gram91_run0.bind (run row36647Orientation.signs 1 0x21a6)) = box36647_6_gram91_run8 := by decide +kernel

private theorem box36647_6_gram91_run : box36647_6_gram90_left.bind (run row36647Orientation.signs 9 0x21a6615221a6615221a661949154a2659564) = box36647_6_gram91_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x21a6615221a6615221a661949154a2659564 box36647_6_gram91_run0_eq (box36647_6_gram91_run8_eq)

private def box36647_6_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram91_run8 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram91_left : Option (Grid 11) := box36647_6_gram91_leftRows.map Grid.ofRows
private theorem box36647_6_gram91_left_eq : splitChild? row36647Orientation.signs box36647_6_gram91_run8 0 0 4 6 (-171787356780043) false = box36647_6_gram91_left := by decide +kernel

private def box36647_6_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram91_run8 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram91_right : Option (Grid 11) := box36647_6_gram91_rightRows.map Grid.ofRows
private theorem box36647_6_gram91_right_eq : splitChild? row36647Orientation.signs box36647_6_gram91_run8 0 0 4 6 (-171787356780043) true = box36647_6_gram91_right := by decide +kernel

private def box36647_6_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram91_left.bind (run row36647Orientation.signs 6 0xa9646152a496216586946154))).map Grid.toRows)
private def box36647_6_gram92_run0 : Option (Grid 11) := box36647_6_gram92_run0Rows.map Grid.ofRows
private theorem box36647_6_gram92_run0_eq : (box36647_6_gram91_left.bind (run row36647Orientation.signs 6 0xa9646152a496216586946154)) = box36647_6_gram92_run0 := by decide +kernel

private theorem box36647_6_gram92_run : box36647_6_gram91_left.bind (run row36647Orientation.signs 6 0xa9646152a496216586946154) = box36647_6_gram92_run0 :=
  box36647_6_gram92_run0_eq

private def box36647_6_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram92_run0 0 0 4 5 (82749342637072) false).map Grid.toRows)
private def box36647_6_gram92_left : Option (Grid 11) := box36647_6_gram92_leftRows.map Grid.ofRows
private theorem box36647_6_gram92_left_eq : splitChild? row36647Orientation.signs box36647_6_gram92_run0 0 0 4 5 (82749342637072) false = box36647_6_gram92_left := by decide +kernel

private def box36647_6_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram92_run0 0 0 4 5 (82749342637072) true).map Grid.toRows)
private def box36647_6_gram92_right : Option (Grid 11) := box36647_6_gram92_rightRows.map Grid.ofRows
private theorem box36647_6_gram92_right_eq : splitChild? row36647Orientation.signs box36647_6_gram92_run0 0 0 4 5 (82749342637072) true = box36647_6_gram92_right := by decide +kernel

private def box36647_6_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram92_left.bind (run row36647Orientation.signs 5 0xa9617495956491544251))).map Grid.toRows)
private def box36647_6_gram93_run0 : Option (Grid 11) := box36647_6_gram93_run0Rows.map Grid.ofRows
private theorem box36647_6_gram93_run0_eq : (box36647_6_gram92_left.bind (run row36647Orientation.signs 5 0xa9617495956491544251)) = box36647_6_gram93_run0 := by decide +kernel

private theorem box36647_6_gram93_run : box36647_6_gram92_left.bind (run row36647Orientation.signs 5 0xa9617495956491544251) = box36647_6_gram93_run0 :=
  box36647_6_gram93_run0_eq

private def box36647_6_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram93_run0 0 0 5 6 (57309910024795) false).map Grid.toRows)
private def box36647_6_gram93_left : Option (Grid 11) := box36647_6_gram93_leftRows.map Grid.ofRows
private theorem box36647_6_gram93_left_eq : splitChild? row36647Orientation.signs box36647_6_gram93_run0 0 0 5 6 (57309910024795) false = box36647_6_gram93_left := by decide +kernel

private def box36647_6_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram93_run0 0 0 5 6 (57309910024795) true).map Grid.toRows)
private def box36647_6_gram93_right : Option (Grid 11) := box36647_6_gram93_rightRows.map Grid.ofRows
private theorem box36647_6_gram93_right_eq : splitChild? row36647Orientation.signs box36647_6_gram93_run0 0 0 5 6 (57309910024795) true = box36647_6_gram93_right := by decide +kernel

private def box36647_6_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram93_left.bind (run row36647Orientation.signs 8 0x804140a88073a062605287425042804182a681a686a486947054749264514051502192a6a465a2654265216561546152))).map Grid.toRows)
private def box36647_6_gram94_run0 : Option (Grid 11) := box36647_6_gram94_run0Rows.map Grid.ofRows
private theorem box36647_6_gram94_run0_eq : (box36647_6_gram93_left.bind (run row36647Orientation.signs 8 0x804140a88073a062605287425042804182a681a686a486947054749264514051502192a6a465a2654265216561546152)) = box36647_6_gram94_run0 := by decide +kernel

private def box36647_6_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram94_run0.bind (run row36647Orientation.signs 8 0x804140a88073a062605287425042804182a681a686a486947054749264514051))).map Grid.toRows)
private def box36647_6_gram94_run8 : Option (Grid 11) := box36647_6_gram94_run8Rows.map Grid.ofRows
private theorem box36647_6_gram94_run8_eq : (box36647_6_gram94_run0.bind (run row36647Orientation.signs 8 0x804140a88073a062605287425042804182a681a686a486947054749264514051)) = box36647_6_gram94_run8 := by decide +kernel

private def box36647_6_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram94_run8.bind (run row36647Orientation.signs 8 0x804140a88073a0626052874250428041))).map Grid.toRows)
private def box36647_6_gram94_run16 : Option (Grid 11) := box36647_6_gram94_run16Rows.map Grid.ofRows
private theorem box36647_6_gram94_run16_eq : (box36647_6_gram94_run8.bind (run row36647Orientation.signs 8 0x804140a88073a0626052874250428041)) = box36647_6_gram94_run16 := by decide +kernel

private theorem box36647_6_gram94_run : box36647_6_gram93_left.bind (run row36647Orientation.signs 24 0x804140a88073a062605287425042804182a681a686a486947054749264514051502192a6a465a2654265216561546152) = box36647_6_gram94_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x804140a88073a062605287425042804182a681a686a486947054749264514051502192a6a465a2654265216561546152 box36647_6_gram94_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x804140a88073a062605287425042804182a681a686a486947054749264514051 box36647_6_gram94_run8_eq (box36647_6_gram94_run16_eq))

def box36647_6_gram94 : Tree 11 := .close 24 0x804140a88073a062605287425042804182a681a686a486947054749264514051502192a6a465a2654265216561546152
private theorem box36647_6_gram94_checked : box36647_6_gram94.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram93_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram94_run (by decide +kernel)

private def box36647_6_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram93_right.bind (run row36647Orientation.signs 8 0x40a88073a0626052874240518041502182a681a6a165216586a486947254615470547492a45264514051502192a6a2654265216561546152))).map Grid.toRows)
private def box36647_6_gram95_run0 : Option (Grid 11) := box36647_6_gram95_run0Rows.map Grid.ofRows
private theorem box36647_6_gram95_run0_eq : (box36647_6_gram93_right.bind (run row36647Orientation.signs 8 0x40a88073a0626052874240518041502182a681a6a165216586a486947254615470547492a45264514051502192a6a2654265216561546152)) = box36647_6_gram95_run0 := by decide +kernel

private def box36647_6_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram95_run0.bind (run row36647Orientation.signs 8 0x40a88073a0626052874240518041502182a681a6a165216586a486947254615470547492a4526451))).map Grid.toRows)
private def box36647_6_gram95_run8 : Option (Grid 11) := box36647_6_gram95_run8Rows.map Grid.ofRows
private theorem box36647_6_gram95_run8_eq : (box36647_6_gram95_run0.bind (run row36647Orientation.signs 8 0x40a88073a0626052874240518041502182a681a6a165216586a486947254615470547492a4526451)) = box36647_6_gram95_run8 := by decide +kernel

private def box36647_6_gram95_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram95_run8.bind (run row36647Orientation.signs 8 0x40a88073a0626052874240518041502182a681a6a1652165))).map Grid.toRows)
private def box36647_6_gram95_run16 : Option (Grid 11) := box36647_6_gram95_run16Rows.map Grid.ofRows
private theorem box36647_6_gram95_run16_eq : (box36647_6_gram95_run8.bind (run row36647Orientation.signs 8 0x40a88073a0626052874240518041502182a681a6a1652165)) = box36647_6_gram95_run16 := by decide +kernel

private def box36647_6_gram95_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram95_run16.bind (run row36647Orientation.signs 4 0x40a88073a0626052))).map Grid.toRows)
private def box36647_6_gram95_run24 : Option (Grid 11) := box36647_6_gram95_run24Rows.map Grid.ofRows
private theorem box36647_6_gram95_run24_eq : (box36647_6_gram95_run16.bind (run row36647Orientation.signs 4 0x40a88073a0626052)) = box36647_6_gram95_run24 := by decide +kernel

private theorem box36647_6_gram95_run : box36647_6_gram93_right.bind (run row36647Orientation.signs 28 0x40a88073a0626052874240518041502182a681a6a165216586a486947254615470547492a45264514051502192a6a2654265216561546152) = box36647_6_gram95_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x40a88073a0626052874240518041502182a681a6a165216586a486947254615470547492a45264514051502192a6a2654265216561546152 box36647_6_gram95_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x40a88073a0626052874240518041502182a681a6a165216586a486947254615470547492a4526451 box36647_6_gram95_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x40a88073a0626052874240518041502182a681a6a1652165 box36647_6_gram95_run16_eq (box36647_6_gram95_run24_eq)))

def box36647_6_gram95 : Tree 11 := .close 28 0x40a88073a0626052874240518041502182a681a6a165216586a486947254615470547492a45264514051502192a6a2654265216561546152
private theorem box36647_6_gram95_checked : box36647_6_gram95.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram93_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram95_run (by decide +kernel)

def box36647_6_gram93 : Tree 11 := .split 5 0xa9617495956491544251 5 6 (57309910024795) box36647_6_gram94 box36647_6_gram95
private theorem box36647_6_gram93_checked : box36647_6_gram93.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram92_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram93_run box36647_6_gram93_left_eq box36647_6_gram93_right_eq box36647_6_gram94_checked box36647_6_gram95_checked

private def box36647_6_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram92_right.bind (run row36647Orientation.signs 6 0xa96174959564915461544251))).map Grid.toRows)
private def box36647_6_gram96_run0 : Option (Grid 11) := box36647_6_gram96_run0Rows.map Grid.ofRows
private theorem box36647_6_gram96_run0_eq : (box36647_6_gram92_right.bind (run row36647Orientation.signs 6 0xa96174959564915461544251)) = box36647_6_gram96_run0 := by decide +kernel

private theorem box36647_6_gram96_run : box36647_6_gram92_right.bind (run row36647Orientation.signs 6 0xa96174959564915461544251) = box36647_6_gram96_run0 :=
  box36647_6_gram96_run0_eq

private def box36647_6_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram96_run0 0 0 5 6 (57309910024795) false).map Grid.toRows)
private def box36647_6_gram96_left : Option (Grid 11) := box36647_6_gram96_leftRows.map Grid.ofRows
private theorem box36647_6_gram96_left_eq : splitChild? row36647Orientation.signs box36647_6_gram96_run0 0 0 5 6 (57309910024795) false = box36647_6_gram96_left := by decide +kernel

private def box36647_6_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram96_run0 0 0 5 6 (57309910024795) true).map Grid.toRows)
private def box36647_6_gram96_right : Option (Grid 11) := box36647_6_gram96_rightRows.map Grid.ofRows
private theorem box36647_6_gram96_right_eq : splitChild? row36647Orientation.signs box36647_6_gram96_run0 0 0 5 6 (57309910024795) true = box36647_6_gram96_right := by decide +kernel

private def box36647_6_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram96_left.bind (run row36647Orientation.signs 8 0xa0848073a062605287427042504240518041502182a992a681a6a465216598a486a4869461547492a462a4525042a96164514051502192a682a6a2654265a165216561546152))).map Grid.toRows)
private def box36647_6_gram97_run0 : Option (Grid 11) := box36647_6_gram97_run0Rows.map Grid.ofRows
private theorem box36647_6_gram97_run0_eq : (box36647_6_gram96_left.bind (run row36647Orientation.signs 8 0xa0848073a062605287427042504240518041502182a992a681a6a465216598a486a4869461547492a462a4525042a96164514051502192a682a6a2654265a165216561546152)) = box36647_6_gram97_run0 := by decide +kernel

private def box36647_6_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram97_run0.bind (run row36647Orientation.signs 8 0xa0848073a062605287427042504240518041502182a992a681a6a465216598a486a4869461547492a462a4525042a961645140515021))).map Grid.toRows)
private def box36647_6_gram97_run8 : Option (Grid 11) := box36647_6_gram97_run8Rows.map Grid.ofRows
private theorem box36647_6_gram97_run8_eq : (box36647_6_gram97_run0.bind (run row36647Orientation.signs 8 0xa0848073a062605287427042504240518041502182a992a681a6a465216598a486a4869461547492a462a4525042a961645140515021)) = box36647_6_gram97_run8 := by decide +kernel

private def box36647_6_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram97_run8.bind (run row36647Orientation.signs 8 0xa0848073a062605287427042504240518041502182a992a681a6a465216598a486a486946154))).map Grid.toRows)
private def box36647_6_gram97_run16 : Option (Grid 11) := box36647_6_gram97_run16Rows.map Grid.ofRows
private theorem box36647_6_gram97_run16_eq : (box36647_6_gram97_run8.bind (run row36647Orientation.signs 8 0xa0848073a062605287427042504240518041502182a992a681a6a465216598a486a486946154)) = box36647_6_gram97_run16 := by decide +kernel

private def box36647_6_gram97_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram97_run16.bind (run row36647Orientation.signs 8 0xa0848073a062605287427042504240518041502182a9))).map Grid.toRows)
private def box36647_6_gram97_run24 : Option (Grid 11) := box36647_6_gram97_run24Rows.map Grid.ofRows
private theorem box36647_6_gram97_run24_eq : (box36647_6_gram97_run16.bind (run row36647Orientation.signs 8 0xa0848073a062605287427042504240518041502182a9)) = box36647_6_gram97_run24 := by decide +kernel

private def box36647_6_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram97_run24.bind (run row36647Orientation.signs 3 0xa0848073a062))).map Grid.toRows)
private def box36647_6_gram97_run32 : Option (Grid 11) := box36647_6_gram97_run32Rows.map Grid.ofRows
private theorem box36647_6_gram97_run32_eq : (box36647_6_gram97_run24.bind (run row36647Orientation.signs 3 0xa0848073a062)) = box36647_6_gram97_run32 := by decide +kernel

private theorem box36647_6_gram97_run : box36647_6_gram96_left.bind (run row36647Orientation.signs 35 0xa0848073a062605287427042504240518041502182a992a681a6a465216598a486a4869461547492a462a4525042a96164514051502192a682a6a2654265a165216561546152) = box36647_6_gram97_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0xa0848073a062605287427042504240518041502182a992a681a6a465216598a486a4869461547492a462a4525042a96164514051502192a682a6a2654265a165216561546152 box36647_6_gram97_run0_eq (run_from_eq row36647Orientation.signs 8 19 0xa0848073a062605287427042504240518041502182a992a681a6a465216598a486a4869461547492a462a4525042a961645140515021 box36647_6_gram97_run8_eq (run_from_eq row36647Orientation.signs 8 11 0xa0848073a062605287427042504240518041502182a992a681a6a465216598a486a486946154 box36647_6_gram97_run16_eq (run_from_eq row36647Orientation.signs 8 3 0xa0848073a062605287427042504240518041502182a9 box36647_6_gram97_run24_eq (box36647_6_gram97_run32_eq))))

def box36647_6_gram97 : Tree 11 := .close 35 0xa0848073a062605287427042504240518041502182a992a681a6a465216598a486a4869461547492a462a4525042a96164514051502192a682a6a2654265a165216561546152
private theorem box36647_6_gram97_checked : box36647_6_gram97.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram96_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram97_run (by decide +kernel)

private def box36647_6_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram96_right.bind (run row36647Orientation.signs 8 0x40a8a0848073a062a4526052874282547054749240518541502192a682a681a6a2654265a165216561546152))).map Grid.toRows)
private def box36647_6_gram98_run0 : Option (Grid 11) := box36647_6_gram98_run0Rows.map Grid.ofRows
private theorem box36647_6_gram98_run0_eq : (box36647_6_gram96_right.bind (run row36647Orientation.signs 8 0x40a8a0848073a062a4526052874282547054749240518541502192a682a681a6a2654265a165216561546152)) = box36647_6_gram98_run0 := by decide +kernel

private def box36647_6_gram98_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram98_run0.bind (run row36647Orientation.signs 8 0x40a8a0848073a062a4526052874282547054749240518541502192a6))).map Grid.toRows)
private def box36647_6_gram98_run8 : Option (Grid 11) := box36647_6_gram98_run8Rows.map Grid.ofRows
private theorem box36647_6_gram98_run8_eq : (box36647_6_gram98_run0.bind (run row36647Orientation.signs 8 0x40a8a0848073a062a4526052874282547054749240518541502192a6)) = box36647_6_gram98_run8 := by decide +kernel

private def box36647_6_gram98_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram98_run8.bind (run row36647Orientation.signs 6 0x40a8a0848073a062a4526052))).map Grid.toRows)
private def box36647_6_gram98_run16 : Option (Grid 11) := box36647_6_gram98_run16Rows.map Grid.ofRows
private theorem box36647_6_gram98_run16_eq : (box36647_6_gram98_run8.bind (run row36647Orientation.signs 6 0x40a8a0848073a062a4526052)) = box36647_6_gram98_run16 := by decide +kernel

private theorem box36647_6_gram98_run : box36647_6_gram96_right.bind (run row36647Orientation.signs 22 0x40a8a0848073a062a4526052874282547054749240518541502192a682a681a6a2654265a165216561546152) = box36647_6_gram98_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x40a8a0848073a062a4526052874282547054749240518541502192a682a681a6a2654265a165216561546152 box36647_6_gram98_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x40a8a0848073a062a4526052874282547054749240518541502192a6 box36647_6_gram98_run8_eq (box36647_6_gram98_run16_eq))

def box36647_6_gram98 : Tree 11 := .close 22 0x40a8a0848073a062a4526052874282547054749240518541502192a682a681a6a2654265a165216561546152
private theorem box36647_6_gram98_checked : box36647_6_gram98.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram96_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram98_run (by decide +kernel)

def box36647_6_gram96 : Tree 11 := .split 6 0xa96174959564915461544251 5 6 (57309910024795) box36647_6_gram97 box36647_6_gram98
private theorem box36647_6_gram96_checked : box36647_6_gram96.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram92_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram96_run box36647_6_gram96_left_eq box36647_6_gram96_right_eq box36647_6_gram97_checked box36647_6_gram98_checked

def box36647_6_gram92 : Tree 11 := .split 6 0xa9646152a496216586946154 4 5 (82749342637072) box36647_6_gram93 box36647_6_gram96
private theorem box36647_6_gram92_checked : box36647_6_gram92.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram91_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram92_run box36647_6_gram92_left_eq box36647_6_gram92_right_eq box36647_6_gram93_checked box36647_6_gram96_checked

private def box36647_6_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram91_right.bind (run row36647Orientation.signs 2 0x65416154))).map Grid.toRows)
private def box36647_6_gram99_run0 : Option (Grid 11) := box36647_6_gram99_run0Rows.map Grid.ofRows
private theorem box36647_6_gram99_run0_eq : (box36647_6_gram91_right.bind (run row36647Orientation.signs 2 0x65416154)) = box36647_6_gram99_run0 := by decide +kernel

private theorem box36647_6_gram99_run : box36647_6_gram91_right.bind (run row36647Orientation.signs 2 0x65416154) = box36647_6_gram99_run0 :=
  box36647_6_gram99_run0_eq

def box36647_6_gram99 : Tree 11 := .close 2 0x65416154
private theorem box36647_6_gram99_checked : box36647_6_gram99.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram91_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram99_run (by decide +kernel)

def box36647_6_gram91 : Tree 11 := .split 9 0x21a6615221a6615221a661949154a2659564 4 6 (-171787356780043) box36647_6_gram92 box36647_6_gram99
private theorem box36647_6_gram91_checked : box36647_6_gram91.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram90_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram91_run box36647_6_gram91_left_eq box36647_6_gram91_right_eq box36647_6_gram92_checked box36647_6_gram99_checked

private def box36647_6_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram90_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_6_gram100_run0 : Option (Grid 11) := box36647_6_gram100_run0Rows.map Grid.ofRows
private theorem box36647_6_gram100_run0_eq : (box36647_6_gram90_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_6_gram100_run0 := by decide +kernel

private theorem box36647_6_gram100_run : box36647_6_gram90_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_6_gram100_run0 :=
  box36647_6_gram100_run0_eq

private def box36647_6_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram100_run0 0 0 4 6 (-171787356780043) false).map Grid.toRows)
private def box36647_6_gram100_left : Option (Grid 11) := box36647_6_gram100_leftRows.map Grid.ofRows
private theorem box36647_6_gram100_left_eq : splitChild? row36647Orientation.signs box36647_6_gram100_run0 0 0 4 6 (-171787356780043) false = box36647_6_gram100_left := by decide +kernel

private def box36647_6_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram100_run0 0 0 4 6 (-171787356780043) true).map Grid.toRows)
private def box36647_6_gram100_right : Option (Grid 11) := box36647_6_gram100_rightRows.map Grid.ofRows
private theorem box36647_6_gram100_right_eq : splitChild? row36647Orientation.signs box36647_6_gram100_run0 0 0 4 6 (-171787356780043) true = box36647_6_gram100_right := by decide +kernel

private def box36647_6_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram100_left.bind (run row36647Orientation.signs 8 0x215421a66152425142a621a6a46561949154a4969564))).map Grid.toRows)
private def box36647_6_gram101_run0 : Option (Grid 11) := box36647_6_gram101_run0Rows.map Grid.ofRows
private theorem box36647_6_gram101_run0_eq : (box36647_6_gram100_left.bind (run row36647Orientation.signs 8 0x215421a66152425142a621a6a46561949154a4969564)) = box36647_6_gram101_run0 := by decide +kernel

private def box36647_6_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram101_run0.bind (run row36647Orientation.signs 3 0x215421a66152))).map Grid.toRows)
private def box36647_6_gram101_run8 : Option (Grid 11) := box36647_6_gram101_run8Rows.map Grid.ofRows
private theorem box36647_6_gram101_run8_eq : (box36647_6_gram101_run0.bind (run row36647Orientation.signs 3 0x215421a66152)) = box36647_6_gram101_run8 := by decide +kernel

private theorem box36647_6_gram101_run : box36647_6_gram100_left.bind (run row36647Orientation.signs 11 0x215421a66152425142a621a6a46561949154a4969564) = box36647_6_gram101_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x215421a66152425142a621a6a46561949154a4969564 box36647_6_gram101_run0_eq (box36647_6_gram101_run8_eq)

private def box36647_6_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram101_run8 0 0 4 5 (82749342637072) false).map Grid.toRows)
private def box36647_6_gram101_left : Option (Grid 11) := box36647_6_gram101_leftRows.map Grid.ofRows
private theorem box36647_6_gram101_left_eq : splitChild? row36647Orientation.signs box36647_6_gram101_run8 0 0 4 5 (82749342637072) false = box36647_6_gram101_left := by decide +kernel

private def box36647_6_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram101_run8 0 0 4 5 (82749342637072) true).map Grid.toRows)
private def box36647_6_gram101_right : Option (Grid 11) := box36647_6_gram101_rightRows.map Grid.ofRows
private theorem box36647_6_gram101_right_eq : splitChild? row36647Orientation.signs box36647_6_gram101_run8 0 0 4 5 (82749342637072) true = box36647_6_gram101_right := by decide +kernel

private def box36647_6_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram101_left.bind (run row36647Orientation.signs 8 0x42a6a452645242a6a45242a6a45242a6a4524251))).map Grid.toRows)
private def box36647_6_gram102_run0 : Option (Grid 11) := box36647_6_gram102_run0Rows.map Grid.ofRows
private theorem box36647_6_gram102_run0_eq : (box36647_6_gram101_left.bind (run row36647Orientation.signs 8 0x42a6a452645242a6a45242a6a45242a6a4524251)) = box36647_6_gram102_run0 := by decide +kernel

private def box36647_6_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram102_run0.bind (run row36647Orientation.signs 2 0x42a6a452))).map Grid.toRows)
private def box36647_6_gram102_run8 : Option (Grid 11) := box36647_6_gram102_run8Rows.map Grid.ofRows
private theorem box36647_6_gram102_run8_eq : (box36647_6_gram102_run0.bind (run row36647Orientation.signs 2 0x42a6a452)) = box36647_6_gram102_run8 := by decide +kernel

private theorem box36647_6_gram102_run : box36647_6_gram101_left.bind (run row36647Orientation.signs 10 0x42a6a452645242a6a45242a6a45242a6a4524251) = box36647_6_gram102_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x42a6a452645242a6a45242a6a45242a6a4524251 box36647_6_gram102_run0_eq (box36647_6_gram102_run8_eq)

private def box36647_6_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram102_run8 0 0 5 6 (82749342637072) false).map Grid.toRows)
private def box36647_6_gram102_left : Option (Grid 11) := box36647_6_gram102_leftRows.map Grid.ofRows
private theorem box36647_6_gram102_left_eq : splitChild? row36647Orientation.signs box36647_6_gram102_run8 0 0 5 6 (82749342637072) false = box36647_6_gram102_left := by decide +kernel

private def box36647_6_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram102_run8 0 0 5 6 (82749342637072) true).map Grid.toRows)
private def box36647_6_gram102_right : Option (Grid 11) := box36647_6_gram102_rightRows.map Grid.ofRows
private theorem box36647_6_gram102_right_eq : splitChild? row36647Orientation.signs box36647_6_gram102_run8 0 0 5 6 (82749342637072) true = box36647_6_gram102_right := by decide +kernel

private def box36647_6_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram102_left.bind (run row36647Orientation.signs 3 0x546264526542))).map Grid.toRows)
private def box36647_6_gram103_run0 : Option (Grid 11) := box36647_6_gram103_run0Rows.map Grid.ofRows
private theorem box36647_6_gram103_run0_eq : (box36647_6_gram102_left.bind (run row36647Orientation.signs 3 0x546264526542)) = box36647_6_gram103_run0 := by decide +kernel

private theorem box36647_6_gram103_run : box36647_6_gram102_left.bind (run row36647Orientation.signs 3 0x546264526542) = box36647_6_gram103_run0 :=
  box36647_6_gram103_run0_eq

def box36647_6_gram103 : Tree 11 := .close 3 0x546264526542
private theorem box36647_6_gram103_checked : box36647_6_gram103.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram102_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram103_run (by decide +kernel)

private def box36647_6_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram102_right.bind (run row36647Orientation.signs 8 0x542142a621a6a465a265a1656154645261526542))).map Grid.toRows)
private def box36647_6_gram104_run0 : Option (Grid 11) := box36647_6_gram104_run0Rows.map Grid.ofRows
private theorem box36647_6_gram104_run0_eq : (box36647_6_gram102_right.bind (run row36647Orientation.signs 8 0x542142a621a6a465a265a1656154645261526542)) = box36647_6_gram104_run0 := by decide +kernel

private def box36647_6_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram104_run0.bind (run row36647Orientation.signs 2 0x542142a6))).map Grid.toRows)
private def box36647_6_gram104_run8 : Option (Grid 11) := box36647_6_gram104_run8Rows.map Grid.ofRows
private theorem box36647_6_gram104_run8_eq : (box36647_6_gram104_run0.bind (run row36647Orientation.signs 2 0x542142a6)) = box36647_6_gram104_run8 := by decide +kernel

private theorem box36647_6_gram104_run : box36647_6_gram102_right.bind (run row36647Orientation.signs 10 0x542142a621a6a465a265a1656154645261526542) = box36647_6_gram104_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x542142a621a6a465a265a1656154645261526542 box36647_6_gram104_run0_eq (box36647_6_gram104_run8_eq)

def box36647_6_gram104 : Tree 11 := .close 10 0x542142a621a6a465a265a1656154645261526542
private theorem box36647_6_gram104_checked : box36647_6_gram104.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram102_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram104_run (by decide +kernel)

def box36647_6_gram102 : Tree 11 := .split 10 0x42a6a452645242a6a45242a6a45242a6a4524251 5 6 (82749342637072) box36647_6_gram103 box36647_6_gram104
private theorem box36647_6_gram102_checked : box36647_6_gram102.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram101_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram102_run box36647_6_gram102_left_eq box36647_6_gram102_right_eq box36647_6_gram103_checked box36647_6_gram104_checked

private def box36647_6_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram101_right.bind (run row36647Orientation.signs 8 0x42a62154a45242a6a45242a6a4654251))).map Grid.toRows)
private def box36647_6_gram105_run0 : Option (Grid 11) := box36647_6_gram105_run0Rows.map Grid.ofRows
private theorem box36647_6_gram105_run0_eq : (box36647_6_gram101_right.bind (run row36647Orientation.signs 8 0x42a62154a45242a6a45242a6a4654251)) = box36647_6_gram105_run0 := by decide +kernel

private theorem box36647_6_gram105_run : box36647_6_gram101_right.bind (run row36647Orientation.signs 8 0x42a62154a45242a6a45242a6a4654251) = box36647_6_gram105_run0 :=
  box36647_6_gram105_run0_eq

private def box36647_6_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram105_run0 0 0 5 6 (82749342637072) false).map Grid.toRows)
private def box36647_6_gram105_left : Option (Grid 11) := box36647_6_gram105_leftRows.map Grid.ofRows
private theorem box36647_6_gram105_left_eq : splitChild? row36647Orientation.signs box36647_6_gram105_run0 0 0 5 6 (82749342637072) false = box36647_6_gram105_left := by decide +kernel

private def box36647_6_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_6_gram105_run0 0 0 5 6 (82749342637072) true).map Grid.toRows)
private def box36647_6_gram105_right : Option (Grid 11) := box36647_6_gram105_rightRows.map Grid.ofRows
private theorem box36647_6_gram105_right_eq : splitChild? row36647Orientation.signs box36647_6_gram105_run0 0 0 5 6 (82749342637072) true = box36647_6_gram105_right := by decide +kernel

private def box36647_6_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram105_left.bind (run row36647Orientation.signs 8 0x516461546452615265425461645142a6a465a26561546152))).map Grid.toRows)
private def box36647_6_gram106_run0 : Option (Grid 11) := box36647_6_gram106_run0Rows.map Grid.ofRows
private theorem box36647_6_gram106_run0_eq : (box36647_6_gram105_left.bind (run row36647Orientation.signs 8 0x516461546452615265425461645142a6a465a26561546152)) = box36647_6_gram106_run0 := by decide +kernel

private def box36647_6_gram106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram106_run0.bind (run row36647Orientation.signs 4 0x5164615464526152))).map Grid.toRows)
private def box36647_6_gram106_run8 : Option (Grid 11) := box36647_6_gram106_run8Rows.map Grid.ofRows
private theorem box36647_6_gram106_run8_eq : (box36647_6_gram106_run0.bind (run row36647Orientation.signs 4 0x5164615464526152)) = box36647_6_gram106_run8 := by decide +kernel

private theorem box36647_6_gram106_run : box36647_6_gram105_left.bind (run row36647Orientation.signs 12 0x516461546452615265425461645142a6a465a26561546152) = box36647_6_gram106_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x516461546452615265425461645142a6a465a26561546152 box36647_6_gram106_run0_eq (box36647_6_gram106_run8_eq)

def box36647_6_gram106 : Tree 11 := .close 12 0x516461546452615265425461645142a6a465a26561546152
private theorem box36647_6_gram106_checked : box36647_6_gram106.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram105_left = true :=
  Tree.checkToFrom_close_eq box36647_6_gram106_run (by decide +kernel)

private def box36647_6_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram105_right.bind (run row36647Orientation.signs 8 0x70657083807360528742654280427042769140515021821081a942a672a574957195a265a165716598a482a491a49564915461542154a462a45264526152a74265428042a96140518041502142a6749582a491a481a4956482542154a45264525042a961765140518541502182a642a681a621a6a465a265a16586949154615464526152))).map Grid.toRows)
private def box36647_6_gram107_run0 : Option (Grid 11) := box36647_6_gram107_run0Rows.map Grid.ofRows
private theorem box36647_6_gram107_run0_eq : (box36647_6_gram105_right.bind (run row36647Orientation.signs 8 0x70657083807360528742654280427042769140515021821081a942a672a574957195a265a165716598a482a491a49564915461542154a462a45264526152a74265428042a96140518041502142a6749582a491a481a4956482542154a45264525042a961765140518541502182a642a681a621a6a465a265a16586949154615464526152)) = box36647_6_gram107_run0 := by decide +kernel

private def box36647_6_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram107_run0.bind (run row36647Orientation.signs 8 0x70657083807360528742654280427042769140515021821081a942a672a574957195a265a165716598a482a491a49564915461542154a462a45264526152a74265428042a96140518041502142a6749582a491a481a4956482542154a45264525042a961765140518541502182a642a681a621a6))).map Grid.toRows)
private def box36647_6_gram107_run8 : Option (Grid 11) := box36647_6_gram107_run8Rows.map Grid.ofRows
private theorem box36647_6_gram107_run8_eq : (box36647_6_gram107_run0.bind (run row36647Orientation.signs 8 0x70657083807360528742654280427042769140515021821081a942a672a574957195a265a165716598a482a491a49564915461542154a462a45264526152a74265428042a96140518041502142a6749582a491a481a4956482542154a45264525042a961765140518541502182a642a681a621a6)) = box36647_6_gram107_run8 := by decide +kernel

private def box36647_6_gram107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram107_run8.bind (run row36647Orientation.signs 8 0x70657083807360528742654280427042769140515021821081a942a672a574957195a265a165716598a482a491a49564915461542154a462a45264526152a74265428042a96140518041502142a6749582a491a481a4956482542154a45264525042a961))).map Grid.toRows)
private def box36647_6_gram107_run16 : Option (Grid 11) := box36647_6_gram107_run16Rows.map Grid.ofRows
private theorem box36647_6_gram107_run16_eq : (box36647_6_gram107_run8.bind (run row36647Orientation.signs 8 0x70657083807360528742654280427042769140515021821081a942a672a574957195a265a165716598a482a491a49564915461542154a462a45264526152a74265428042a96140518041502142a6749582a491a481a4956482542154a45264525042a961)) = box36647_6_gram107_run16 := by decide +kernel

private def box36647_6_gram107_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram107_run16.bind (run row36647Orientation.signs 8 0x70657083807360528742654280427042769140515021821081a942a672a574957195a265a165716598a482a491a49564915461542154a462a45264526152a74265428042a96140518041502142a6749582a491a4))).map Grid.toRows)
private def box36647_6_gram107_run24 : Option (Grid 11) := box36647_6_gram107_run24Rows.map Grid.ofRows
private theorem box36647_6_gram107_run24_eq : (box36647_6_gram107_run16.bind (run row36647Orientation.signs 8 0x70657083807360528742654280427042769140515021821081a942a672a574957195a265a165716598a482a491a49564915461542154a462a45264526152a74265428042a96140518041502142a6749582a491a4)) = box36647_6_gram107_run24 := by decide +kernel

private def box36647_6_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram107_run24.bind (run row36647Orientation.signs 8 0x70657083807360528742654280427042769140515021821081a942a672a574957195a265a165716598a482a491a49564915461542154a462a45264526152a74265428042))).map Grid.toRows)
private def box36647_6_gram107_run32 : Option (Grid 11) := box36647_6_gram107_run32Rows.map Grid.ofRows
private theorem box36647_6_gram107_run32_eq : (box36647_6_gram107_run24.bind (run row36647Orientation.signs 8 0x70657083807360528742654280427042769140515021821081a942a672a574957195a265a165716598a482a491a49564915461542154a462a45264526152a74265428042)) = box36647_6_gram107_run32 := by decide +kernel

private def box36647_6_gram107_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram107_run32.bind (run row36647Orientation.signs 8 0x70657083807360528742654280427042769140515021821081a942a672a574957195a265a165716598a482a491a4956491546154))).map Grid.toRows)
private def box36647_6_gram107_run40 : Option (Grid 11) := box36647_6_gram107_run40Rows.map Grid.ofRows
private theorem box36647_6_gram107_run40_eq : (box36647_6_gram107_run32.bind (run row36647Orientation.signs 8 0x70657083807360528742654280427042769140515021821081a942a672a574957195a265a165716598a482a491a4956491546154)) = box36647_6_gram107_run40 := by decide +kernel

private def box36647_6_gram107_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram107_run40.bind (run row36647Orientation.signs 8 0x70657083807360528742654280427042769140515021821081a942a672a574957195a265))).map Grid.toRows)
private def box36647_6_gram107_run48 : Option (Grid 11) := box36647_6_gram107_run48Rows.map Grid.ofRows
private theorem box36647_6_gram107_run48_eq : (box36647_6_gram107_run40.bind (run row36647Orientation.signs 8 0x70657083807360528742654280427042769140515021821081a942a672a574957195a265)) = box36647_6_gram107_run48 := by decide +kernel

private def box36647_6_gram107_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram107_run48.bind (run row36647Orientation.signs 8 0x7065708380736052874265428042704276914051))).map Grid.toRows)
private def box36647_6_gram107_run56 : Option (Grid 11) := box36647_6_gram107_run56Rows.map Grid.ofRows
private theorem box36647_6_gram107_run56_eq : (box36647_6_gram107_run48.bind (run row36647Orientation.signs 8 0x7065708380736052874265428042704276914051)) = box36647_6_gram107_run56 := by decide +kernel

private def box36647_6_gram107_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram107_run56.bind (run row36647Orientation.signs 2 0x70657083))).map Grid.toRows)
private def box36647_6_gram107_run64 : Option (Grid 11) := box36647_6_gram107_run64Rows.map Grid.ofRows
private theorem box36647_6_gram107_run64_eq : (box36647_6_gram107_run56.bind (run row36647Orientation.signs 2 0x70657083)) = box36647_6_gram107_run64 := by decide +kernel

private theorem box36647_6_gram107_run : box36647_6_gram105_right.bind (run row36647Orientation.signs 66 0x70657083807360528742654280427042769140515021821081a942a672a574957195a265a165716598a482a491a49564915461542154a462a45264526152a74265428042a96140518041502142a6749582a491a481a4956482542154a45264525042a961765140518541502182a642a681a621a6a465a265a16586949154615464526152) = box36647_6_gram107_run64 :=
  run_from_eq row36647Orientation.signs 8 58 0x70657083807360528742654280427042769140515021821081a942a672a574957195a265a165716598a482a491a49564915461542154a462a45264526152a74265428042a96140518041502142a6749582a491a481a4956482542154a45264525042a961765140518541502182a642a681a621a6a465a265a16586949154615464526152 box36647_6_gram107_run0_eq (run_from_eq row36647Orientation.signs 8 50 0x70657083807360528742654280427042769140515021821081a942a672a574957195a265a165716598a482a491a49564915461542154a462a45264526152a74265428042a96140518041502142a6749582a491a481a4956482542154a45264525042a961765140518541502182a642a681a621a6 box36647_6_gram107_run8_eq (run_from_eq row36647Orientation.signs 8 42 0x70657083807360528742654280427042769140515021821081a942a672a574957195a265a165716598a482a491a49564915461542154a462a45264526152a74265428042a96140518041502142a6749582a491a481a4956482542154a45264525042a961 box36647_6_gram107_run16_eq (run_from_eq row36647Orientation.signs 8 34 0x70657083807360528742654280427042769140515021821081a942a672a574957195a265a165716598a482a491a49564915461542154a462a45264526152a74265428042a96140518041502142a6749582a491a4 box36647_6_gram107_run24_eq (run_from_eq row36647Orientation.signs 8 26 0x70657083807360528742654280427042769140515021821081a942a672a574957195a265a165716598a482a491a49564915461542154a462a45264526152a74265428042 box36647_6_gram107_run32_eq (run_from_eq row36647Orientation.signs 8 18 0x70657083807360528742654280427042769140515021821081a942a672a574957195a265a165716598a482a491a4956491546154 box36647_6_gram107_run40_eq (run_from_eq row36647Orientation.signs 8 10 0x70657083807360528742654280427042769140515021821081a942a672a574957195a265 box36647_6_gram107_run48_eq (run_from_eq row36647Orientation.signs 8 2 0x7065708380736052874265428042704276914051 box36647_6_gram107_run56_eq (box36647_6_gram107_run64_eq))))))))

def box36647_6_gram107 : Tree 11 := .close 66 0x70657083807360528742654280427042769140515021821081a942a672a574957195a265a165716598a482a491a49564915461542154a462a45264526152a74265428042a96140518041502142a6749582a491a481a4956482542154a45264525042a961765140518541502182a642a681a621a6a465a265a16586949154615464526152
private theorem box36647_6_gram107_checked : box36647_6_gram107.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram105_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram107_run (by decide +kernel)

def box36647_6_gram105 : Tree 11 := .split 8 0x42a62154a45242a6a45242a6a4654251 5 6 (82749342637072) box36647_6_gram106 box36647_6_gram107
private theorem box36647_6_gram105_checked : box36647_6_gram105.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram101_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram105_run box36647_6_gram105_left_eq box36647_6_gram105_right_eq box36647_6_gram106_checked box36647_6_gram107_checked

def box36647_6_gram101 : Tree 11 := .split 11 0x215421a66152425142a621a6a46561949154a4969564 4 5 (82749342637072) box36647_6_gram102 box36647_6_gram105
private theorem box36647_6_gram101_checked : box36647_6_gram101.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram100_left = true :=
  Tree.checkToFrom_split_eq box36647_6_gram101_run box36647_6_gram101_left_eq box36647_6_gram101_right_eq box36647_6_gram102_checked box36647_6_gram105_checked

private def box36647_6_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_6_gram100_right.bind (run row36647Orientation.signs 7 0x6542425121a66194915442a69564))).map Grid.toRows)
private def box36647_6_gram108_run0 : Option (Grid 11) := box36647_6_gram108_run0Rows.map Grid.ofRows
private theorem box36647_6_gram108_run0_eq : (box36647_6_gram100_right.bind (run row36647Orientation.signs 7 0x6542425121a66194915442a69564)) = box36647_6_gram108_run0 := by decide +kernel

private theorem box36647_6_gram108_run : box36647_6_gram100_right.bind (run row36647Orientation.signs 7 0x6542425121a66194915442a69564) = box36647_6_gram108_run0 :=
  box36647_6_gram108_run0_eq

def box36647_6_gram108 : Tree 11 := .close 7 0x6542425121a66194915442a69564
private theorem box36647_6_gram108_checked : box36647_6_gram108.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram100_right = true :=
  Tree.checkToFrom_close_eq box36647_6_gram108_run (by decide +kernel)

def box36647_6_gram100 : Tree 11 := .split 1 0xa265 4 6 (-171787356780043) box36647_6_gram101 box36647_6_gram108
private theorem box36647_6_gram100_checked : box36647_6_gram100.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram90_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram100_run box36647_6_gram100_left_eq box36647_6_gram100_right_eq box36647_6_gram101_checked box36647_6_gram108_checked

def box36647_6_gram90 : Tree 11 := .split 0 0x0 5 6 (70029626330934) box36647_6_gram91 box36647_6_gram100
private theorem box36647_6_gram90_checked : box36647_6_gram90.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram70_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram90_run box36647_6_gram90_left_eq box36647_6_gram90_right_eq box36647_6_gram91_checked box36647_6_gram100_checked

def box36647_6_gram70 : Tree 11 := .split 0 0x0 4 5 (70029626330934) box36647_6_gram71 box36647_6_gram90
theorem box36647_6_gram70_checked : box36647_6_gram70.checkToFrom row36647Orientation.signs (fun _ => false) box36647_6_gram60_right = true :=
  Tree.checkToFrom_split_eq box36647_6_gram70_run box36647_6_gram70_left_eq box36647_6_gram70_right_eq box36647_6_gram71_checked box36647_6_gram90_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
