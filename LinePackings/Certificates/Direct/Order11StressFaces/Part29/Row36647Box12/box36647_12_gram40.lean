module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box12.Bounds

/-! # Gram checks for row 36647 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram24_right.bind (run row36647Orientation.signs 3 0x42a621a66194))).map Grid.toRows)
private def box36647_12_gram40_run0 : Option (Grid 11) := box36647_12_gram40_run0Rows.map Grid.ofRows
private theorem box36647_12_gram40_run0_eq : (box36647_12_gram24_right.bind (run row36647Orientation.signs 3 0x42a621a66194)) = box36647_12_gram40_run0 := by decide +kernel

private theorem box36647_12_gram40_run : box36647_12_gram24_right.bind (run row36647Orientation.signs 3 0x42a621a66194) = box36647_12_gram40_run0 :=
  box36647_12_gram40_run0_eq

private def box36647_12_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram40_run0 0 0 5 6 (75534551577465) false).map Grid.toRows)
private def box36647_12_gram40_left : Option (Grid 11) := box36647_12_gram40_leftRows.map Grid.ofRows
private theorem box36647_12_gram40_left_eq : splitChild? row36647Orientation.signs box36647_12_gram40_run0 0 0 5 6 (75534551577465) false = box36647_12_gram40_left := by decide +kernel

private def box36647_12_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram40_run0 0 0 5 6 (75534551577465) true).map Grid.toRows)
private def box36647_12_gram40_right : Option (Grid 11) := box36647_12_gram40_rightRows.map Grid.ofRows
private theorem box36647_12_gram40_right_eq : splitChild? row36647Orientation.signs box36647_12_gram40_run0 0 0 5 6 (75534551577465) true = box36647_12_gram40_right := by decide +kernel

private def box36647_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram40_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_12_gram41_run0 : Option (Grid 11) := box36647_12_gram41_run0Rows.map Grid.ofRows
private theorem box36647_12_gram41_run0_eq : (box36647_12_gram40_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_12_gram41_run0 := by decide +kernel

private theorem box36647_12_gram41_run : box36647_12_gram40_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_12_gram41_run0 :=
  box36647_12_gram41_run0_eq

private def box36647_12_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram41_run0 0 0 4 5 (13398837472052) false).map Grid.toRows)
private def box36647_12_gram41_left : Option (Grid 11) := box36647_12_gram41_leftRows.map Grid.ofRows
private theorem box36647_12_gram41_left_eq : splitChild? row36647Orientation.signs box36647_12_gram41_run0 0 0 4 5 (13398837472052) false = box36647_12_gram41_left := by decide +kernel

private def box36647_12_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram41_run0 0 0 4 5 (13398837472052) true).map Grid.toRows)
private def box36647_12_gram41_right : Option (Grid 11) := box36647_12_gram41_rightRows.map Grid.ofRows
private theorem box36647_12_gram41_right_eq : splitChild? row36647Orientation.signs box36647_12_gram41_run0 0 0 4 5 (13398837472052) true = box36647_12_gram41_right := by decide +kernel

private def box36647_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram41_left.bind (run row36647Orientation.signs 6 0x72547495a465426595649541))).map Grid.toRows)
private def box36647_12_gram42_run0 : Option (Grid 11) := box36647_12_gram42_run0Rows.map Grid.ofRows
private theorem box36647_12_gram42_run0_eq : (box36647_12_gram41_left.bind (run row36647Orientation.signs 6 0x72547495a465426595649541)) = box36647_12_gram42_run0 := by decide +kernel

private theorem box36647_12_gram42_run : box36647_12_gram41_left.bind (run row36647Orientation.signs 6 0x72547495a465426595649541) = box36647_12_gram42_run0 :=
  box36647_12_gram42_run0_eq

private def box36647_12_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram42_run0 0 0 4 6 (-162524551325044) false).map Grid.toRows)
private def box36647_12_gram42_left : Option (Grid 11) := box36647_12_gram42_leftRows.map Grid.ofRows
private theorem box36647_12_gram42_left_eq : splitChild? row36647Orientation.signs box36647_12_gram42_run0 0 0 4 6 (-162524551325044) false = box36647_12_gram42_left := by decide +kernel

private def box36647_12_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram42_run0 0 0 4 6 (-162524551325044) true).map Grid.toRows)
private def box36647_12_gram42_right : Option (Grid 11) := box36647_12_gram42_rightRows.map Grid.ofRows
private theorem box36647_12_gram42_right_eq : splitChild? row36647Orientation.signs box36647_12_gram42_run0 0 0 4 6 (-162524551325044) true = box36647_12_gram42_right := by decide +kernel

private def box36647_12_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram42_left.bind (run row36647Orientation.signs 8 0x521050977083807380928742904182a9986492549154827387424051502182a674954265216586a48694a9649564))).map Grid.toRows)
private def box36647_12_gram43_run0 : Option (Grid 11) := box36647_12_gram43_run0Rows.map Grid.ofRows
private theorem box36647_12_gram43_run0_eq : (box36647_12_gram42_left.bind (run row36647Orientation.signs 8 0x521050977083807380928742904182a9986492549154827387424051502182a674954265216586a48694a9649564)) = box36647_12_gram43_run0 := by decide +kernel

private def box36647_12_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram43_run0.bind (run row36647Orientation.signs 8 0x521050977083807380928742904182a99864925491548273874240515021))).map Grid.toRows)
private def box36647_12_gram43_run8 : Option (Grid 11) := box36647_12_gram43_run8Rows.map Grid.ofRows
private theorem box36647_12_gram43_run8_eq : (box36647_12_gram43_run0.bind (run row36647Orientation.signs 8 0x521050977083807380928742904182a99864925491548273874240515021)) = box36647_12_gram43_run8 := by decide +kernel

private def box36647_12_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram43_run8.bind (run row36647Orientation.signs 7 0x5210509770838073809287429041))).map Grid.toRows)
private def box36647_12_gram43_run16 : Option (Grid 11) := box36647_12_gram43_run16Rows.map Grid.ofRows
private theorem box36647_12_gram43_run16_eq : (box36647_12_gram43_run8.bind (run row36647Orientation.signs 7 0x5210509770838073809287429041)) = box36647_12_gram43_run16 := by decide +kernel

private theorem box36647_12_gram43_run : box36647_12_gram42_left.bind (run row36647Orientation.signs 23 0x521050977083807380928742904182a9986492549154827387424051502182a674954265216586a48694a9649564) = box36647_12_gram43_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x521050977083807380928742904182a9986492549154827387424051502182a674954265216586a48694a9649564 box36647_12_gram43_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x521050977083807380928742904182a99864925491548273874240515021 box36647_12_gram43_run8_eq (box36647_12_gram43_run16_eq))

def box36647_12_gram43 : Tree 11 := .close 23 0x521050977083807380928742904182a9986492549154827387424051502182a674954265216586a48694a9649564
private theorem box36647_12_gram43_checked : box36647_12_gram43.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram42_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram43_run (by decide +kernel)

private def box36647_12_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram42_right.bind (run row36647Orientation.signs 8 0x521050977083807380928742904182a9a964986492549154827387424051502182a574954265216586a4619495648564))).map Grid.toRows)
private def box36647_12_gram44_run0 : Option (Grid 11) := box36647_12_gram44_run0Rows.map Grid.ofRows
private theorem box36647_12_gram44_run0_eq : (box36647_12_gram42_right.bind (run row36647Orientation.signs 8 0x521050977083807380928742904182a9a964986492549154827387424051502182a574954265216586a4619495648564)) = box36647_12_gram44_run0 := by decide +kernel

private def box36647_12_gram44_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram44_run0.bind (run row36647Orientation.signs 8 0x521050977083807380928742904182a9a9649864925491548273874240515021))).map Grid.toRows)
private def box36647_12_gram44_run8 : Option (Grid 11) := box36647_12_gram44_run8Rows.map Grid.ofRows
private theorem box36647_12_gram44_run8_eq : (box36647_12_gram44_run0.bind (run row36647Orientation.signs 8 0x521050977083807380928742904182a9a9649864925491548273874240515021)) = box36647_12_gram44_run8 := by decide +kernel

private def box36647_12_gram44_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram44_run8.bind (run row36647Orientation.signs 8 0x521050977083807380928742904182a9))).map Grid.toRows)
private def box36647_12_gram44_run16 : Option (Grid 11) := box36647_12_gram44_run16Rows.map Grid.ofRows
private theorem box36647_12_gram44_run16_eq : (box36647_12_gram44_run8.bind (run row36647Orientation.signs 8 0x521050977083807380928742904182a9)) = box36647_12_gram44_run16 := by decide +kernel

private theorem box36647_12_gram44_run : box36647_12_gram42_right.bind (run row36647Orientation.signs 24 0x521050977083807380928742904182a9a964986492549154827387424051502182a574954265216586a4619495648564) = box36647_12_gram44_run16 :=
  run_from_eq row36647Orientation.signs 8 16 0x521050977083807380928742904182a9a964986492549154827387424051502182a574954265216586a4619495648564 box36647_12_gram44_run0_eq (run_from_eq row36647Orientation.signs 8 8 0x521050977083807380928742904182a9a9649864925491548273874240515021 box36647_12_gram44_run8_eq (box36647_12_gram44_run16_eq))

def box36647_12_gram44 : Tree 11 := .close 24 0x521050977083807380928742904182a9a964986492549154827387424051502182a574954265216586a4619495648564
private theorem box36647_12_gram44_checked : box36647_12_gram44.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram42_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram44_run (by decide +kernel)

def box36647_12_gram42 : Tree 11 := .split 6 0x72547495a465426595649541 4 6 (-162524551325044) box36647_12_gram43 box36647_12_gram44
private theorem box36647_12_gram42_checked : box36647_12_gram42.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram41_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram42_run box36647_12_gram42_left_eq box36647_12_gram42_right_eq box36647_12_gram43_checked box36647_12_gram44_checked

private def box36647_12_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram41_right.bind (run row36647Orientation.signs 8 0x749676547692749676547254749676547496765474967654769292547495a465426595644251))).map Grid.toRows)
private def box36647_12_gram45_run0 : Option (Grid 11) := box36647_12_gram45_run0Rows.map Grid.ofRows
private theorem box36647_12_gram45_run0_eq : (box36647_12_gram41_right.bind (run row36647Orientation.signs 8 0x749676547692749676547254749676547496765474967654769292547495a465426595644251)) = box36647_12_gram45_run0 := by decide +kernel

private def box36647_12_gram45_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram45_run0.bind (run row36647Orientation.signs 8 0x74967654769274967654725474967654749676547496))).map Grid.toRows)
private def box36647_12_gram45_run8 : Option (Grid 11) := box36647_12_gram45_run8Rows.map Grid.ofRows
private theorem box36647_12_gram45_run8_eq : (box36647_12_gram45_run0.bind (run row36647Orientation.signs 8 0x74967654769274967654725474967654749676547496)) = box36647_12_gram45_run8 := by decide +kernel

private def box36647_12_gram45_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram45_run8.bind (run row36647Orientation.signs 3 0x749676547692))).map Grid.toRows)
private def box36647_12_gram45_run16 : Option (Grid 11) := box36647_12_gram45_run16Rows.map Grid.ofRows
private theorem box36647_12_gram45_run16_eq : (box36647_12_gram45_run8.bind (run row36647Orientation.signs 3 0x749676547692)) = box36647_12_gram45_run16 := by decide +kernel

private theorem box36647_12_gram45_run : box36647_12_gram41_right.bind (run row36647Orientation.signs 19 0x749676547692749676547254749676547496765474967654769292547495a465426595644251) = box36647_12_gram45_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x749676547692749676547254749676547496765474967654769292547495a465426595644251 box36647_12_gram45_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x74967654769274967654725474967654749676547496 box36647_12_gram45_run8_eq (box36647_12_gram45_run16_eq))

private def box36647_12_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram45_run16 0 0 4 6 (-162524551325044) false).map Grid.toRows)
private def box36647_12_gram45_left : Option (Grid 11) := box36647_12_gram45_leftRows.map Grid.ofRows
private theorem box36647_12_gram45_left_eq : splitChild? row36647Orientation.signs box36647_12_gram45_run16 0 0 4 6 (-162524551325044) false = box36647_12_gram45_left := by decide +kernel

private def box36647_12_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram45_run16 0 0 4 6 (-162524551325044) true).map Grid.toRows)
private def box36647_12_gram45_right : Option (Grid 11) := box36647_12_gram45_rightRows.map Grid.ofRows
private theorem box36647_12_gram45_right_eq : splitChild? row36647Orientation.signs box36647_12_gram45_run16 0 0 4 6 (-162524551325044) true = box36647_12_gram45_right := by decide +kernel

private def box36647_12_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram45_left.bind (run row36647Orientation.signs 8 0x65949574745171207254715470838072874270838273807374928092874282a982a5986472547492904186a4a9648564925472549154405150217495a46542652165869461949564))).map Grid.toRows)
private def box36647_12_gram46_run0 : Option (Grid 11) := box36647_12_gram46_run0Rows.map Grid.ofRows
private theorem box36647_12_gram46_run0_eq : (box36647_12_gram45_left.bind (run row36647Orientation.signs 8 0x65949574745171207254715470838072874270838273807374928092874282a982a5986472547492904186a4a9648564925472549154405150217495a46542652165869461949564)) = box36647_12_gram46_run0 := by decide +kernel

private def box36647_12_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram46_run0.bind (run row36647Orientation.signs 8 0x65949574745171207254715470838072874270838273807374928092874282a982a5986472547492904186a4a96485649254725491544051))).map Grid.toRows)
private def box36647_12_gram46_run8 : Option (Grid 11) := box36647_12_gram46_run8Rows.map Grid.ofRows
private theorem box36647_12_gram46_run8_eq : (box36647_12_gram46_run0.bind (run row36647Orientation.signs 8 0x65949574745171207254715470838072874270838273807374928092874282a982a5986472547492904186a4a96485649254725491544051)) = box36647_12_gram46_run8 := by decide +kernel

private def box36647_12_gram46_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram46_run8.bind (run row36647Orientation.signs 8 0x65949574745171207254715470838072874270838273807374928092874282a982a5986472547492))).map Grid.toRows)
private def box36647_12_gram46_run16 : Option (Grid 11) := box36647_12_gram46_run16Rows.map Grid.ofRows
private theorem box36647_12_gram46_run16_eq : (box36647_12_gram46_run8.bind (run row36647Orientation.signs 8 0x65949574745171207254715470838072874270838273807374928092874282a982a5986472547492)) = box36647_12_gram46_run16 := by decide +kernel

private def box36647_12_gram46_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram46_run16.bind (run row36647Orientation.signs 8 0x659495747451712072547154708380728742708382738073))).map Grid.toRows)
private def box36647_12_gram46_run24 : Option (Grid 11) := box36647_12_gram46_run24Rows.map Grid.ofRows
private theorem box36647_12_gram46_run24_eq : (box36647_12_gram46_run16.bind (run row36647Orientation.signs 8 0x659495747451712072547154708380728742708382738073)) = box36647_12_gram46_run24 := by decide +kernel

private def box36647_12_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram46_run24.bind (run row36647Orientation.signs 4 0x6594957474517120))).map Grid.toRows)
private def box36647_12_gram46_run32 : Option (Grid 11) := box36647_12_gram46_run32Rows.map Grid.ofRows
private theorem box36647_12_gram46_run32_eq : (box36647_12_gram46_run24.bind (run row36647Orientation.signs 4 0x6594957474517120)) = box36647_12_gram46_run32 := by decide +kernel

private theorem box36647_12_gram46_run : box36647_12_gram45_left.bind (run row36647Orientation.signs 36 0x65949574745171207254715470838072874270838273807374928092874282a982a5986472547492904186a4a9648564925472549154405150217495a46542652165869461949564) = box36647_12_gram46_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x65949574745171207254715470838072874270838273807374928092874282a982a5986472547492904186a4a9648564925472549154405150217495a46542652165869461949564 box36647_12_gram46_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x65949574745171207254715470838072874270838273807374928092874282a982a5986472547492904186a4a96485649254725491544051 box36647_12_gram46_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x65949574745171207254715470838072874270838273807374928092874282a982a5986472547492 box36647_12_gram46_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x659495747451712072547154708380728742708382738073 box36647_12_gram46_run24_eq (box36647_12_gram46_run32_eq))))

def box36647_12_gram46 : Tree 11 := .close 36 0x65949574745171207254715470838072874270838273807374928092874282a982a5986472547492904186a4a9648564925472549154405150217495a46542652165869461949564
private theorem box36647_12_gram46_checked : box36647_12_gram46.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram45_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram46_run (by decide +kernel)

private def box36647_12_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram45_right.bind (run row36647Orientation.signs 8 0x6497749676947654749274517120725471547083749280929072874282a97496986476547254708382737692749280928742904182a9749686a4a96498647654925472549154769240515021749682a5a4654265216586a461949564856476547254))).map Grid.toRows)
private def box36647_12_gram47_run0 : Option (Grid 11) := box36647_12_gram47_run0Rows.map Grid.ofRows
private theorem box36647_12_gram47_run0_eq : (box36647_12_gram45_right.bind (run row36647Orientation.signs 8 0x6497749676947654749274517120725471547083749280929072874282a97496986476547254708382737692749280928742904182a9749686a4a96498647654925472549154769240515021749682a5a4654265216586a461949564856476547254)) = box36647_12_gram47_run0 := by decide +kernel

private def box36647_12_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram47_run0.bind (run row36647Orientation.signs 8 0x6497749676947654749274517120725471547083749280929072874282a97496986476547254708382737692749280928742904182a9749686a4a96498647654925472549154769240515021749682a5a465))).map Grid.toRows)
private def box36647_12_gram47_run8 : Option (Grid 11) := box36647_12_gram47_run8Rows.map Grid.ofRows
private theorem box36647_12_gram47_run8_eq : (box36647_12_gram47_run0.bind (run row36647Orientation.signs 8 0x6497749676947654749274517120725471547083749280929072874282a97496986476547254708382737692749280928742904182a9749686a4a96498647654925472549154769240515021749682a5a465)) = box36647_12_gram47_run8 := by decide +kernel

private def box36647_12_gram47_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram47_run8.bind (run row36647Orientation.signs 8 0x6497749676947654749274517120725471547083749280929072874282a97496986476547254708382737692749280928742904182a9749686a4a964986476549254))).map Grid.toRows)
private def box36647_12_gram47_run16 : Option (Grid 11) := box36647_12_gram47_run16Rows.map Grid.ofRows
private theorem box36647_12_gram47_run16_eq : (box36647_12_gram47_run8.bind (run row36647Orientation.signs 8 0x6497749676947654749274517120725471547083749280929072874282a97496986476547254708382737692749280928742904182a9749686a4a964986476549254)) = box36647_12_gram47_run16 := by decide +kernel

private def box36647_12_gram47_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram47_run16.bind (run row36647Orientation.signs 8 0x6497749676947654749274517120725471547083749280929072874282a97496986476547254708382737692749280928742))).map Grid.toRows)
private def box36647_12_gram47_run24 : Option (Grid 11) := box36647_12_gram47_run24Rows.map Grid.ofRows
private theorem box36647_12_gram47_run24_eq : (box36647_12_gram47_run16.bind (run row36647Orientation.signs 8 0x6497749676947654749274517120725471547083749280929072874282a97496986476547254708382737692749280928742)) = box36647_12_gram47_run24 := by decide +kernel

private def box36647_12_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram47_run24.bind (run row36647Orientation.signs 8 0x6497749676947654749274517120725471547083749280929072874282a974969864))).map Grid.toRows)
private def box36647_12_gram47_run32 : Option (Grid 11) := box36647_12_gram47_run32Rows.map Grid.ofRows
private theorem box36647_12_gram47_run32_eq : (box36647_12_gram47_run24.bind (run row36647Orientation.signs 8 0x6497749676947654749274517120725471547083749280929072874282a974969864)) = box36647_12_gram47_run32 := by decide +kernel

private def box36647_12_gram47_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram47_run32.bind (run row36647Orientation.signs 8 0x649774967694765474927451712072547154))).map Grid.toRows)
private def box36647_12_gram47_run40 : Option (Grid 11) := box36647_12_gram47_run40Rows.map Grid.ofRows
private theorem box36647_12_gram47_run40_eq : (box36647_12_gram47_run32.bind (run row36647Orientation.signs 8 0x649774967694765474927451712072547154)) = box36647_12_gram47_run40 := by decide +kernel

private def box36647_12_gram47_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram47_run40.bind (run row36647Orientation.signs 1 0x6497))).map Grid.toRows)
private def box36647_12_gram47_run48 : Option (Grid 11) := box36647_12_gram47_run48Rows.map Grid.ofRows
private theorem box36647_12_gram47_run48_eq : (box36647_12_gram47_run40.bind (run row36647Orientation.signs 1 0x6497)) = box36647_12_gram47_run48 := by decide +kernel

private theorem box36647_12_gram47_run : box36647_12_gram45_right.bind (run row36647Orientation.signs 49 0x6497749676947654749274517120725471547083749280929072874282a97496986476547254708382737692749280928742904182a9749686a4a96498647654925472549154769240515021749682a5a4654265216586a461949564856476547254) = box36647_12_gram47_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x6497749676947654749274517120725471547083749280929072874282a97496986476547254708382737692749280928742904182a9749686a4a96498647654925472549154769240515021749682a5a4654265216586a461949564856476547254 box36647_12_gram47_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x6497749676947654749274517120725471547083749280929072874282a97496986476547254708382737692749280928742904182a9749686a4a96498647654925472549154769240515021749682a5a465 box36647_12_gram47_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x6497749676947654749274517120725471547083749280929072874282a97496986476547254708382737692749280928742904182a9749686a4a964986476549254 box36647_12_gram47_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x6497749676947654749274517120725471547083749280929072874282a97496986476547254708382737692749280928742 box36647_12_gram47_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x6497749676947654749274517120725471547083749280929072874282a974969864 box36647_12_gram47_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x649774967694765474927451712072547154 box36647_12_gram47_run40_eq (box36647_12_gram47_run48_eq))))))

def box36647_12_gram47 : Tree 11 := .close 49 0x6497749676947654749274517120725471547083749280929072874282a97496986476547254708382737692749280928742904182a9749686a4a96498647654925472549154769240515021749682a5a4654265216586a461949564856476547254
private theorem box36647_12_gram47_checked : box36647_12_gram47.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram45_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram47_run (by decide +kernel)

def box36647_12_gram45 : Tree 11 := .split 19 0x749676547692749676547254749676547496765474967654769292547495a465426595644251 4 6 (-162524551325044) box36647_12_gram46 box36647_12_gram47
private theorem box36647_12_gram45_checked : box36647_12_gram45.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram41_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram45_run box36647_12_gram45_left_eq box36647_12_gram45_right_eq box36647_12_gram46_checked box36647_12_gram47_checked

def box36647_12_gram41 : Tree 11 := .split 1 0xa265 4 5 (13398837472052) box36647_12_gram42 box36647_12_gram45
private theorem box36647_12_gram41_checked : box36647_12_gram41.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram40_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram41_run box36647_12_gram41_left_eq box36647_12_gram41_right_eq box36647_12_gram42_checked box36647_12_gram45_checked

private def box36647_12_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram40_right.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_12_gram48_run0 : Option (Grid 11) := box36647_12_gram48_run0Rows.map Grid.ofRows
private theorem box36647_12_gram48_run0_eq : (box36647_12_gram40_right.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_12_gram48_run0 := by decide +kernel

private theorem box36647_12_gram48_run : box36647_12_gram40_right.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_12_gram48_run0 :=
  box36647_12_gram48_run0_eq

private def box36647_12_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram48_run0 0 0 4 5 (13398837472052) false).map Grid.toRows)
private def box36647_12_gram48_left : Option (Grid 11) := box36647_12_gram48_leftRows.map Grid.ofRows
private theorem box36647_12_gram48_left_eq : splitChild? row36647Orientation.signs box36647_12_gram48_run0 0 0 4 5 (13398837472052) false = box36647_12_gram48_left := by decide +kernel

private def box36647_12_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram48_run0 0 0 4 5 (13398837472052) true).map Grid.toRows)
private def box36647_12_gram48_right : Option (Grid 11) := box36647_12_gram48_rightRows.map Grid.ofRows
private theorem box36647_12_gram48_right_eq : splitChild? row36647Orientation.signs box36647_12_gram48_run0 0 0 4 5 (13398837472052) true = box36647_12_gram48_right := by decide +kernel

private def box36647_12_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram48_left.bind (run row36647Orientation.signs 3 0xa46595415041))).map Grid.toRows)
private def box36647_12_gram49_run0 : Option (Grid 11) := box36647_12_gram49_run0Rows.map Grid.ofRows
private theorem box36647_12_gram49_run0_eq : (box36647_12_gram48_left.bind (run row36647Orientation.signs 3 0xa46595415041)) = box36647_12_gram49_run0 := by decide +kernel

private theorem box36647_12_gram49_run : box36647_12_gram48_left.bind (run row36647Orientation.signs 3 0xa46595415041) = box36647_12_gram49_run0 :=
  box36647_12_gram49_run0_eq

private def box36647_12_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram49_run0 0 0 4 6 (-162524551325044) false).map Grid.toRows)
private def box36647_12_gram49_left : Option (Grid 11) := box36647_12_gram49_leftRows.map Grid.ofRows
private theorem box36647_12_gram49_left_eq : splitChild? row36647Orientation.signs box36647_12_gram49_run0 0 0 4 6 (-162524551325044) false = box36647_12_gram49_left := by decide +kernel

private def box36647_12_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram49_run0 0 0 4 6 (-162524551325044) true).map Grid.toRows)
private def box36647_12_gram49_right : Option (Grid 11) := box36647_12_gram49_rightRows.map Grid.ofRows
private theorem box36647_12_gram49_right_eq : splitChild? row36647Orientation.signs box36647_12_gram49_run0 0 0 4 6 (-162524551325044) true = box36647_12_gram49_right := by decide +kernel

private def box36647_12_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram49_left.bind (run row36647Orientation.signs 8 0x907570838073506287429051605180a9a098509770838273807380929072a05287425097708382738092874282a9986482738742904182a982a586a4a96498648564925472549154405150217495a4654265216586a4869461949564))).map Grid.toRows)
private def box36647_12_gram50_run0 : Option (Grid 11) := box36647_12_gram50_run0Rows.map Grid.ofRows
private theorem box36647_12_gram50_run0_eq : (box36647_12_gram49_left.bind (run row36647Orientation.signs 8 0x907570838073506287429051605180a9a098509770838273807380929072a05287425097708382738092874282a9986482738742904182a982a586a4a96498648564925472549154405150217495a4654265216586a4869461949564)) = box36647_12_gram50_run0 := by decide +kernel

private def box36647_12_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram50_run0.bind (run row36647Orientation.signs 8 0x907570838073506287429051605180a9a098509770838273807380929072a05287425097708382738092874282a9986482738742904182a982a586a4a9649864856492547254915440515021))).map Grid.toRows)
private def box36647_12_gram50_run8 : Option (Grid 11) := box36647_12_gram50_run8Rows.map Grid.ofRows
private theorem box36647_12_gram50_run8_eq : (box36647_12_gram50_run0.bind (run row36647Orientation.signs 8 0x907570838073506287429051605180a9a098509770838273807380929072a05287425097708382738092874282a9986482738742904182a982a586a4a9649864856492547254915440515021)) = box36647_12_gram50_run8 := by decide +kernel

private def box36647_12_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram50_run8.bind (run row36647Orientation.signs 8 0x907570838073506287429051605180a9a098509770838273807380929072a05287425097708382738092874282a9986482738742904182a982a586a4))).map Grid.toRows)
private def box36647_12_gram50_run16 : Option (Grid 11) := box36647_12_gram50_run16Rows.map Grid.ofRows
private theorem box36647_12_gram50_run16_eq : (box36647_12_gram50_run8.bind (run row36647Orientation.signs 8 0x907570838073506287429051605180a9a098509770838273807380929072a05287425097708382738092874282a9986482738742904182a982a586a4)) = box36647_12_gram50_run16 := by decide +kernel

private def box36647_12_gram50_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram50_run16.bind (run row36647Orientation.signs 8 0x907570838073506287429051605180a9a098509770838273807380929072a052874250977083827380928742))).map Grid.toRows)
private def box36647_12_gram50_run24 : Option (Grid 11) := box36647_12_gram50_run24Rows.map Grid.ofRows
private theorem box36647_12_gram50_run24_eq : (box36647_12_gram50_run16.bind (run row36647Orientation.signs 8 0x907570838073506287429051605180a9a098509770838273807380929072a052874250977083827380928742)) = box36647_12_gram50_run24 := by decide +kernel

private def box36647_12_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram50_run24.bind (run row36647Orientation.signs 8 0x907570838073506287429051605180a9a09850977083827380738092))).map Grid.toRows)
private def box36647_12_gram50_run32 : Option (Grid 11) := box36647_12_gram50_run32Rows.map Grid.ofRows
private theorem box36647_12_gram50_run32_eq : (box36647_12_gram50_run24.bind (run row36647Orientation.signs 8 0x907570838073506287429051605180a9a09850977083827380738092)) = box36647_12_gram50_run32 := by decide +kernel

private def box36647_12_gram50_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram50_run32.bind (run row36647Orientation.signs 6 0x907570838073506287429051))).map Grid.toRows)
private def box36647_12_gram50_run40 : Option (Grid 11) := box36647_12_gram50_run40Rows.map Grid.ofRows
private theorem box36647_12_gram50_run40_eq : (box36647_12_gram50_run32.bind (run row36647Orientation.signs 6 0x907570838073506287429051)) = box36647_12_gram50_run40 := by decide +kernel

private theorem box36647_12_gram50_run : box36647_12_gram49_left.bind (run row36647Orientation.signs 46 0x907570838073506287429051605180a9a098509770838273807380929072a05287425097708382738092874282a9986482738742904182a982a586a4a96498648564925472549154405150217495a4654265216586a4869461949564) = box36647_12_gram50_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x907570838073506287429051605180a9a098509770838273807380929072a05287425097708382738092874282a9986482738742904182a982a586a4a96498648564925472549154405150217495a4654265216586a4869461949564 box36647_12_gram50_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x907570838073506287429051605180a9a098509770838273807380929072a05287425097708382738092874282a9986482738742904182a982a586a4a9649864856492547254915440515021 box36647_12_gram50_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x907570838073506287429051605180a9a098509770838273807380929072a05287425097708382738092874282a9986482738742904182a982a586a4 box36647_12_gram50_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x907570838073506287429051605180a9a098509770838273807380929072a052874250977083827380928742 box36647_12_gram50_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x907570838073506287429051605180a9a09850977083827380738092 box36647_12_gram50_run32_eq (box36647_12_gram50_run40_eq)))))

def box36647_12_gram50 : Tree 11 := .close 46 0x907570838073506287429051605180a9a098509770838273807380929072a05287425097708382738092874282a9986482738742904182a982a586a4a96498648564925472549154405150217495a4654265216586a4869461949564
private theorem box36647_12_gram50_checked : box36647_12_gram50.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram49_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram50_run (by decide +kernel)

private def box36647_12_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram49_right.bind (run row36647Orientation.signs 8 0x10757165708380737062506260517690712080a9a098509790757083807380925062a0526052874260518290509770838092907287427654725470838273809290728742327082a9749598647083827380928742806195419041327082a986a48194a9649864925472549154705460524051502182a57495a4654265216586a4619495648564))).map Grid.toRows)
private def box36647_12_gram51_run0 : Option (Grid 11) := box36647_12_gram51_run0Rows.map Grid.ofRows
private theorem box36647_12_gram51_run0_eq : (box36647_12_gram49_right.bind (run row36647Orientation.signs 8 0x10757165708380737062506260517690712080a9a098509790757083807380925062a0526052874260518290509770838092907287427654725470838273809290728742327082a9749598647083827380928742806195419041327082a986a48194a9649864925472549154705460524051502182a57495a4654265216586a4619495648564)) = box36647_12_gram51_run0 := by decide +kernel

private def box36647_12_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram51_run0.bind (run row36647Orientation.signs 8 0x10757165708380737062506260517690712080a9a098509790757083807380925062a0526052874260518290509770838092907287427654725470838273809290728742327082a9749598647083827380928742806195419041327082a986a48194a9649864925472549154705460524051502182a5))).map Grid.toRows)
private def box36647_12_gram51_run8 : Option (Grid 11) := box36647_12_gram51_run8Rows.map Grid.ofRows
private theorem box36647_12_gram51_run8_eq : (box36647_12_gram51_run0.bind (run row36647Orientation.signs 8 0x10757165708380737062506260517690712080a9a098509790757083807380925062a0526052874260518290509770838092907287427654725470838273809290728742327082a9749598647083827380928742806195419041327082a986a48194a9649864925472549154705460524051502182a5)) = box36647_12_gram51_run8 := by decide +kernel

private def box36647_12_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram51_run8.bind (run row36647Orientation.signs 8 0x10757165708380737062506260517690712080a9a098509790757083807380925062a0526052874260518290509770838092907287427654725470838273809290728742327082a9749598647083827380928742806195419041327082a986a48194a9649864))).map Grid.toRows)
private def box36647_12_gram51_run16 : Option (Grid 11) := box36647_12_gram51_run16Rows.map Grid.ofRows
private theorem box36647_12_gram51_run16_eq : (box36647_12_gram51_run8.bind (run row36647Orientation.signs 8 0x10757165708380737062506260517690712080a9a098509790757083807380925062a0526052874260518290509770838092907287427654725470838273809290728742327082a9749598647083827380928742806195419041327082a986a48194a9649864)) = box36647_12_gram51_run16 := by decide +kernel

private def box36647_12_gram51_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram51_run16.bind (run row36647Orientation.signs 8 0x10757165708380737062506260517690712080a9a098509790757083807380925062a0526052874260518290509770838092907287427654725470838273809290728742327082a97495986470838273809287428061))).map Grid.toRows)
private def box36647_12_gram51_run24 : Option (Grid 11) := box36647_12_gram51_run24Rows.map Grid.ofRows
private theorem box36647_12_gram51_run24_eq : (box36647_12_gram51_run16.bind (run row36647Orientation.signs 8 0x10757165708380737062506260517690712080a9a098509790757083807380925062a0526052874260518290509770838092907287427654725470838273809290728742327082a97495986470838273809287428061)) = box36647_12_gram51_run24 := by decide +kernel

private def box36647_12_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram51_run24.bind (run row36647Orientation.signs 8 0x10757165708380737062506260517690712080a9a098509790757083807380925062a05260528742605182905097708380929072874276547254708382738092907287423270))).map Grid.toRows)
private def box36647_12_gram51_run32 : Option (Grid 11) := box36647_12_gram51_run32Rows.map Grid.ofRows
private theorem box36647_12_gram51_run32_eq : (box36647_12_gram51_run24.bind (run row36647Orientation.signs 8 0x10757165708380737062506260517690712080a9a098509790757083807380925062a05260528742605182905097708380929072874276547254708382738092907287423270)) = box36647_12_gram51_run32 := by decide +kernel

private def box36647_12_gram51_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram51_run32.bind (run row36647Orientation.signs 8 0x10757165708380737062506260517690712080a9a098509790757083807380925062a052605287426051829050977083809290728742))).map Grid.toRows)
private def box36647_12_gram51_run40 : Option (Grid 11) := box36647_12_gram51_run40Rows.map Grid.ofRows
private theorem box36647_12_gram51_run40_eq : (box36647_12_gram51_run32.bind (run row36647Orientation.signs 8 0x10757165708380737062506260517690712080a9a098509790757083807380925062a052605287426051829050977083809290728742)) = box36647_12_gram51_run40 := by decide +kernel

private def box36647_12_gram51_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram51_run40.bind (run row36647Orientation.signs 8 0x10757165708380737062506260517690712080a9a098509790757083807380925062a0526052))).map Grid.toRows)
private def box36647_12_gram51_run48 : Option (Grid 11) := box36647_12_gram51_run48Rows.map Grid.ofRows
private theorem box36647_12_gram51_run48_eq : (box36647_12_gram51_run40.bind (run row36647Orientation.signs 8 0x10757165708380737062506260517690712080a9a098509790757083807380925062a0526052)) = box36647_12_gram51_run48 := by decide +kernel

private def box36647_12_gram51_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram51_run48.bind (run row36647Orientation.signs 8 0x10757165708380737062506260517690712080a9a098))).map Grid.toRows)
private def box36647_12_gram51_run56 : Option (Grid 11) := box36647_12_gram51_run56Rows.map Grid.ofRows
private theorem box36647_12_gram51_run56_eq : (box36647_12_gram51_run48.bind (run row36647Orientation.signs 8 0x10757165708380737062506260517690712080a9a098)) = box36647_12_gram51_run56 := by decide +kernel

private def box36647_12_gram51_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram51_run56.bind (run row36647Orientation.signs 3 0x107571657083))).map Grid.toRows)
private def box36647_12_gram51_run64 : Option (Grid 11) := box36647_12_gram51_run64Rows.map Grid.ofRows
private theorem box36647_12_gram51_run64_eq : (box36647_12_gram51_run56.bind (run row36647Orientation.signs 3 0x107571657083)) = box36647_12_gram51_run64 := by decide +kernel

private theorem box36647_12_gram51_run : box36647_12_gram49_right.bind (run row36647Orientation.signs 67 0x10757165708380737062506260517690712080a9a098509790757083807380925062a0526052874260518290509770838092907287427654725470838273809290728742327082a9749598647083827380928742806195419041327082a986a48194a9649864925472549154705460524051502182a57495a4654265216586a4619495648564) = box36647_12_gram51_run64 :=
  run_from_eq row36647Orientation.signs 8 59 0x10757165708380737062506260517690712080a9a098509790757083807380925062a0526052874260518290509770838092907287427654725470838273809290728742327082a9749598647083827380928742806195419041327082a986a48194a9649864925472549154705460524051502182a57495a4654265216586a4619495648564 box36647_12_gram51_run0_eq (run_from_eq row36647Orientation.signs 8 51 0x10757165708380737062506260517690712080a9a098509790757083807380925062a0526052874260518290509770838092907287427654725470838273809290728742327082a9749598647083827380928742806195419041327082a986a48194a9649864925472549154705460524051502182a5 box36647_12_gram51_run8_eq (run_from_eq row36647Orientation.signs 8 43 0x10757165708380737062506260517690712080a9a098509790757083807380925062a0526052874260518290509770838092907287427654725470838273809290728742327082a9749598647083827380928742806195419041327082a986a48194a9649864 box36647_12_gram51_run16_eq (run_from_eq row36647Orientation.signs 8 35 0x10757165708380737062506260517690712080a9a098509790757083807380925062a0526052874260518290509770838092907287427654725470838273809290728742327082a97495986470838273809287428061 box36647_12_gram51_run24_eq (run_from_eq row36647Orientation.signs 8 27 0x10757165708380737062506260517690712080a9a098509790757083807380925062a05260528742605182905097708380929072874276547254708382738092907287423270 box36647_12_gram51_run32_eq (run_from_eq row36647Orientation.signs 8 19 0x10757165708380737062506260517690712080a9a098509790757083807380925062a052605287426051829050977083809290728742 box36647_12_gram51_run40_eq (run_from_eq row36647Orientation.signs 8 11 0x10757165708380737062506260517690712080a9a098509790757083807380925062a0526052 box36647_12_gram51_run48_eq (run_from_eq row36647Orientation.signs 8 3 0x10757165708380737062506260517690712080a9a098 box36647_12_gram51_run56_eq (box36647_12_gram51_run64_eq))))))))

def box36647_12_gram51 : Tree 11 := .close 67 0x10757165708380737062506260517690712080a9a098509790757083807380925062a0526052874260518290509770838092907287427654725470838273809290728742327082a9749598647083827380928742806195419041327082a986a48194a9649864925472549154705460524051502182a57495a4654265216586a4619495648564
private theorem box36647_12_gram51_checked : box36647_12_gram51.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram49_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram51_run (by decide +kernel)

def box36647_12_gram49 : Tree 11 := .split 3 0xa46595415041 4 6 (-162524551325044) box36647_12_gram50 box36647_12_gram51
private theorem box36647_12_gram49_checked : box36647_12_gram49.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram48_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram49_run box36647_12_gram49_left_eq box36647_12_gram49_right_eq box36647_12_gram50_checked box36647_12_gram51_checked

private def box36647_12_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram48_right.bind (run row36647Orientation.signs 2 0x42654251))).map Grid.toRows)
private def box36647_12_gram52_run0 : Option (Grid 11) := box36647_12_gram52_run0Rows.map Grid.ofRows
private theorem box36647_12_gram52_run0_eq : (box36647_12_gram48_right.bind (run row36647Orientation.signs 2 0x42654251)) = box36647_12_gram52_run0 := by decide +kernel

private theorem box36647_12_gram52_run : box36647_12_gram48_right.bind (run row36647Orientation.signs 2 0x42654251) = box36647_12_gram52_run0 :=
  box36647_12_gram52_run0_eq

private def box36647_12_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram52_run0 0 0 4 6 (-162524551325044) false).map Grid.toRows)
private def box36647_12_gram52_left : Option (Grid 11) := box36647_12_gram52_leftRows.map Grid.ofRows
private theorem box36647_12_gram52_left_eq : splitChild? row36647Orientation.signs box36647_12_gram52_run0 0 0 4 6 (-162524551325044) false = box36647_12_gram52_left := by decide +kernel

private def box36647_12_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram52_run0 0 0 4 6 (-162524551325044) true).map Grid.toRows)
private def box36647_12_gram52_right : Option (Grid 11) := box36647_12_gram52_rightRows.map Grid.ofRows
private theorem box36647_12_gram52_right_eq : splitChild? row36647Orientation.signs box36647_12_gram52_run0 0 0 4 6 (-162524551325044) true = box36647_12_gram52_right := by decide +kernel

private def box36647_12_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram52_left.bind (run row36647Orientation.signs 8 0x7254749286a48564925472547495a46586949564))).map Grid.toRows)
private def box36647_12_gram53_run0 : Option (Grid 11) := box36647_12_gram53_run0Rows.map Grid.ofRows
private theorem box36647_12_gram53_run0_eq : (box36647_12_gram52_left.bind (run row36647Orientation.signs 8 0x7254749286a48564925472547495a46586949564)) = box36647_12_gram53_run0 := by decide +kernel

private def box36647_12_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram53_run0.bind (run row36647Orientation.signs 2 0x72547492))).map Grid.toRows)
private def box36647_12_gram53_run8 : Option (Grid 11) := box36647_12_gram53_run8Rows.map Grid.ofRows
private theorem box36647_12_gram53_run8_eq : (box36647_12_gram53_run0.bind (run row36647Orientation.signs 2 0x72547492)) = box36647_12_gram53_run8 := by decide +kernel

private theorem box36647_12_gram53_run : box36647_12_gram52_left.bind (run row36647Orientation.signs 10 0x7254749286a48564925472547495a46586949564) = box36647_12_gram53_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x7254749286a48564925472547495a46586949564 box36647_12_gram53_run0_eq (box36647_12_gram53_run8_eq)

private def box36647_12_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram53_run8 0 0 5 6 (87961694398547) false).map Grid.toRows)
private def box36647_12_gram53_left : Option (Grid 11) := box36647_12_gram53_leftRows.map Grid.ofRows
private theorem box36647_12_gram53_left_eq : splitChild? row36647Orientation.signs box36647_12_gram53_run8 0 0 5 6 (87961694398547) false = box36647_12_gram53_left := by decide +kernel

private def box36647_12_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_12_gram53_run8 0 0 5 6 (87961694398547) true).map Grid.toRows)
private def box36647_12_gram53_right : Option (Grid 11) := box36647_12_gram53_rightRows.map Grid.ofRows
private theorem box36647_12_gram53_right_eq : splitChild? row36647Orientation.signs box36647_12_gram53_run8 0 0 5 6 (87961694398547) true = box36647_12_gram53_right := by decide +kernel

private def box36647_12_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram53_left.bind (run row36647Orientation.signs 8 0x521050977083807380928742904182a992a6a984a9649864827387424051502182a57495a465a265426521659564856491647254615474926152))).map Grid.toRows)
private def box36647_12_gram54_run0 : Option (Grid 11) := box36647_12_gram54_run0Rows.map Grid.ofRows
private theorem box36647_12_gram54_run0_eq : (box36647_12_gram53_left.bind (run row36647Orientation.signs 8 0x521050977083807380928742904182a992a6a984a9649864827387424051502182a57495a465a265426521659564856491647254615474926152)) = box36647_12_gram54_run0 := by decide +kernel

private def box36647_12_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram54_run0.bind (run row36647Orientation.signs 8 0x521050977083807380928742904182a992a6a984a9649864827387424051502182a57495a465a2654265))).map Grid.toRows)
private def box36647_12_gram54_run8 : Option (Grid 11) := box36647_12_gram54_run8Rows.map Grid.ofRows
private theorem box36647_12_gram54_run8_eq : (box36647_12_gram54_run0.bind (run row36647Orientation.signs 8 0x521050977083807380928742904182a992a6a984a9649864827387424051502182a57495a465a2654265)) = box36647_12_gram54_run8 := by decide +kernel

private def box36647_12_gram54_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram54_run8.bind (run row36647Orientation.signs 8 0x521050977083807380928742904182a992a6a984a96498648273))).map Grid.toRows)
private def box36647_12_gram54_run16 : Option (Grid 11) := box36647_12_gram54_run16Rows.map Grid.ofRows
private theorem box36647_12_gram54_run16_eq : (box36647_12_gram54_run8.bind (run row36647Orientation.signs 8 0x521050977083807380928742904182a992a6a984a96498648273)) = box36647_12_gram54_run16 := by decide +kernel

private def box36647_12_gram54_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram54_run16.bind (run row36647Orientation.signs 5 0x52105097708380738092))).map Grid.toRows)
private def box36647_12_gram54_run24 : Option (Grid 11) := box36647_12_gram54_run24Rows.map Grid.ofRows
private theorem box36647_12_gram54_run24_eq : (box36647_12_gram54_run16.bind (run row36647Orientation.signs 5 0x52105097708380738092)) = box36647_12_gram54_run24 := by decide +kernel

private theorem box36647_12_gram54_run : box36647_12_gram53_left.bind (run row36647Orientation.signs 29 0x521050977083807380928742904182a992a6a984a9649864827387424051502182a57495a465a265426521659564856491647254615474926152) = box36647_12_gram54_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x521050977083807380928742904182a992a6a984a9649864827387424051502182a57495a465a265426521659564856491647254615474926152 box36647_12_gram54_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x521050977083807380928742904182a992a6a984a9649864827387424051502182a57495a465a2654265 box36647_12_gram54_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x521050977083807380928742904182a992a6a984a96498648273 box36647_12_gram54_run16_eq (box36647_12_gram54_run24_eq)))

def box36647_12_gram54 : Tree 11 := .close 29 0x521050977083807380928742904182a992a6a984a9649864827387424051502182a57495a465a265426521659564856491647254615474926152
private theorem box36647_12_gram54_checked : box36647_12_gram54.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram53_left = true :=
  Tree.checkToFrom_close_eq box36647_12_gram54_run (by decide +kernel)

private def box36647_12_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram53_right.bind (run row36647Orientation.signs 8 0x723121702150712031205097327472547154708380737492809243828742904182a943a892a6a984a96498647254827387424051502182a682a57495a465a26542652165956491647254615474926152))).map Grid.toRows)
private def box36647_12_gram55_run0 : Option (Grid 11) := box36647_12_gram55_run0Rows.map Grid.ofRows
private theorem box36647_12_gram55_run0_eq : (box36647_12_gram53_right.bind (run row36647Orientation.signs 8 0x723121702150712031205097327472547154708380737492809243828742904182a943a892a6a984a96498647254827387424051502182a682a57495a465a26542652165956491647254615474926152)) = box36647_12_gram55_run0 := by decide +kernel

private def box36647_12_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram55_run0.bind (run row36647Orientation.signs 8 0x723121702150712031205097327472547154708380737492809243828742904182a943a892a6a984a96498647254827387424051502182a682a57495a465a265))).map Grid.toRows)
private def box36647_12_gram55_run8 : Option (Grid 11) := box36647_12_gram55_run8Rows.map Grid.ofRows
private theorem box36647_12_gram55_run8_eq : (box36647_12_gram55_run0.bind (run row36647Orientation.signs 8 0x723121702150712031205097327472547154708380737492809243828742904182a943a892a6a984a96498647254827387424051502182a682a57495a465a265)) = box36647_12_gram55_run8 := by decide +kernel

private def box36647_12_gram55_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram55_run8.bind (run row36647Orientation.signs 8 0x723121702150712031205097327472547154708380737492809243828742904182a943a892a6a984a964986472548273))).map Grid.toRows)
private def box36647_12_gram55_run16 : Option (Grid 11) := box36647_12_gram55_run16Rows.map Grid.ofRows
private theorem box36647_12_gram55_run16_eq : (box36647_12_gram55_run8.bind (run row36647Orientation.signs 8 0x723121702150712031205097327472547154708380737492809243828742904182a943a892a6a984a964986472548273)) = box36647_12_gram55_run16 := by decide +kernel

private def box36647_12_gram55_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram55_run16.bind (run row36647Orientation.signs 8 0x7231217021507120312050973274725471547083807374928092438287429041))).map Grid.toRows)
private def box36647_12_gram55_run24 : Option (Grid 11) := box36647_12_gram55_run24Rows.map Grid.ofRows
private theorem box36647_12_gram55_run24_eq : (box36647_12_gram55_run16.bind (run row36647Orientation.signs 8 0x7231217021507120312050973274725471547083807374928092438287429041)) = box36647_12_gram55_run24 := by decide +kernel

private def box36647_12_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram55_run24.bind (run row36647Orientation.signs 8 0x72312170215071203120509732747254))).map Grid.toRows)
private def box36647_12_gram55_run32 : Option (Grid 11) := box36647_12_gram55_run32Rows.map Grid.ofRows
private theorem box36647_12_gram55_run32_eq : (box36647_12_gram55_run24.bind (run row36647Orientation.signs 8 0x72312170215071203120509732747254)) = box36647_12_gram55_run32 := by decide +kernel

private theorem box36647_12_gram55_run : box36647_12_gram53_right.bind (run row36647Orientation.signs 40 0x723121702150712031205097327472547154708380737492809243828742904182a943a892a6a984a96498647254827387424051502182a682a57495a465a26542652165956491647254615474926152) = box36647_12_gram55_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x723121702150712031205097327472547154708380737492809243828742904182a943a892a6a984a96498647254827387424051502182a682a57495a465a26542652165956491647254615474926152 box36647_12_gram55_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x723121702150712031205097327472547154708380737492809243828742904182a943a892a6a984a96498647254827387424051502182a682a57495a465a265 box36647_12_gram55_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x723121702150712031205097327472547154708380737492809243828742904182a943a892a6a984a964986472548273 box36647_12_gram55_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x7231217021507120312050973274725471547083807374928092438287429041 box36647_12_gram55_run24_eq (box36647_12_gram55_run32_eq))))

def box36647_12_gram55 : Tree 11 := .close 40 0x723121702150712031205097327472547154708380737492809243828742904182a943a892a6a984a96498647254827387424051502182a682a57495a465a26542652165956491647254615474926152
private theorem box36647_12_gram55_checked : box36647_12_gram55.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram53_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram55_run (by decide +kernel)

def box36647_12_gram53 : Tree 11 := .split 10 0x7254749286a48564925472547495a46586949564 5 6 (87961694398547) box36647_12_gram54 box36647_12_gram55
private theorem box36647_12_gram53_checked : box36647_12_gram53.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram52_left = true :=
  Tree.checkToFrom_split_eq box36647_12_gram53_run box36647_12_gram53_left_eq box36647_12_gram53_right_eq box36647_12_gram54_checked box36647_12_gram55_checked

private def box36647_12_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram52_right.bind (run row36647Orientation.signs 8 0x407374924382437240727451425170514051502121507120321050977083827380738092874231203284725471548273749243728742904182a9986472548273749287424051502186a4a96492547254215482a57495a46542652165956485649164))).map Grid.toRows)
private def box36647_12_gram56_run0 : Option (Grid 11) := box36647_12_gram56_run0Rows.map Grid.ofRows
private theorem box36647_12_gram56_run0_eq : (box36647_12_gram52_right.bind (run row36647Orientation.signs 8 0x407374924382437240727451425170514051502121507120321050977083827380738092874231203284725471548273749243728742904182a9986472548273749287424051502186a4a96492547254215482a57495a46542652165956485649164)) = box36647_12_gram56_run0 := by decide +kernel

private def box36647_12_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram56_run0.bind (run row36647Orientation.signs 8 0x407374924382437240727451425170514051502121507120321050977083827380738092874231203284725471548273749243728742904182a9986472548273749287424051502186a4a964925472542154))).map Grid.toRows)
private def box36647_12_gram56_run8 : Option (Grid 11) := box36647_12_gram56_run8Rows.map Grid.ofRows
private theorem box36647_12_gram56_run8_eq : (box36647_12_gram56_run0.bind (run row36647Orientation.signs 8 0x407374924382437240727451425170514051502121507120321050977083827380738092874231203284725471548273749243728742904182a9986472548273749287424051502186a4a964925472542154)) = box36647_12_gram56_run8 := by decide +kernel

private def box36647_12_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram56_run8.bind (run row36647Orientation.signs 8 0x407374924382437240727451425170514051502121507120321050977083827380738092874231203284725471548273749243728742904182a99864725482737492))).map Grid.toRows)
private def box36647_12_gram56_run16 : Option (Grid 11) := box36647_12_gram56_run16Rows.map Grid.ofRows
private theorem box36647_12_gram56_run16_eq : (box36647_12_gram56_run8.bind (run row36647Orientation.signs 8 0x407374924382437240727451425170514051502121507120321050977083827380738092874231203284725471548273749243728742904182a99864725482737492)) = box36647_12_gram56_run16 := by decide +kernel

private def box36647_12_gram56_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram56_run16.bind (run row36647Orientation.signs 8 0x4073749243824372407274514251705140515021215071203210509770838273807380928742312032847254715482737492))).map Grid.toRows)
private def box36647_12_gram56_run24 : Option (Grid 11) := box36647_12_gram56_run24Rows.map Grid.ofRows
private theorem box36647_12_gram56_run24_eq : (box36647_12_gram56_run16.bind (run row36647Orientation.signs 8 0x4073749243824372407274514251705140515021215071203210509770838273807380928742312032847254715482737492)) = box36647_12_gram56_run24 := by decide +kernel

private def box36647_12_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram56_run24.bind (run row36647Orientation.signs 8 0x40737492438243724072745142517051405150212150712032105097708382738073))).map Grid.toRows)
private def box36647_12_gram56_run32 : Option (Grid 11) := box36647_12_gram56_run32Rows.map Grid.ofRows
private theorem box36647_12_gram56_run32_eq : (box36647_12_gram56_run24.bind (run row36647Orientation.signs 8 0x40737492438243724072745142517051405150212150712032105097708382738073)) = box36647_12_gram56_run32 := by decide +kernel

private def box36647_12_gram56_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram56_run32.bind (run row36647Orientation.signs 8 0x407374924382437240727451425170514051))).map Grid.toRows)
private def box36647_12_gram56_run40 : Option (Grid 11) := box36647_12_gram56_run40Rows.map Grid.ofRows
private theorem box36647_12_gram56_run40_eq : (box36647_12_gram56_run32.bind (run row36647Orientation.signs 8 0x407374924382437240727451425170514051)) = box36647_12_gram56_run40 := by decide +kernel

private def box36647_12_gram56_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_12_gram56_run40.bind (run row36647Orientation.signs 1 0x4073))).map Grid.toRows)
private def box36647_12_gram56_run48 : Option (Grid 11) := box36647_12_gram56_run48Rows.map Grid.ofRows
private theorem box36647_12_gram56_run48_eq : (box36647_12_gram56_run40.bind (run row36647Orientation.signs 1 0x4073)) = box36647_12_gram56_run48 := by decide +kernel

private theorem box36647_12_gram56_run : box36647_12_gram52_right.bind (run row36647Orientation.signs 49 0x407374924382437240727451425170514051502121507120321050977083827380738092874231203284725471548273749243728742904182a9986472548273749287424051502186a4a96492547254215482a57495a46542652165956485649164) = box36647_12_gram56_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x407374924382437240727451425170514051502121507120321050977083827380738092874231203284725471548273749243728742904182a9986472548273749287424051502186a4a96492547254215482a57495a46542652165956485649164 box36647_12_gram56_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x407374924382437240727451425170514051502121507120321050977083827380738092874231203284725471548273749243728742904182a9986472548273749287424051502186a4a964925472542154 box36647_12_gram56_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x407374924382437240727451425170514051502121507120321050977083827380738092874231203284725471548273749243728742904182a99864725482737492 box36647_12_gram56_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x4073749243824372407274514251705140515021215071203210509770838273807380928742312032847254715482737492 box36647_12_gram56_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x40737492438243724072745142517051405150212150712032105097708382738073 box36647_12_gram56_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x407374924382437240727451425170514051 box36647_12_gram56_run40_eq (box36647_12_gram56_run48_eq))))))

def box36647_12_gram56 : Tree 11 := .close 49 0x407374924382437240727451425170514051502121507120321050977083827380738092874231203284725471548273749243728742904182a9986472548273749287424051502186a4a96492547254215482a57495a46542652165956485649164
private theorem box36647_12_gram56_checked : box36647_12_gram56.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram52_right = true :=
  Tree.checkToFrom_close_eq box36647_12_gram56_run (by decide +kernel)

def box36647_12_gram52 : Tree 11 := .split 2 0x42654251 4 6 (-162524551325044) box36647_12_gram53 box36647_12_gram56
private theorem box36647_12_gram52_checked : box36647_12_gram52.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram48_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram52_run box36647_12_gram52_left_eq box36647_12_gram52_right_eq box36647_12_gram53_checked box36647_12_gram56_checked

def box36647_12_gram48 : Tree 11 := .split 2 0xa2656152 4 5 (13398837472052) box36647_12_gram49 box36647_12_gram52
private theorem box36647_12_gram48_checked : box36647_12_gram48.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram40_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram48_run box36647_12_gram48_left_eq box36647_12_gram48_right_eq box36647_12_gram49_checked box36647_12_gram52_checked

def box36647_12_gram40 : Tree 11 := .split 3 0x42a621a66194 5 6 (75534551577465) box36647_12_gram41 box36647_12_gram48
theorem box36647_12_gram40_checked : box36647_12_gram40.checkToFrom row36647Orientation.signs (fun _ => false) box36647_12_gram24_right = true :=
  Tree.checkToFrom_split_eq box36647_12_gram40_run box36647_12_gram40_left_eq box36647_12_gram40_right_eq box36647_12_gram41_checked box36647_12_gram48_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
