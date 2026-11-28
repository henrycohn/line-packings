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
private def box36647_14_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram148_right.bind (run row36647Orientation.signs 8 0x9154a452425121a6a26542656194956491546152))).map Grid.toRows)
private def box36647_14_gram182_run0 : Option (Grid 11) := box36647_14_gram182_run0Rows.map Grid.ofRows
private theorem box36647_14_gram182_run0_eq : (box36647_14_gram148_right.bind (run row36647Orientation.signs 8 0x9154a452425121a6a26542656194956491546152)) = box36647_14_gram182_run0 := by decide +kernel

private def box36647_14_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram182_run0.bind (run row36647Orientation.signs 2 0x9154a452))).map Grid.toRows)
private def box36647_14_gram182_run8 : Option (Grid 11) := box36647_14_gram182_run8Rows.map Grid.ofRows
private theorem box36647_14_gram182_run8_eq : (box36647_14_gram182_run0.bind (run row36647Orientation.signs 2 0x9154a452)) = box36647_14_gram182_run8 := by decide +kernel

private theorem box36647_14_gram182_run : box36647_14_gram148_right.bind (run row36647Orientation.signs 10 0x9154a452425121a6a26542656194956491546152) = box36647_14_gram182_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x9154a452425121a6a26542656194956491546152 box36647_14_gram182_run0_eq (box36647_14_gram182_run8_eq)

private def box36647_14_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram182_run8 0 0 4 6 (-133506127161096) false).map Grid.toRows)
private def box36647_14_gram182_left : Option (Grid 11) := box36647_14_gram182_leftRows.map Grid.ofRows
private theorem box36647_14_gram182_left_eq : splitChild? row36647Orientation.signs box36647_14_gram182_run8 0 0 4 6 (-133506127161096) false = box36647_14_gram182_left := by decide +kernel

private def box36647_14_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram182_run8 0 0 4 6 (-133506127161096) true).map Grid.toRows)
private def box36647_14_gram182_right : Option (Grid 11) := box36647_14_gram182_rightRows.map Grid.ofRows
private theorem box36647_14_gram182_right_eq : splitChild? row36647Orientation.signs box36647_14_gram182_run8 0 0 4 6 (-133506127161096) true = box36647_14_gram182_right := by decide +kernel

private def box36647_14_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram182_left.bind (run row36647Orientation.signs 8 0x86a4a461819498649164615461526542))).map Grid.toRows)
private def box36647_14_gram183_run0 : Option (Grid 11) := box36647_14_gram183_run0Rows.map Grid.ofRows
private theorem box36647_14_gram183_run0_eq : (box36647_14_gram182_left.bind (run row36647Orientation.signs 8 0x86a4a461819498649164615461526542)) = box36647_14_gram183_run0 := by decide +kernel

private theorem box36647_14_gram183_run : box36647_14_gram182_left.bind (run row36647Orientation.signs 8 0x86a4a461819498649164615461526542) = box36647_14_gram183_run0 :=
  box36647_14_gram183_run0_eq

private def box36647_14_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram183_run0 0 0 5 6 (70243374933299) false).map Grid.toRows)
private def box36647_14_gram183_left : Option (Grid 11) := box36647_14_gram183_leftRows.map Grid.ofRows
private theorem box36647_14_gram183_left_eq : splitChild? row36647Orientation.signs box36647_14_gram183_run0 0 0 5 6 (70243374933299) false = box36647_14_gram183_left := by decide +kernel

private def box36647_14_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram183_run0 0 0 5 6 (70243374933299) true).map Grid.toRows)
private def box36647_14_gram183_right : Option (Grid 11) := box36647_14_gram183_rightRows.map Grid.ofRows
private theorem box36647_14_gram183_right_eq : splitChild? row36647Orientation.signs box36647_14_gram183_run0 0 0 5 6 (70243374933299) true = box36647_14_gram183_right := by decide +kernel

private def box36647_14_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram183_left.bind (run row36647Orientation.signs 8 0x721071547083807374928092907287427254708382738092874282737492874272547492904182a9a96498649264925486a1a4614051502182a5a465a26542652165956485649164816461546152))).map Grid.toRows)
private def box36647_14_gram184_run0 : Option (Grid 11) := box36647_14_gram184_run0Rows.map Grid.ofRows
private theorem box36647_14_gram184_run0_eq : (box36647_14_gram183_left.bind (run row36647Orientation.signs 8 0x721071547083807374928092907287427254708382738092874282737492874272547492904182a9a96498649264925486a1a4614051502182a5a465a26542652165956485649164816461546152)) = box36647_14_gram184_run0 := by decide +kernel

private def box36647_14_gram184_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram184_run0.bind (run row36647Orientation.signs 8 0x721071547083807374928092907287427254708382738092874282737492874272547492904182a9a96498649264925486a1a4614051502182a5a465a265))).map Grid.toRows)
private def box36647_14_gram184_run8 : Option (Grid 11) := box36647_14_gram184_run8Rows.map Grid.ofRows
private theorem box36647_14_gram184_run8_eq : (box36647_14_gram184_run0.bind (run row36647Orientation.signs 8 0x721071547083807374928092907287427254708382738092874282737492874272547492904182a9a96498649264925486a1a4614051502182a5a465a265)) = box36647_14_gram184_run8 := by decide +kernel

private def box36647_14_gram184_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram184_run8.bind (run row36647Orientation.signs 8 0x721071547083807374928092907287427254708382738092874282737492874272547492904182a9a96498649264))).map Grid.toRows)
private def box36647_14_gram184_run16 : Option (Grid 11) := box36647_14_gram184_run16Rows.map Grid.ofRows
private theorem box36647_14_gram184_run16_eq : (box36647_14_gram184_run8.bind (run row36647Orientation.signs 8 0x721071547083807374928092907287427254708382738092874282737492874272547492904182a9a96498649264)) = box36647_14_gram184_run16 := by decide +kernel

private def box36647_14_gram184_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram184_run16.bind (run row36647Orientation.signs 8 0x721071547083807374928092907287427254708382738092874282737492))).map Grid.toRows)
private def box36647_14_gram184_run24 : Option (Grid 11) := box36647_14_gram184_run24Rows.map Grid.ofRows
private theorem box36647_14_gram184_run24_eq : (box36647_14_gram184_run16.bind (run row36647Orientation.signs 8 0x721071547083807374928092907287427254708382738092874282737492)) = box36647_14_gram184_run24 := by decide +kernel

private def box36647_14_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram184_run24.bind (run row36647Orientation.signs 7 0x7210715470838073749280929072))).map Grid.toRows)
private def box36647_14_gram184_run32 : Option (Grid 11) := box36647_14_gram184_run32Rows.map Grid.ofRows
private theorem box36647_14_gram184_run32_eq : (box36647_14_gram184_run24.bind (run row36647Orientation.signs 7 0x7210715470838073749280929072)) = box36647_14_gram184_run32 := by decide +kernel

private theorem box36647_14_gram184_run : box36647_14_gram183_left.bind (run row36647Orientation.signs 39 0x721071547083807374928092907287427254708382738092874282737492874272547492904182a9a96498649264925486a1a4614051502182a5a465a26542652165956485649164816461546152) = box36647_14_gram184_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x721071547083807374928092907287427254708382738092874282737492874272547492904182a9a96498649264925486a1a4614051502182a5a465a26542652165956485649164816461546152 box36647_14_gram184_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x721071547083807374928092907287427254708382738092874282737492874272547492904182a9a96498649264925486a1a4614051502182a5a465a265 box36647_14_gram184_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x721071547083807374928092907287427254708382738092874282737492874272547492904182a9a96498649264 box36647_14_gram184_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x721071547083807374928092907287427254708382738092874282737492 box36647_14_gram184_run24_eq (box36647_14_gram184_run32_eq))))

def box36647_14_gram184 : Tree 11 := .close 39 0x721071547083807374928092907287427254708382738092874282737492874272547492904182a9a96498649264925486a1a4614051502182a5a465a26542652165956485649164816461546152
private theorem box36647_14_gram184_checked : box36647_14_gram184.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram183_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram184_run (by decide +kernel)

private def box36647_14_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram183_right.bind (run row36647Orientation.signs 8 0x705470838073879274928092984290415021402182a982a5a26542652165a96498649264725461547492a452645254619251425140519541654150214265216585649164615454626152))).map Grid.toRows)
private def box36647_14_gram185_run0 : Option (Grid 11) := box36647_14_gram185_run0Rows.map Grid.ofRows
private theorem box36647_14_gram185_run0_eq : (box36647_14_gram183_right.bind (run row36647Orientation.signs 8 0x705470838073879274928092984290415021402182a982a5a26542652165a96498649264725461547492a452645254619251425140519541654150214265216585649164615454626152)) = box36647_14_gram185_run0 := by decide +kernel

private def box36647_14_gram185_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram185_run0.bind (run row36647Orientation.signs 8 0x705470838073879274928092984290415021402182a982a5a26542652165a96498649264725461547492a4526452546192514251405195416541))).map Grid.toRows)
private def box36647_14_gram185_run8 : Option (Grid 11) := box36647_14_gram185_run8Rows.map Grid.ofRows
private theorem box36647_14_gram185_run8_eq : (box36647_14_gram185_run0.bind (run row36647Orientation.signs 8 0x705470838073879274928092984290415021402182a982a5a26542652165a96498649264725461547492a4526452546192514251405195416541)) = box36647_14_gram185_run8 := by decide +kernel

private def box36647_14_gram185_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram185_run8.bind (run row36647Orientation.signs 8 0x705470838073879274928092984290415021402182a982a5a26542652165a96498649264725461547492))).map Grid.toRows)
private def box36647_14_gram185_run16 : Option (Grid 11) := box36647_14_gram185_run16Rows.map Grid.ofRows
private theorem box36647_14_gram185_run16_eq : (box36647_14_gram185_run8.bind (run row36647Orientation.signs 8 0x705470838073879274928092984290415021402182a982a5a26542652165a96498649264725461547492)) = box36647_14_gram185_run16 := by decide +kernel

private def box36647_14_gram185_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram185_run16.bind (run row36647Orientation.signs 8 0x705470838073879274928092984290415021402182a982a5a265))).map Grid.toRows)
private def box36647_14_gram185_run24 : Option (Grid 11) := box36647_14_gram185_run24Rows.map Grid.ofRows
private theorem box36647_14_gram185_run24_eq : (box36647_14_gram185_run16.bind (run row36647Orientation.signs 8 0x705470838073879274928092984290415021402182a982a5a265)) = box36647_14_gram185_run24 := by decide +kernel

private def box36647_14_gram185_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram185_run24.bind (run row36647Orientation.signs 5 0x70547083807387927492))).map Grid.toRows)
private def box36647_14_gram185_run32 : Option (Grid 11) := box36647_14_gram185_run32Rows.map Grid.ofRows
private theorem box36647_14_gram185_run32_eq : (box36647_14_gram185_run24.bind (run row36647Orientation.signs 5 0x70547083807387927492)) = box36647_14_gram185_run32 := by decide +kernel

private theorem box36647_14_gram185_run : box36647_14_gram183_right.bind (run row36647Orientation.signs 37 0x705470838073879274928092984290415021402182a982a5a26542652165a96498649264725461547492a452645254619251425140519541654150214265216585649164615454626152) = box36647_14_gram185_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x705470838073879274928092984290415021402182a982a5a26542652165a96498649264725461547492a452645254619251425140519541654150214265216585649164615454626152 box36647_14_gram185_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x705470838073879274928092984290415021402182a982a5a26542652165a96498649264725461547492a4526452546192514251405195416541 box36647_14_gram185_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x705470838073879274928092984290415021402182a982a5a26542652165a96498649264725461547492 box36647_14_gram185_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x705470838073879274928092984290415021402182a982a5a265 box36647_14_gram185_run24_eq (box36647_14_gram185_run32_eq))))

def box36647_14_gram185 : Tree 11 := .close 37 0x705470838073879274928092984290415021402182a982a5a26542652165a96498649264725461547492a452645254619251425140519541654150214265216585649164615454626152
private theorem box36647_14_gram185_checked : box36647_14_gram185.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram183_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram185_run (by decide +kernel)

def box36647_14_gram183 : Tree 11 := .split 8 0x86a4a461819498649164615461526542 5 6 (70243374933299) box36647_14_gram184 box36647_14_gram185
private theorem box36647_14_gram183_checked : box36647_14_gram183.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram182_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram183_run box36647_14_gram183_left_eq box36647_14_gram183_right_eq box36647_14_gram184_checked box36647_14_gram185_checked

private def box36647_14_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram182_right.bind (run row36647Orientation.signs 8 0x7043749243927092438293729042704242514051904150214021327082a943a8a965a26542652165a9649864956492647254615470547492a46264526542546164519251425140519541654150214265216586a491646154a4625462645261526542))).map Grid.toRows)
private def box36647_14_gram186_run0 : Option (Grid 11) := box36647_14_gram186_run0Rows.map Grid.ofRows
private theorem box36647_14_gram186_run0_eq : (box36647_14_gram182_right.bind (run row36647Orientation.signs 8 0x7043749243927092438293729042704242514051904150214021327082a943a8a965a26542652165a9649864956492647254615470547492a46264526542546164519251425140519541654150214265216586a491646154a4625462645261526542)) = box36647_14_gram186_run0 := by decide +kernel

private def box36647_14_gram186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram186_run0.bind (run row36647Orientation.signs 8 0x7043749243927092438293729042704242514051904150214021327082a943a8a965a26542652165a9649864956492647254615470547492a462645265425461645192514251405195416541502142652165))).map Grid.toRows)
private def box36647_14_gram186_run8 : Option (Grid 11) := box36647_14_gram186_run8Rows.map Grid.ofRows
private theorem box36647_14_gram186_run8_eq : (box36647_14_gram186_run0.bind (run row36647Orientation.signs 8 0x7043749243927092438293729042704242514051904150214021327082a943a8a965a26542652165a9649864956492647254615470547492a462645265425461645192514251405195416541502142652165)) = box36647_14_gram186_run8 := by decide +kernel

private def box36647_14_gram186_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram186_run8.bind (run row36647Orientation.signs 8 0x7043749243927092438293729042704242514051904150214021327082a943a8a965a26542652165a9649864956492647254615470547492a4626452654254616451))).map Grid.toRows)
private def box36647_14_gram186_run16 : Option (Grid 11) := box36647_14_gram186_run16Rows.map Grid.ofRows
private theorem box36647_14_gram186_run16_eq : (box36647_14_gram186_run8.bind (run row36647Orientation.signs 8 0x7043749243927092438293729042704242514051904150214021327082a943a8a965a26542652165a9649864956492647254615470547492a4626452654254616451)) = box36647_14_gram186_run16 := by decide +kernel

private def box36647_14_gram186_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram186_run16.bind (run row36647Orientation.signs 8 0x7043749243927092438293729042704242514051904150214021327082a943a8a965a26542652165a9649864956492647254))).map Grid.toRows)
private def box36647_14_gram186_run24 : Option (Grid 11) := box36647_14_gram186_run24Rows.map Grid.ofRows
private theorem box36647_14_gram186_run24_eq : (box36647_14_gram186_run16.bind (run row36647Orientation.signs 8 0x7043749243927092438293729042704242514051904150214021327082a943a8a965a26542652165a9649864956492647254)) = box36647_14_gram186_run24 := by decide +kernel

private def box36647_14_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram186_run24.bind (run row36647Orientation.signs 8 0x7043749243927092438293729042704242514051904150214021327082a943a8a965))).map Grid.toRows)
private def box36647_14_gram186_run32 : Option (Grid 11) := box36647_14_gram186_run32Rows.map Grid.ofRows
private theorem box36647_14_gram186_run32_eq : (box36647_14_gram186_run24.bind (run row36647Orientation.signs 8 0x7043749243927092438293729042704242514051904150214021327082a943a8a965)) = box36647_14_gram186_run32 := by decide +kernel

private def box36647_14_gram186_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram186_run32.bind (run row36647Orientation.signs 8 0x704374924392709243829372904270424251))).map Grid.toRows)
private def box36647_14_gram186_run40 : Option (Grid 11) := box36647_14_gram186_run40Rows.map Grid.ofRows
private theorem box36647_14_gram186_run40_eq : (box36647_14_gram186_run32.bind (run row36647Orientation.signs 8 0x704374924392709243829372904270424251)) = box36647_14_gram186_run40 := by decide +kernel

private def box36647_14_gram186_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram186_run40.bind (run row36647Orientation.signs 1 0x7043))).map Grid.toRows)
private def box36647_14_gram186_run48 : Option (Grid 11) := box36647_14_gram186_run48Rows.map Grid.ofRows
private theorem box36647_14_gram186_run48_eq : (box36647_14_gram186_run40.bind (run row36647Orientation.signs 1 0x7043)) = box36647_14_gram186_run48 := by decide +kernel

private theorem box36647_14_gram186_run : box36647_14_gram182_right.bind (run row36647Orientation.signs 49 0x7043749243927092438293729042704242514051904150214021327082a943a8a965a26542652165a9649864956492647254615470547492a46264526542546164519251425140519541654150214265216586a491646154a4625462645261526542) = box36647_14_gram186_run48 :=
  run_from_eq row36647Orientation.signs 8 41 0x7043749243927092438293729042704242514051904150214021327082a943a8a965a26542652165a9649864956492647254615470547492a46264526542546164519251425140519541654150214265216586a491646154a4625462645261526542 box36647_14_gram186_run0_eq (run_from_eq row36647Orientation.signs 8 33 0x7043749243927092438293729042704242514051904150214021327082a943a8a965a26542652165a9649864956492647254615470547492a462645265425461645192514251405195416541502142652165 box36647_14_gram186_run8_eq (run_from_eq row36647Orientation.signs 8 25 0x7043749243927092438293729042704242514051904150214021327082a943a8a965a26542652165a9649864956492647254615470547492a4626452654254616451 box36647_14_gram186_run16_eq (run_from_eq row36647Orientation.signs 8 17 0x7043749243927092438293729042704242514051904150214021327082a943a8a965a26542652165a9649864956492647254 box36647_14_gram186_run24_eq (run_from_eq row36647Orientation.signs 8 9 0x7043749243927092438293729042704242514051904150214021327082a943a8a965 box36647_14_gram186_run32_eq (run_from_eq row36647Orientation.signs 8 1 0x704374924392709243829372904270424251 box36647_14_gram186_run40_eq (box36647_14_gram186_run48_eq))))))

def box36647_14_gram186 : Tree 11 := .close 49 0x7043749243927092438293729042704242514051904150214021327082a943a8a965a26542652165a9649864956492647254615470547492a46264526542546164519251425140519541654150214265216586a491646154a4625462645261526542
private theorem box36647_14_gram186_checked : box36647_14_gram186.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram182_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram186_run (by decide +kernel)

def box36647_14_gram182 : Tree 11 := .split 10 0x9154a452425121a6a26542656194956491546152 4 6 (-133506127161096) box36647_14_gram183 box36647_14_gram186
theorem box36647_14_gram182_checked : box36647_14_gram182.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram148_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram182_run box36647_14_gram182_left_eq box36647_14_gram182_right_eq box36647_14_gram183_checked box36647_14_gram186_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
