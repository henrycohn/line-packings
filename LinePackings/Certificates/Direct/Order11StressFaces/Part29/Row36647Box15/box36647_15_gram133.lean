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
private def box36647_15_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram85_right.bind (run row36647Orientation.signs 8 0xa452425121a642656194915442a69564))).map Grid.toRows)
private def box36647_15_gram133_run0 : Option (Grid 11) := box36647_15_gram133_run0Rows.map Grid.ofRows
private theorem box36647_15_gram133_run0_eq : (box36647_15_gram85_right.bind (run row36647Orientation.signs 8 0xa452425121a642656194915442a69564)) = box36647_15_gram133_run0 := by decide +kernel

private theorem box36647_15_gram133_run : box36647_15_gram85_right.bind (run row36647Orientation.signs 8 0xa452425121a642656194915442a69564) = box36647_15_gram133_run0 :=
  box36647_15_gram133_run0_eq

private def box36647_15_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram133_run0 0 0 5 6 (78309170554478) false).map Grid.toRows)
private def box36647_15_gram133_left : Option (Grid 11) := box36647_15_gram133_leftRows.map Grid.ofRows
private theorem box36647_15_gram133_left_eq : splitChild? row36647Orientation.signs box36647_15_gram133_run0 0 0 5 6 (78309170554478) false = box36647_15_gram133_left := by decide +kernel

private def box36647_15_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram133_run0 0 0 5 6 (78309170554478) true).map Grid.toRows)
private def box36647_15_gram133_right : Option (Grid 11) := box36647_15_gram133_rightRows.map Grid.ofRows
private theorem box36647_15_gram133_right_eq : splitChild? row36647Orientation.signs box36647_15_gram133_run0 0 0 5 6 (78309170554478) true = box36647_15_gram133_right := by decide +kernel

private def box36647_15_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram133_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_15_gram134_run0 : Option (Grid 11) := box36647_15_gram134_run0Rows.map Grid.ofRows
private theorem box36647_15_gram134_run0_eq : (box36647_15_gram133_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_15_gram134_run0 := by decide +kernel

private theorem box36647_15_gram134_run : box36647_15_gram133_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_15_gram134_run0 :=
  box36647_15_gram134_run0_eq

private def box36647_15_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram134_run0 0 0 4 5 (41473249224938) false).map Grid.toRows)
private def box36647_15_gram134_left : Option (Grid 11) := box36647_15_gram134_leftRows.map Grid.ofRows
private theorem box36647_15_gram134_left_eq : splitChild? row36647Orientation.signs box36647_15_gram134_run0 0 0 4 5 (41473249224938) false = box36647_15_gram134_left := by decide +kernel

private def box36647_15_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram134_run0 0 0 4 5 (41473249224938) true).map Grid.toRows)
private def box36647_15_gram134_right : Option (Grid 11) := box36647_15_gram134_rightRows.map Grid.ofRows
private theorem box36647_15_gram134_right_eq : splitChild? row36647Orientation.signs box36647_15_gram134_run0 0 0 4 5 (41473249224938) true = box36647_15_gram134_right := by decide +kernel

private def box36647_15_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram134_left.bind (run row36647Orientation.signs 2 0x42654251))).map Grid.toRows)
private def box36647_15_gram135_run0 : Option (Grid 11) := box36647_15_gram135_run0Rows.map Grid.ofRows
private theorem box36647_15_gram135_run0_eq : (box36647_15_gram134_left.bind (run row36647Orientation.signs 2 0x42654251)) = box36647_15_gram135_run0 := by decide +kernel

private theorem box36647_15_gram135_run : box36647_15_gram134_left.bind (run row36647Orientation.signs 2 0x42654251) = box36647_15_gram135_run0 :=
  box36647_15_gram135_run0_eq

private def box36647_15_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram135_run0 0 0 4 6 (-164259653656738) false).map Grid.toRows)
private def box36647_15_gram135_left : Option (Grid 11) := box36647_15_gram135_leftRows.map Grid.ofRows
private theorem box36647_15_gram135_left_eq : splitChild? row36647Orientation.signs box36647_15_gram135_run0 0 0 4 6 (-164259653656738) false = box36647_15_gram135_left := by decide +kernel

private def box36647_15_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram135_run0 0 0 4 6 (-164259653656738) true).map Grid.toRows)
private def box36647_15_gram135_right : Option (Grid 11) := box36647_15_gram135_rightRows.map Grid.ofRows
private theorem box36647_15_gram135_right_eq : splitChild? row36647Orientation.signs box36647_15_gram135_run0 0 0 4 6 (-164259653656738) true = box36647_15_gram135_right := by decide +kernel

private def box36647_15_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram135_left.bind (run row36647Orientation.signs 8 0x72547492725474927254749272547492986485a686a4a964856492549154a46586949564))).map Grid.toRows)
private def box36647_15_gram136_run0 : Option (Grid 11) := box36647_15_gram136_run0Rows.map Grid.ofRows
private theorem box36647_15_gram136_run0_eq : (box36647_15_gram135_left.bind (run row36647Orientation.signs 8 0x72547492725474927254749272547492986485a686a4a964856492549154a46586949564)) = box36647_15_gram136_run0 := by decide +kernel

private def box36647_15_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram136_run0.bind (run row36647Orientation.signs 8 0x72547492725474927254749272547492986485a6))).map Grid.toRows)
private def box36647_15_gram136_run8 : Option (Grid 11) := box36647_15_gram136_run8Rows.map Grid.ofRows
private theorem box36647_15_gram136_run8_eq : (box36647_15_gram136_run0.bind (run row36647Orientation.signs 8 0x72547492725474927254749272547492986485a6)) = box36647_15_gram136_run8 := by decide +kernel

private def box36647_15_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram136_run8.bind (run row36647Orientation.signs 2 0x72547492))).map Grid.toRows)
private def box36647_15_gram136_run16 : Option (Grid 11) := box36647_15_gram136_run16Rows.map Grid.ofRows
private theorem box36647_15_gram136_run16_eq : (box36647_15_gram136_run8.bind (run row36647Orientation.signs 2 0x72547492)) = box36647_15_gram136_run16 := by decide +kernel

private theorem box36647_15_gram136_run : box36647_15_gram135_left.bind (run row36647Orientation.signs 18 0x72547492725474927254749272547492986485a686a4a964856492549154a46586949564) = box36647_15_gram136_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x72547492725474927254749272547492986485a686a4a964856492549154a46586949564 box36647_15_gram136_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x72547492725474927254749272547492986485a6 box36647_15_gram136_run8_eq (box36647_15_gram136_run16_eq))

private def box36647_15_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram136_run16 0 0 5 6 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram136_left : Option (Grid 11) := box36647_15_gram136_leftRows.map Grid.ofRows
private theorem box36647_15_gram136_left_eq : splitChild? row36647Orientation.signs box36647_15_gram136_run16 0 0 5 6 (66030530111298) false = box36647_15_gram136_left := by decide +kernel

private def box36647_15_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram136_run16 0 0 5 6 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram136_right : Option (Grid 11) := box36647_15_gram136_rightRows.map Grid.ofRows
private theorem box36647_15_gram136_right_eq : splitChild? row36647Orientation.signs box36647_15_gram136_run16 0 0 5 6 (66030530111298) true = box36647_15_gram136_right := by decide +kernel

private def box36647_15_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram136_left.bind (run row36647Orientation.signs 8 0x72107254715470838073749280929072874282a99864725470837492809298428742904182a982a6749686a4a96476549254915440515021a465a2654265216595646154))).map Grid.toRows)
private def box36647_15_gram137_run0 : Option (Grid 11) := box36647_15_gram137_run0Rows.map Grid.ofRows
private theorem box36647_15_gram137_run0_eq : (box36647_15_gram136_left.bind (run row36647Orientation.signs 8 0x72107254715470838073749280929072874282a99864725470837492809298428742904182a982a6749686a4a96476549254915440515021a465a2654265216595646154)) = box36647_15_gram137_run0 := by decide +kernel

private def box36647_15_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram137_run0.bind (run row36647Orientation.signs 8 0x72107254715470838073749280929072874282a99864725470837492809298428742904182a982a6749686a4a964765492549154))).map Grid.toRows)
private def box36647_15_gram137_run8 : Option (Grid 11) := box36647_15_gram137_run8Rows.map Grid.ofRows
private theorem box36647_15_gram137_run8_eq : (box36647_15_gram137_run0.bind (run row36647Orientation.signs 8 0x72107254715470838073749280929072874282a99864725470837492809298428742904182a982a6749686a4a964765492549154)) = box36647_15_gram137_run8 := by decide +kernel

private def box36647_15_gram137_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram137_run8.bind (run row36647Orientation.signs 8 0x72107254715470838073749280929072874282a998647254708374928092984287429041))).map Grid.toRows)
private def box36647_15_gram137_run16 : Option (Grid 11) := box36647_15_gram137_run16Rows.map Grid.ofRows
private theorem box36647_15_gram137_run16_eq : (box36647_15_gram137_run8.bind (run row36647Orientation.signs 8 0x72107254715470838073749280929072874282a998647254708374928092984287429041)) = box36647_15_gram137_run16 := by decide +kernel

private def box36647_15_gram137_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram137_run16.bind (run row36647Orientation.signs 8 0x72107254715470838073749280929072874282a9))).map Grid.toRows)
private def box36647_15_gram137_run24 : Option (Grid 11) := box36647_15_gram137_run24Rows.map Grid.ofRows
private theorem box36647_15_gram137_run24_eq : (box36647_15_gram137_run16.bind (run row36647Orientation.signs 8 0x72107254715470838073749280929072874282a9)) = box36647_15_gram137_run24 := by decide +kernel

private def box36647_15_gram137_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram137_run24.bind (run row36647Orientation.signs 2 0x72107254))).map Grid.toRows)
private def box36647_15_gram137_run32 : Option (Grid 11) := box36647_15_gram137_run32Rows.map Grid.ofRows
private theorem box36647_15_gram137_run32_eq : (box36647_15_gram137_run24.bind (run row36647Orientation.signs 2 0x72107254)) = box36647_15_gram137_run32 := by decide +kernel

private theorem box36647_15_gram137_run : box36647_15_gram136_left.bind (run row36647Orientation.signs 34 0x72107254715470838073749280929072874282a99864725470837492809298428742904182a982a6749686a4a96476549254915440515021a465a2654265216595646154) = box36647_15_gram137_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x72107254715470838073749280929072874282a99864725470837492809298428742904182a982a6749686a4a96476549254915440515021a465a2654265216595646154 box36647_15_gram137_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x72107254715470838073749280929072874282a99864725470837492809298428742904182a982a6749686a4a964765492549154 box36647_15_gram137_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x72107254715470838073749280929072874282a998647254708374928092984287429041 box36647_15_gram137_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x72107254715470838073749280929072874282a9 box36647_15_gram137_run24_eq (box36647_15_gram137_run32_eq))))

def box36647_15_gram137 : Tree 11 := .close 34 0x72107254715470838073749280929072874282a99864725470837492809298428742904182a982a6749686a4a96476549254915440515021a465a2654265216595646154
private theorem box36647_15_gram137_checked : box36647_15_gram137.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram136_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram137_run (by decide +kernel)

private def box36647_15_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram136_right.bind (run row36647Orientation.signs 8 0x8073807287427451702121707120725471547083807374928092874282a9986472548273749287429041327082a986a4a9649254725482737492874270424051502182a982a5a465a26542652165725461547492))).map Grid.toRows)
private def box36647_15_gram138_run0 : Option (Grid 11) := box36647_15_gram138_run0Rows.map Grid.ofRows
private theorem box36647_15_gram138_run0_eq : (box36647_15_gram136_right.bind (run row36647Orientation.signs 8 0x8073807287427451702121707120725471547083807374928092874282a9986472548273749287429041327082a986a4a9649254725482737492874270424051502182a982a5a465a26542652165725461547492)) = box36647_15_gram138_run0 := by decide +kernel

private def box36647_15_gram138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram138_run0.bind (run row36647Orientation.signs 8 0x8073807287427451702121707120725471547083807374928092874282a9986472548273749287429041327082a986a4a9649254725482737492874270424051502182a9))).map Grid.toRows)
private def box36647_15_gram138_run8 : Option (Grid 11) := box36647_15_gram138_run8Rows.map Grid.ofRows
private theorem box36647_15_gram138_run8_eq : (box36647_15_gram138_run0.bind (run row36647Orientation.signs 8 0x8073807287427451702121707120725471547083807374928092874282a9986472548273749287429041327082a986a4a9649254725482737492874270424051502182a9)) = box36647_15_gram138_run8 := by decide +kernel

private def box36647_15_gram138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram138_run8.bind (run row36647Orientation.signs 8 0x8073807287427451702121707120725471547083807374928092874282a9986472548273749287429041327082a986a4a9649254))).map Grid.toRows)
private def box36647_15_gram138_run16 : Option (Grid 11) := box36647_15_gram138_run16Rows.map Grid.ofRows
private theorem box36647_15_gram138_run16_eq : (box36647_15_gram138_run8.bind (run row36647Orientation.signs 8 0x8073807287427451702121707120725471547083807374928092874282a9986472548273749287429041327082a986a4a9649254)) = box36647_15_gram138_run16 := by decide +kernel

private def box36647_15_gram138_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram138_run16.bind (run row36647Orientation.signs 8 0x8073807287427451702121707120725471547083807374928092874282a9986472548273))).map Grid.toRows)
private def box36647_15_gram138_run24 : Option (Grid 11) := box36647_15_gram138_run24Rows.map Grid.ofRows
private theorem box36647_15_gram138_run24_eq : (box36647_15_gram138_run16.bind (run row36647Orientation.signs 8 0x8073807287427451702121707120725471547083807374928092874282a9986472548273)) = box36647_15_gram138_run24 := by decide +kernel

private def box36647_15_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram138_run24.bind (run row36647Orientation.signs 8 0x8073807287427451702121707120725471547083))).map Grid.toRows)
private def box36647_15_gram138_run32 : Option (Grid 11) := box36647_15_gram138_run32Rows.map Grid.ofRows
private theorem box36647_15_gram138_run32_eq : (box36647_15_gram138_run24.bind (run row36647Orientation.signs 8 0x8073807287427451702121707120725471547083)) = box36647_15_gram138_run32 := by decide +kernel

private def box36647_15_gram138_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram138_run32.bind (run row36647Orientation.signs 2 0x80738072))).map Grid.toRows)
private def box36647_15_gram138_run40 : Option (Grid 11) := box36647_15_gram138_run40Rows.map Grid.ofRows
private theorem box36647_15_gram138_run40_eq : (box36647_15_gram138_run32.bind (run row36647Orientation.signs 2 0x80738072)) = box36647_15_gram138_run40 := by decide +kernel

private theorem box36647_15_gram138_run : box36647_15_gram136_right.bind (run row36647Orientation.signs 42 0x8073807287427451702121707120725471547083807374928092874282a9986472548273749287429041327082a986a4a9649254725482737492874270424051502182a982a5a465a26542652165725461547492) = box36647_15_gram138_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x8073807287427451702121707120725471547083807374928092874282a9986472548273749287429041327082a986a4a9649254725482737492874270424051502182a982a5a465a26542652165725461547492 box36647_15_gram138_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x8073807287427451702121707120725471547083807374928092874282a9986472548273749287429041327082a986a4a9649254725482737492874270424051502182a9 box36647_15_gram138_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x8073807287427451702121707120725471547083807374928092874282a9986472548273749287429041327082a986a4a9649254 box36647_15_gram138_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x8073807287427451702121707120725471547083807374928092874282a9986472548273 box36647_15_gram138_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x8073807287427451702121707120725471547083 box36647_15_gram138_run32_eq (box36647_15_gram138_run40_eq)))))

def box36647_15_gram138 : Tree 11 := .close 42 0x8073807287427451702121707120725471547083807374928092874282a9986472548273749287429041327082a986a4a9649254725482737492874270424051502182a982a5a465a26542652165725461547492
private theorem box36647_15_gram138_checked : box36647_15_gram138.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram136_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram138_run (by decide +kernel)

def box36647_15_gram136 : Tree 11 := .split 18 0x72547492725474927254749272547492986485a686a4a964856492549154a46586949564 5 6 (66030530111298) box36647_15_gram137 box36647_15_gram138
private theorem box36647_15_gram136_checked : box36647_15_gram136.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram135_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram136_run box36647_15_gram136_left_eq box36647_15_gram136_right_eq box36647_15_gram137_checked box36647_15_gram138_checked

private def box36647_15_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram135_right.bind (run row36647Orientation.signs 8 0x725471547083827374928742725474927254749282a99864725474924051502186a4a96492649254725482a57495a46542652165956485646154))).map Grid.toRows)
private def box36647_15_gram139_run0 : Option (Grid 11) := box36647_15_gram139_run0Rows.map Grid.ofRows
private theorem box36647_15_gram139_run0_eq : (box36647_15_gram135_right.bind (run row36647Orientation.signs 8 0x725471547083827374928742725474927254749282a99864725474924051502186a4a96492649254725482a57495a46542652165956485646154)) = box36647_15_gram139_run0 := by decide +kernel

private def box36647_15_gram139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram139_run0.bind (run row36647Orientation.signs 8 0x725471547083827374928742725474927254749282a99864725474924051502186a4a964926492547254))).map Grid.toRows)
private def box36647_15_gram139_run8 : Option (Grid 11) := box36647_15_gram139_run8Rows.map Grid.ofRows
private theorem box36647_15_gram139_run8_eq : (box36647_15_gram139_run0.bind (run row36647Orientation.signs 8 0x725471547083827374928742725474927254749282a99864725474924051502186a4a964926492547254)) = box36647_15_gram139_run8 := by decide +kernel

private def box36647_15_gram139_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram139_run8.bind (run row36647Orientation.signs 8 0x725471547083827374928742725474927254749282a998647254))).map Grid.toRows)
private def box36647_15_gram139_run16 : Option (Grid 11) := box36647_15_gram139_run16Rows.map Grid.ofRows
private theorem box36647_15_gram139_run16_eq : (box36647_15_gram139_run8.bind (run row36647Orientation.signs 8 0x725471547083827374928742725474927254749282a998647254)) = box36647_15_gram139_run16 := by decide +kernel

private def box36647_15_gram139_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram139_run16.bind (run row36647Orientation.signs 5 0x72547154708382737492))).map Grid.toRows)
private def box36647_15_gram139_run24 : Option (Grid 11) := box36647_15_gram139_run24Rows.map Grid.ofRows
private theorem box36647_15_gram139_run24_eq : (box36647_15_gram139_run16.bind (run row36647Orientation.signs 5 0x72547154708382737492)) = box36647_15_gram139_run24 := by decide +kernel

private theorem box36647_15_gram139_run : box36647_15_gram135_right.bind (run row36647Orientation.signs 29 0x725471547083827374928742725474927254749282a99864725474924051502186a4a96492649254725482a57495a46542652165956485646154) = box36647_15_gram139_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x725471547083827374928742725474927254749282a99864725474924051502186a4a96492649254725482a57495a46542652165956485646154 box36647_15_gram139_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x725471547083827374928742725474927254749282a99864725474924051502186a4a964926492547254 box36647_15_gram139_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x725471547083827374928742725474927254749282a998647254 box36647_15_gram139_run16_eq (box36647_15_gram139_run24_eq)))

private def box36647_15_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram139_run24 0 0 5 6 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram139_left : Option (Grid 11) := box36647_15_gram139_leftRows.map Grid.ofRows
private theorem box36647_15_gram139_left_eq : splitChild? row36647Orientation.signs box36647_15_gram139_run24 0 0 5 6 (66030530111298) false = box36647_15_gram139_left := by decide +kernel

private def box36647_15_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram139_run24 0 0 5 6 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram139_right : Option (Grid 11) := box36647_15_gram139_rightRows.map Grid.ofRows
private theorem box36647_15_gram139_right_eq : splitChild? row36647Orientation.signs box36647_15_gram139_run24 0 0 5 6 (66030530111298) true = box36647_15_gram139_right := by decide +kernel

private def box36647_15_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram139_left.bind (run row36647Orientation.signs 8 0x72107254715470837492809298428742904182a9a964925440515021a46542652165956491646152))).map Grid.toRows)
private def box36647_15_gram140_run0 : Option (Grid 11) := box36647_15_gram140_run0Rows.map Grid.ofRows
private theorem box36647_15_gram140_run0_eq : (box36647_15_gram139_left.bind (run row36647Orientation.signs 8 0x72107254715470837492809298428742904182a9a964925440515021a46542652165956491646152)) = box36647_15_gram140_run0 := by decide +kernel

private def box36647_15_gram140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram140_run0.bind (run row36647Orientation.signs 8 0x72107254715470837492809298428742904182a9a9649254))).map Grid.toRows)
private def box36647_15_gram140_run8 : Option (Grid 11) := box36647_15_gram140_run8Rows.map Grid.ofRows
private theorem box36647_15_gram140_run8_eq : (box36647_15_gram140_run0.bind (run row36647Orientation.signs 8 0x72107254715470837492809298428742904182a9a9649254)) = box36647_15_gram140_run8 := by decide +kernel

private def box36647_15_gram140_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram140_run8.bind (run row36647Orientation.signs 4 0x7210725471547083))).map Grid.toRows)
private def box36647_15_gram140_run16 : Option (Grid 11) := box36647_15_gram140_run16Rows.map Grid.ofRows
private theorem box36647_15_gram140_run16_eq : (box36647_15_gram140_run8.bind (run row36647Orientation.signs 4 0x7210725471547083)) = box36647_15_gram140_run16 := by decide +kernel

private theorem box36647_15_gram140_run : box36647_15_gram139_left.bind (run row36647Orientation.signs 20 0x72107254715470837492809298428742904182a9a964925440515021a46542652165956491646152) = box36647_15_gram140_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x72107254715470837492809298428742904182a9a964925440515021a46542652165956491646152 box36647_15_gram140_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x72107254715470837492809298428742904182a9a9649254 box36647_15_gram140_run8_eq (box36647_15_gram140_run16_eq))

def box36647_15_gram140 : Tree 11 := .close 20 0x72107254715470837492809298428742904182a9a964925440515021a46542652165956491646152
private theorem box36647_15_gram140_checked : box36647_15_gram140.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram139_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram140_run (by decide +kernel)

private def box36647_15_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram139_right.bind (run row36647Orientation.signs 8 0x40828072407270424081827087208120821082a980a9a098a964986492647254708380738092a06260529842874286a190417021502182a9a465a2654265a16521658194916461548273615287423270))).map Grid.toRows)
private def box36647_15_gram141_run0 : Option (Grid 11) := box36647_15_gram141_run0Rows.map Grid.ofRows
private theorem box36647_15_gram141_run0_eq : (box36647_15_gram139_right.bind (run row36647Orientation.signs 8 0x40828072407270424081827087208120821082a980a9a098a964986492647254708380738092a06260529842874286a190417021502182a9a465a2654265a16521658194916461548273615287423270)) = box36647_15_gram141_run0 := by decide +kernel

private def box36647_15_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram141_run0.bind (run row36647Orientation.signs 8 0x40828072407270424081827087208120821082a980a9a098a964986492647254708380738092a06260529842874286a190417021502182a9a465a2654265a165))).map Grid.toRows)
private def box36647_15_gram141_run8 : Option (Grid 11) := box36647_15_gram141_run8Rows.map Grid.ofRows
private theorem box36647_15_gram141_run8_eq : (box36647_15_gram141_run0.bind (run row36647Orientation.signs 8 0x40828072407270424081827087208120821082a980a9a098a964986492647254708380738092a06260529842874286a190417021502182a9a465a2654265a165)) = box36647_15_gram141_run8 := by decide +kernel

private def box36647_15_gram141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram141_run8.bind (run row36647Orientation.signs 8 0x40828072407270424081827087208120821082a980a9a098a964986492647254708380738092a06260529842874286a1))).map Grid.toRows)
private def box36647_15_gram141_run16 : Option (Grid 11) := box36647_15_gram141_run16Rows.map Grid.ofRows
private theorem box36647_15_gram141_run16_eq : (box36647_15_gram141_run8.bind (run row36647Orientation.signs 8 0x40828072407270424081827087208120821082a980a9a098a964986492647254708380738092a06260529842874286a1)) = box36647_15_gram141_run16 := by decide +kernel

private def box36647_15_gram141_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram141_run16.bind (run row36647Orientation.signs 8 0x40828072407270424081827087208120821082a980a9a098a964986492647254))).map Grid.toRows)
private def box36647_15_gram141_run24 : Option (Grid 11) := box36647_15_gram141_run24Rows.map Grid.ofRows
private theorem box36647_15_gram141_run24_eq : (box36647_15_gram141_run16.bind (run row36647Orientation.signs 8 0x40828072407270424081827087208120821082a980a9a098a964986492647254)) = box36647_15_gram141_run24 := by decide +kernel

private def box36647_15_gram141_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram141_run24.bind (run row36647Orientation.signs 8 0x40828072407270424081827087208120))).map Grid.toRows)
private def box36647_15_gram141_run32 : Option (Grid 11) := box36647_15_gram141_run32Rows.map Grid.ofRows
private theorem box36647_15_gram141_run32_eq : (box36647_15_gram141_run24.bind (run row36647Orientation.signs 8 0x40828072407270424081827087208120)) = box36647_15_gram141_run32 := by decide +kernel

private theorem box36647_15_gram141_run : box36647_15_gram139_right.bind (run row36647Orientation.signs 40 0x40828072407270424081827087208120821082a980a9a098a964986492647254708380738092a06260529842874286a190417021502182a9a465a2654265a16521658194916461548273615287423270) = box36647_15_gram141_run32 :=
  run_from_eq row36647Orientation.signs 8 32 0x40828072407270424081827087208120821082a980a9a098a964986492647254708380738092a06260529842874286a190417021502182a9a465a2654265a16521658194916461548273615287423270 box36647_15_gram141_run0_eq (run_from_eq row36647Orientation.signs 8 24 0x40828072407270424081827087208120821082a980a9a098a964986492647254708380738092a06260529842874286a190417021502182a9a465a2654265a165 box36647_15_gram141_run8_eq (run_from_eq row36647Orientation.signs 8 16 0x40828072407270424081827087208120821082a980a9a098a964986492647254708380738092a06260529842874286a1 box36647_15_gram141_run16_eq (run_from_eq row36647Orientation.signs 8 8 0x40828072407270424081827087208120821082a980a9a098a964986492647254 box36647_15_gram141_run24_eq (box36647_15_gram141_run32_eq))))

def box36647_15_gram141 : Tree 11 := .close 40 0x40828072407270424081827087208120821082a980a9a098a964986492647254708380738092a06260529842874286a190417021502182a9a465a2654265a16521658194916461548273615287423270
private theorem box36647_15_gram141_checked : box36647_15_gram141.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram139_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram141_run (by decide +kernel)

def box36647_15_gram139 : Tree 11 := .split 29 0x725471547083827374928742725474927254749282a99864725474924051502186a4a96492649254725482a57495a46542652165956485646154 5 6 (66030530111298) box36647_15_gram140 box36647_15_gram141
private theorem box36647_15_gram139_checked : box36647_15_gram139.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram135_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram139_run box36647_15_gram139_left_eq box36647_15_gram139_right_eq box36647_15_gram140_checked box36647_15_gram141_checked

def box36647_15_gram135 : Tree 11 := .split 2 0x42654251 4 6 (-164259653656738) box36647_15_gram136 box36647_15_gram139
private theorem box36647_15_gram135_checked : box36647_15_gram135.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram134_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram135_run box36647_15_gram135_left_eq box36647_15_gram135_right_eq box36647_15_gram136_checked box36647_15_gram139_checked

private def box36647_15_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram134_right.bind (run row36647Orientation.signs 2 0x42654251))).map Grid.toRows)
private def box36647_15_gram142_run0 : Option (Grid 11) := box36647_15_gram142_run0Rows.map Grid.ofRows
private theorem box36647_15_gram142_run0_eq : (box36647_15_gram134_right.bind (run row36647Orientation.signs 2 0x42654251)) = box36647_15_gram142_run0 := by decide +kernel

private theorem box36647_15_gram142_run : box36647_15_gram134_right.bind (run row36647Orientation.signs 2 0x42654251) = box36647_15_gram142_run0 :=
  box36647_15_gram142_run0_eq

private def box36647_15_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram142_run0 0 0 4 6 (-164259653656738) false).map Grid.toRows)
private def box36647_15_gram142_left : Option (Grid 11) := box36647_15_gram142_leftRows.map Grid.ofRows
private theorem box36647_15_gram142_left_eq : splitChild? row36647Orientation.signs box36647_15_gram142_run0 0 0 4 6 (-164259653656738) false = box36647_15_gram142_left := by decide +kernel

private def box36647_15_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram142_run0 0 0 4 6 (-164259653656738) true).map Grid.toRows)
private def box36647_15_gram142_right : Option (Grid 11) := box36647_15_gram142_rightRows.map Grid.ofRows
private theorem box36647_15_gram142_right_eq : splitChild? row36647Orientation.signs box36647_15_gram142_run0 0 0 4 6 (-164259653656738) true = box36647_15_gram142_right := by decide +kernel

private def box36647_15_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram142_left.bind (run row36647Orientation.signs 8 0x72548273749287427254749282a998647254749282a686a4a964925472547495a46586949564))).map Grid.toRows)
private def box36647_15_gram143_run0 : Option (Grid 11) := box36647_15_gram143_run0Rows.map Grid.ofRows
private theorem box36647_15_gram143_run0_eq : (box36647_15_gram142_left.bind (run row36647Orientation.signs 8 0x72548273749287427254749282a998647254749282a686a4a964925472547495a46586949564)) = box36647_15_gram143_run0 := by decide +kernel

private def box36647_15_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram143_run0.bind (run row36647Orientation.signs 8 0x72548273749287427254749282a998647254749282a6))).map Grid.toRows)
private def box36647_15_gram143_run8 : Option (Grid 11) := box36647_15_gram143_run8Rows.map Grid.ofRows
private theorem box36647_15_gram143_run8_eq : (box36647_15_gram143_run0.bind (run row36647Orientation.signs 8 0x72548273749287427254749282a998647254749282a6)) = box36647_15_gram143_run8 := by decide +kernel

private def box36647_15_gram143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram143_run8.bind (run row36647Orientation.signs 3 0x725482737492))).map Grid.toRows)
private def box36647_15_gram143_run16 : Option (Grid 11) := box36647_15_gram143_run16Rows.map Grid.ofRows
private theorem box36647_15_gram143_run16_eq : (box36647_15_gram143_run8.bind (run row36647Orientation.signs 3 0x725482737492)) = box36647_15_gram143_run16 := by decide +kernel

private theorem box36647_15_gram143_run : box36647_15_gram142_left.bind (run row36647Orientation.signs 19 0x72548273749287427254749282a998647254749282a686a4a964925472547495a46586949564) = box36647_15_gram143_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x72548273749287427254749282a998647254749282a686a4a964925472547495a46586949564 box36647_15_gram143_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x72548273749287427254749282a998647254749282a6 box36647_15_gram143_run8_eq (box36647_15_gram143_run16_eq))

private def box36647_15_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram143_run16 0 0 5 6 (66030530111298) false).map Grid.toRows)
private def box36647_15_gram143_left : Option (Grid 11) := box36647_15_gram143_leftRows.map Grid.ofRows
private theorem box36647_15_gram143_left_eq : splitChild? row36647Orientation.signs box36647_15_gram143_run16 0 0 5 6 (66030530111298) false = box36647_15_gram143_left := by decide +kernel

private def box36647_15_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram143_run16 0 0 5 6 (66030530111298) true).map Grid.toRows)
private def box36647_15_gram143_right : Option (Grid 11) := box36647_15_gram143_rightRows.map Grid.ofRows
private theorem box36647_15_gram143_right_eq : splitChild? row36647Orientation.signs box36647_15_gram143_run16 0 0 5 6 (66030530111298) true = box36647_15_gram143_right := by decide +kernel

private def box36647_15_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram143_left.bind (run row36647Orientation.signs 8 0x21707120721071547083807374928742702182a980a99864725471547492904186a4a964925472549154a0626052605140515021a465a26542652165956461546152))).map Grid.toRows)
private def box36647_15_gram144_run0 : Option (Grid 11) := box36647_15_gram144_run0Rows.map Grid.ofRows
private theorem box36647_15_gram144_run0_eq : (box36647_15_gram143_left.bind (run row36647Orientation.signs 8 0x21707120721071547083807374928742702182a980a99864725471547492904186a4a964925472549154a0626052605140515021a465a26542652165956461546152)) = box36647_15_gram144_run0 := by decide +kernel

private def box36647_15_gram144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram144_run0.bind (run row36647Orientation.signs 8 0x21707120721071547083807374928742702182a980a99864725471547492904186a4a964925472549154a062605260514051))).map Grid.toRows)
private def box36647_15_gram144_run8 : Option (Grid 11) := box36647_15_gram144_run8Rows.map Grid.ofRows
private theorem box36647_15_gram144_run8_eq : (box36647_15_gram144_run0.bind (run row36647Orientation.signs 8 0x21707120721071547083807374928742702182a980a99864725471547492904186a4a964925472549154a062605260514051)) = box36647_15_gram144_run8 := by decide +kernel

private def box36647_15_gram144_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram144_run8.bind (run row36647Orientation.signs 8 0x21707120721071547083807374928742702182a980a99864725471547492904186a4))).map Grid.toRows)
private def box36647_15_gram144_run16 : Option (Grid 11) := box36647_15_gram144_run16Rows.map Grid.ofRows
private theorem box36647_15_gram144_run16_eq : (box36647_15_gram144_run8.bind (run row36647Orientation.signs 8 0x21707120721071547083807374928742702182a980a99864725471547492904186a4)) = box36647_15_gram144_run16 := by decide +kernel

private def box36647_15_gram144_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram144_run16.bind (run row36647Orientation.signs 8 0x217071207210715470838073749287427021))).map Grid.toRows)
private def box36647_15_gram144_run24 : Option (Grid 11) := box36647_15_gram144_run24Rows.map Grid.ofRows
private theorem box36647_15_gram144_run24_eq : (box36647_15_gram144_run16.bind (run row36647Orientation.signs 8 0x217071207210715470838073749287427021)) = box36647_15_gram144_run24 := by decide +kernel

private def box36647_15_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram144_run24.bind (run row36647Orientation.signs 1 0x2170))).map Grid.toRows)
private def box36647_15_gram144_run32 : Option (Grid 11) := box36647_15_gram144_run32Rows.map Grid.ofRows
private theorem box36647_15_gram144_run32_eq : (box36647_15_gram144_run24.bind (run row36647Orientation.signs 1 0x2170)) = box36647_15_gram144_run32 := by decide +kernel

private theorem box36647_15_gram144_run : box36647_15_gram143_left.bind (run row36647Orientation.signs 33 0x21707120721071547083807374928742702182a980a99864725471547492904186a4a964925472549154a0626052605140515021a465a26542652165956461546152) = box36647_15_gram144_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x21707120721071547083807374928742702182a980a99864725471547492904186a4a964925472549154a0626052605140515021a465a26542652165956461546152 box36647_15_gram144_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x21707120721071547083807374928742702182a980a99864725471547492904186a4a964925472549154a062605260514051 box36647_15_gram144_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x21707120721071547083807374928742702182a980a99864725471547492904186a4 box36647_15_gram144_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x217071207210715470838073749287427021 box36647_15_gram144_run24_eq (box36647_15_gram144_run32_eq))))

def box36647_15_gram144 : Tree 11 := .close 33 0x21707120721071547083807374928742702182a980a99864725471547492904186a4a964925472549154a0626052605140515021a465a26542652165956461546152
private theorem box36647_15_gram144_checked : box36647_15_gram144.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram143_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram144_run (by decide +kernel)

private def box36647_15_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram143_right.bind (run row36647Orientation.signs 8 0x704240717451405150212170712072547154705470837492809298428742904182a9a96492547254915482734052984287424051502182a9a465a265426521659564916461548273749261528742))).map Grid.toRows)
private def box36647_15_gram145_run0 : Option (Grid 11) := box36647_15_gram145_run0Rows.map Grid.ofRows
private theorem box36647_15_gram145_run0_eq : (box36647_15_gram143_right.bind (run row36647Orientation.signs 8 0x704240717451405150212170712072547154705470837492809298428742904182a9a96492547254915482734052984287424051502182a9a465a265426521659564916461548273749261528742)) = box36647_15_gram145_run0 := by decide +kernel

private def box36647_15_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram145_run0.bind (run row36647Orientation.signs 8 0x704240717451405150212170712072547154705470837492809298428742904182a9a96492547254915482734052984287424051502182a9a465a2654265))).map Grid.toRows)
private def box36647_15_gram145_run8 : Option (Grid 11) := box36647_15_gram145_run8Rows.map Grid.ofRows
private theorem box36647_15_gram145_run8_eq : (box36647_15_gram145_run0.bind (run row36647Orientation.signs 8 0x704240717451405150212170712072547154705470837492809298428742904182a9a96492547254915482734052984287424051502182a9a465a2654265)) = box36647_15_gram145_run8 := by decide +kernel

private def box36647_15_gram145_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram145_run8.bind (run row36647Orientation.signs 8 0x704240717451405150212170712072547154705470837492809298428742904182a9a96492547254915482734052))).map Grid.toRows)
private def box36647_15_gram145_run16 : Option (Grid 11) := box36647_15_gram145_run16Rows.map Grid.ofRows
private theorem box36647_15_gram145_run16_eq : (box36647_15_gram145_run8.bind (run row36647Orientation.signs 8 0x704240717451405150212170712072547154705470837492809298428742904182a9a96492547254915482734052)) = box36647_15_gram145_run16 := by decide +kernel

private def box36647_15_gram145_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram145_run16.bind (run row36647Orientation.signs 8 0x704240717451405150212170712072547154705470837492809298428742))).map Grid.toRows)
private def box36647_15_gram145_run24 : Option (Grid 11) := box36647_15_gram145_run24Rows.map Grid.ofRows
private theorem box36647_15_gram145_run24_eq : (box36647_15_gram145_run16.bind (run row36647Orientation.signs 8 0x704240717451405150212170712072547154705470837492809298428742)) = box36647_15_gram145_run24 := by decide +kernel

private def box36647_15_gram145_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram145_run24.bind (run row36647Orientation.signs 7 0x7042407174514051502121707120))).map Grid.toRows)
private def box36647_15_gram145_run32 : Option (Grid 11) := box36647_15_gram145_run32Rows.map Grid.ofRows
private theorem box36647_15_gram145_run32_eq : (box36647_15_gram145_run24.bind (run row36647Orientation.signs 7 0x7042407174514051502121707120)) = box36647_15_gram145_run32 := by decide +kernel

private theorem box36647_15_gram145_run : box36647_15_gram143_right.bind (run row36647Orientation.signs 39 0x704240717451405150212170712072547154705470837492809298428742904182a9a96492547254915482734052984287424051502182a9a465a265426521659564916461548273749261528742) = box36647_15_gram145_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x704240717451405150212170712072547154705470837492809298428742904182a9a96492547254915482734052984287424051502182a9a465a265426521659564916461548273749261528742 box36647_15_gram145_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x704240717451405150212170712072547154705470837492809298428742904182a9a96492547254915482734052984287424051502182a9a465a2654265 box36647_15_gram145_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x704240717451405150212170712072547154705470837492809298428742904182a9a96492547254915482734052 box36647_15_gram145_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x704240717451405150212170712072547154705470837492809298428742 box36647_15_gram145_run24_eq (box36647_15_gram145_run32_eq))))

def box36647_15_gram145 : Tree 11 := .close 39 0x704240717451405150212170712072547154705470837492809298428742904182a9a96492547254915482734052984287424051502182a9a465a265426521659564916461548273749261528742
private theorem box36647_15_gram145_checked : box36647_15_gram145.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram143_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram145_run (by decide +kernel)

def box36647_15_gram143 : Tree 11 := .split 19 0x72548273749287427254749282a998647254749282a686a4a964925472547495a46586949564 5 6 (66030530111298) box36647_15_gram144 box36647_15_gram145
private theorem box36647_15_gram143_checked : box36647_15_gram143.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram142_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram143_run box36647_15_gram143_left_eq box36647_15_gram143_right_eq box36647_15_gram144_checked box36647_15_gram145_checked

private def box36647_15_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram142_right.bind (run row36647Orientation.signs 8 0x721072547154708374928092984287429041702182a972547154749298424051502182a982a686a4a96498649264925491542154a45242659564))).map Grid.toRows)
private def box36647_15_gram146_run0 : Option (Grid 11) := box36647_15_gram146_run0Rows.map Grid.ofRows
private theorem box36647_15_gram146_run0_eq : (box36647_15_gram142_right.bind (run row36647Orientation.signs 8 0x721072547154708374928092984287429041702182a972547154749298424051502182a982a686a4a96498649264925491542154a45242659564)) = box36647_15_gram146_run0 := by decide +kernel

private def box36647_15_gram146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram146_run0.bind (run row36647Orientation.signs 8 0x721072547154708374928092984287429041702182a972547154749298424051502182a982a686a4a964))).map Grid.toRows)
private def box36647_15_gram146_run8 : Option (Grid 11) := box36647_15_gram146_run8Rows.map Grid.ofRows
private theorem box36647_15_gram146_run8_eq : (box36647_15_gram146_run0.bind (run row36647Orientation.signs 8 0x721072547154708374928092984287429041702182a972547154749298424051502182a982a686a4a964)) = box36647_15_gram146_run8 := by decide +kernel

private def box36647_15_gram146_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram146_run8.bind (run row36647Orientation.signs 8 0x721072547154708374928092984287429041702182a972547154))).map Grid.toRows)
private def box36647_15_gram146_run16 : Option (Grid 11) := box36647_15_gram146_run16Rows.map Grid.ofRows
private theorem box36647_15_gram146_run16_eq : (box36647_15_gram146_run8.bind (run row36647Orientation.signs 8 0x721072547154708374928092984287429041702182a972547154)) = box36647_15_gram146_run16 := by decide +kernel

private def box36647_15_gram146_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram146_run16.bind (run row36647Orientation.signs 5 0x72107254715470837492))).map Grid.toRows)
private def box36647_15_gram146_run24 : Option (Grid 11) := box36647_15_gram146_run24Rows.map Grid.ofRows
private theorem box36647_15_gram146_run24_eq : (box36647_15_gram146_run16.bind (run row36647Orientation.signs 5 0x72107254715470837492)) = box36647_15_gram146_run24 := by decide +kernel

private theorem box36647_15_gram146_run : box36647_15_gram142_right.bind (run row36647Orientation.signs 29 0x721072547154708374928092984287429041702182a972547154749298424051502182a982a686a4a96498649264925491542154a45242659564) = box36647_15_gram146_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x721072547154708374928092984287429041702182a972547154749298424051502182a982a686a4a96498649264925491542154a45242659564 box36647_15_gram146_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x721072547154708374928092984287429041702182a972547154749298424051502182a982a686a4a964 box36647_15_gram146_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x721072547154708374928092984287429041702182a972547154 box36647_15_gram146_run16_eq (box36647_15_gram146_run24_eq)))

def box36647_15_gram146 : Tree 11 := .close 29 0x721072547154708374928092984287429041702182a972547154749298424051502182a982a686a4a96498649264925491542154a45242659564
private theorem box36647_15_gram146_checked : box36647_15_gram146.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram142_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram146_run (by decide +kernel)

def box36647_15_gram142 : Tree 11 := .split 2 0x42654251 4 6 (-164259653656738) box36647_15_gram143 box36647_15_gram146
private theorem box36647_15_gram142_checked : box36647_15_gram142.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram134_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram142_run box36647_15_gram142_left_eq box36647_15_gram142_right_eq box36647_15_gram143_checked box36647_15_gram146_checked

def box36647_15_gram134 : Tree 11 := .split 1 0xa265 4 5 (41473249224938) box36647_15_gram135 box36647_15_gram142
private theorem box36647_15_gram134_checked : box36647_15_gram134.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram133_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram134_run box36647_15_gram134_left_eq box36647_15_gram134_right_eq box36647_15_gram135_checked box36647_15_gram142_checked

private def box36647_15_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram133_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_15_gram147_run0 : Option (Grid 11) := box36647_15_gram147_run0Rows.map Grid.ofRows
private theorem box36647_15_gram147_run0_eq : (box36647_15_gram133_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_15_gram147_run0 := by decide +kernel

private theorem box36647_15_gram147_run : box36647_15_gram133_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_15_gram147_run0 :=
  box36647_15_gram147_run0_eq

private def box36647_15_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram147_run0 0 0 4 5 (41473249224938) false).map Grid.toRows)
private def box36647_15_gram147_left : Option (Grid 11) := box36647_15_gram147_leftRows.map Grid.ofRows
private theorem box36647_15_gram147_left_eq : splitChild? row36647Orientation.signs box36647_15_gram147_run0 0 0 4 5 (41473249224938) false = box36647_15_gram147_left := by decide +kernel

private def box36647_15_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram147_run0 0 0 4 5 (41473249224938) true).map Grid.toRows)
private def box36647_15_gram147_right : Option (Grid 11) := box36647_15_gram147_rightRows.map Grid.ofRows
private theorem box36647_15_gram147_right_eq : splitChild? row36647Orientation.signs box36647_15_gram147_run0 0 0 4 5 (41473249224938) true = box36647_15_gram147_right := by decide +kernel

private def box36647_15_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram147_left.bind (run row36647Orientation.signs 6 0x405150212154426521654251))).map Grid.toRows)
private def box36647_15_gram148_run0 : Option (Grid 11) := box36647_15_gram148_run0Rows.map Grid.ofRows
private theorem box36647_15_gram148_run0_eq : (box36647_15_gram147_left.bind (run row36647Orientation.signs 6 0x405150212154426521654251)) = box36647_15_gram148_run0 := by decide +kernel

private theorem box36647_15_gram148_run : box36647_15_gram147_left.bind (run row36647Orientation.signs 6 0x405150212154426521654251) = box36647_15_gram148_run0 :=
  box36647_15_gram148_run0_eq

private def box36647_15_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram148_run0 0 0 4 6 (-164259653656738) false).map Grid.toRows)
private def box36647_15_gram148_left : Option (Grid 11) := box36647_15_gram148_leftRows.map Grid.ofRows
private theorem box36647_15_gram148_left_eq : splitChild? row36647Orientation.signs box36647_15_gram148_run0 0 0 4 6 (-164259653656738) false = box36647_15_gram148_left := by decide +kernel

private def box36647_15_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram148_run0 0 0 4 6 (-164259653656738) true).map Grid.toRows)
private def box36647_15_gram148_right : Option (Grid 11) := box36647_15_gram148_rightRows.map Grid.ofRows
private theorem box36647_15_gram148_right_eq : splitChild? row36647Orientation.signs box36647_15_gram148_run0 0 0 4 6 (-164259653656738) true = box36647_15_gram148_right := by decide +kernel

private def box36647_15_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram148_left.bind (run row36647Orientation.signs 8 0x86a49254725491547495a465869498649564))).map Grid.toRows)
private def box36647_15_gram149_run0 : Option (Grid 11) := box36647_15_gram149_run0Rows.map Grid.ofRows
private theorem box36647_15_gram149_run0_eq : (box36647_15_gram148_left.bind (run row36647Orientation.signs 8 0x86a49254725491547495a465869498649564)) = box36647_15_gram149_run0 := by decide +kernel

private def box36647_15_gram149_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram149_run0.bind (run row36647Orientation.signs 1 0x86a4))).map Grid.toRows)
private def box36647_15_gram149_run8 : Option (Grid 11) := box36647_15_gram149_run8Rows.map Grid.ofRows
private theorem box36647_15_gram149_run8_eq : (box36647_15_gram149_run0.bind (run row36647Orientation.signs 1 0x86a4)) = box36647_15_gram149_run8 := by decide +kernel

private theorem box36647_15_gram149_run : box36647_15_gram148_left.bind (run row36647Orientation.signs 9 0x86a49254725491547495a465869498649564) = box36647_15_gram149_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x86a49254725491547495a465869498649564 box36647_15_gram149_run0_eq (box36647_15_gram149_run8_eq)

private def box36647_15_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram149_run8 0 0 5 6 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram149_left : Option (Grid 11) := box36647_15_gram149_leftRows.map Grid.ofRows
private theorem box36647_15_gram149_left_eq : splitChild? row36647Orientation.signs box36647_15_gram149_run8 0 0 5 6 (90587810997658) false = box36647_15_gram149_left := by decide +kernel

private def box36647_15_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram149_run8 0 0 5 6 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram149_right : Option (Grid 11) := box36647_15_gram149_rightRows.map Grid.ofRows
private theorem box36647_15_gram149_right_eq : splitChild? row36647Orientation.signs box36647_15_gram149_run8 0 0 5 6 (90587810997658) true = box36647_15_gram149_right := by decide +kernel

private def box36647_15_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram149_left.bind (run row36647Orientation.signs 8 0x209882a6928686a59075986486547083857382738073875390728072874253427032327174515341702132707120312043a8a384328472547154708382737492809243728742327082a943a88065a3849864725482737492437260528742704250619041327043a885a682a686a4a96492547254a4527042405150217495a465a2654265216595648564916472546154749261526052))).map Grid.toRows)
private def box36647_15_gram150_run0 : Option (Grid 11) := box36647_15_gram150_run0Rows.map Grid.ofRows
private theorem box36647_15_gram150_run0_eq : (box36647_15_gram149_left.bind (run row36647Orientation.signs 8 0x209882a6928686a59075986486547083857382738073875390728072874253427032327174515341702132707120312043a8a384328472547154708382737492809243728742327082a943a88065a3849864725482737492437260528742704250619041327043a885a682a686a4a96492547254a4527042405150217495a465a2654265216595648564916472546154749261526052)) = box36647_15_gram150_run0 := by decide +kernel

private def box36647_15_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram150_run0.bind (run row36647Orientation.signs 8 0x209882a6928686a59075986486547083857382738073875390728072874253427032327174515341702132707120312043a8a384328472547154708382737492809243728742327082a943a88065a3849864725482737492437260528742704250619041327043a885a682a686a4a96492547254a4527042405150217495a465a26542652165))).map Grid.toRows)
private def box36647_15_gram150_run8 : Option (Grid 11) := box36647_15_gram150_run8Rows.map Grid.ofRows
private theorem box36647_15_gram150_run8_eq : (box36647_15_gram150_run0.bind (run row36647Orientation.signs 8 0x209882a6928686a59075986486547083857382738073875390728072874253427032327174515341702132707120312043a8a384328472547154708382737492809243728742327082a943a88065a3849864725482737492437260528742704250619041327043a885a682a686a4a96492547254a4527042405150217495a465a26542652165)) = box36647_15_gram150_run8 := by decide +kernel

private def box36647_15_gram150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram150_run8.bind (run row36647Orientation.signs 8 0x209882a6928686a59075986486547083857382738073875390728072874253427032327174515341702132707120312043a8a384328472547154708382737492809243728742327082a943a88065a3849864725482737492437260528742704250619041327043a885a682a686a4a96492547254a452))).map Grid.toRows)
private def box36647_15_gram150_run16 : Option (Grid 11) := box36647_15_gram150_run16Rows.map Grid.ofRows
private theorem box36647_15_gram150_run16_eq : (box36647_15_gram150_run8.bind (run row36647Orientation.signs 8 0x209882a6928686a59075986486547083857382738073875390728072874253427032327174515341702132707120312043a8a384328472547154708382737492809243728742327082a943a88065a3849864725482737492437260528742704250619041327043a885a682a686a4a96492547254a452)) = box36647_15_gram150_run16 := by decide +kernel

private def box36647_15_gram150_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram150_run16.bind (run row36647Orientation.signs 8 0x209882a6928686a59075986486547083857382738073875390728072874253427032327174515341702132707120312043a8a384328472547154708382737492809243728742327082a943a88065a38498647254827374924372605287427042506190413270))).map Grid.toRows)
private def box36647_15_gram150_run24 : Option (Grid 11) := box36647_15_gram150_run24Rows.map Grid.ofRows
private theorem box36647_15_gram150_run24_eq : (box36647_15_gram150_run16.bind (run row36647Orientation.signs 8 0x209882a6928686a59075986486547083857382738073875390728072874253427032327174515341702132707120312043a8a384328472547154708382737492809243728742327082a943a88065a38498647254827374924372605287427042506190413270)) = box36647_15_gram150_run24 := by decide +kernel

private def box36647_15_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram150_run24.bind (run row36647Orientation.signs 8 0x209882a6928686a59075986486547083857382738073875390728072874253427032327174515341702132707120312043a8a384328472547154708382737492809243728742327082a943a88065a384986472548273))).map Grid.toRows)
private def box36647_15_gram150_run32 : Option (Grid 11) := box36647_15_gram150_run32Rows.map Grid.ofRows
private theorem box36647_15_gram150_run32_eq : (box36647_15_gram150_run24.bind (run row36647Orientation.signs 8 0x209882a6928686a59075986486547083857382738073875390728072874253427032327174515341702132707120312043a8a384328472547154708382737492809243728742327082a943a88065a384986472548273)) = box36647_15_gram150_run32 := by decide +kernel

private def box36647_15_gram150_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram150_run32.bind (run row36647Orientation.signs 8 0x209882a6928686a59075986486547083857382738073875390728072874253427032327174515341702132707120312043a8a384328472547154708382737492809243728742))).map Grid.toRows)
private def box36647_15_gram150_run40 : Option (Grid 11) := box36647_15_gram150_run40Rows.map Grid.ofRows
private theorem box36647_15_gram150_run40_eq : (box36647_15_gram150_run32.bind (run row36647Orientation.signs 8 0x209882a6928686a59075986486547083857382738073875390728072874253427032327174515341702132707120312043a8a384328472547154708382737492809243728742)) = box36647_15_gram150_run40 := by decide +kernel

private def box36647_15_gram150_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram150_run40.bind (run row36647Orientation.signs 8 0x209882a6928686a59075986486547083857382738073875390728072874253427032327174515341702132707120312043a8a3843284))).map Grid.toRows)
private def box36647_15_gram150_run48 : Option (Grid 11) := box36647_15_gram150_run48Rows.map Grid.ofRows
private theorem box36647_15_gram150_run48_eq : (box36647_15_gram150_run40.bind (run row36647Orientation.signs 8 0x209882a6928686a59075986486547083857382738073875390728072874253427032327174515341702132707120312043a8a3843284)) = box36647_15_gram150_run48 := by decide +kernel

private def box36647_15_gram150_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram150_run48.bind (run row36647Orientation.signs 8 0x209882a6928686a5907598648654708385738273807387539072807287425342703232717451))).map Grid.toRows)
private def box36647_15_gram150_run56 : Option (Grid 11) := box36647_15_gram150_run56Rows.map Grid.ofRows
private theorem box36647_15_gram150_run56_eq : (box36647_15_gram150_run48.bind (run row36647Orientation.signs 8 0x209882a6928686a5907598648654708385738273807387539072807287425342703232717451)) = box36647_15_gram150_run56 := by decide +kernel

private def box36647_15_gram150_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram150_run56.bind (run row36647Orientation.signs 8 0x209882a6928686a59075986486547083857382738073))).map Grid.toRows)
private def box36647_15_gram150_run64 : Option (Grid 11) := box36647_15_gram150_run64Rows.map Grid.ofRows
private theorem box36647_15_gram150_run64_eq : (box36647_15_gram150_run56.bind (run row36647Orientation.signs 8 0x209882a6928686a59075986486547083857382738073)) = box36647_15_gram150_run64 := by decide +kernel

private def box36647_15_gram150_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram150_run64.bind (run row36647Orientation.signs 3 0x209882a69286))).map Grid.toRows)
private def box36647_15_gram150_run72 : Option (Grid 11) := box36647_15_gram150_run72Rows.map Grid.ofRows
private theorem box36647_15_gram150_run72_eq : (box36647_15_gram150_run64.bind (run row36647Orientation.signs 3 0x209882a69286)) = box36647_15_gram150_run72 := by decide +kernel

private theorem box36647_15_gram150_run : box36647_15_gram149_left.bind (run row36647Orientation.signs 75 0x209882a6928686a59075986486547083857382738073875390728072874253427032327174515341702132707120312043a8a384328472547154708382737492809243728742327082a943a88065a3849864725482737492437260528742704250619041327043a885a682a686a4a96492547254a4527042405150217495a465a2654265216595648564916472546154749261526052) = box36647_15_gram150_run72 :=
  run_from_eq row36647Orientation.signs 8 67 0x209882a6928686a59075986486547083857382738073875390728072874253427032327174515341702132707120312043a8a384328472547154708382737492809243728742327082a943a88065a3849864725482737492437260528742704250619041327043a885a682a686a4a96492547254a4527042405150217495a465a2654265216595648564916472546154749261526052 box36647_15_gram150_run0_eq (run_from_eq row36647Orientation.signs 8 59 0x209882a6928686a59075986486547083857382738073875390728072874253427032327174515341702132707120312043a8a384328472547154708382737492809243728742327082a943a88065a3849864725482737492437260528742704250619041327043a885a682a686a4a96492547254a4527042405150217495a465a26542652165 box36647_15_gram150_run8_eq (run_from_eq row36647Orientation.signs 8 51 0x209882a6928686a59075986486547083857382738073875390728072874253427032327174515341702132707120312043a8a384328472547154708382737492809243728742327082a943a88065a3849864725482737492437260528742704250619041327043a885a682a686a4a96492547254a452 box36647_15_gram150_run16_eq (run_from_eq row36647Orientation.signs 8 43 0x209882a6928686a59075986486547083857382738073875390728072874253427032327174515341702132707120312043a8a384328472547154708382737492809243728742327082a943a88065a38498647254827374924372605287427042506190413270 box36647_15_gram150_run24_eq (run_from_eq row36647Orientation.signs 8 35 0x209882a6928686a59075986486547083857382738073875390728072874253427032327174515341702132707120312043a8a384328472547154708382737492809243728742327082a943a88065a384986472548273 box36647_15_gram150_run32_eq (run_from_eq row36647Orientation.signs 8 27 0x209882a6928686a59075986486547083857382738073875390728072874253427032327174515341702132707120312043a8a384328472547154708382737492809243728742 box36647_15_gram150_run40_eq (run_from_eq row36647Orientation.signs 8 19 0x209882a6928686a59075986486547083857382738073875390728072874253427032327174515341702132707120312043a8a3843284 box36647_15_gram150_run48_eq (run_from_eq row36647Orientation.signs 8 11 0x209882a6928686a5907598648654708385738273807387539072807287425342703232717451 box36647_15_gram150_run56_eq (run_from_eq row36647Orientation.signs 8 3 0x209882a6928686a59075986486547083857382738073 box36647_15_gram150_run64_eq (box36647_15_gram150_run72_eq)))))))))

def box36647_15_gram150 : Tree 11 := .close 75 0x209882a6928686a59075986486547083857382738073875390728072874253427032327174515341702132707120312043a8a384328472547154708382737492809243728742327082a943a88065a3849864725482737492437260528742704250619041327043a885a682a686a4a96492547254a4527042405150217495a465a2654265216595648564916472546154749261526052
private theorem box36647_15_gram150_checked : box36647_15_gram150.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram149_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram150_run (by decide +kernel)

private def box36647_15_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram149_right.bind (run row36647Orientation.signs 8 0x52a6a28686a5865485738273874274515341327082307120312043a8a38432847254715470838273749243728742327082a980a943a8a384986472547083827374924372874290a1a061904182a980a943a885a682a6806586a4a96498649254725491547492a452605286a190a1a061506140519041a021502185a621a67495a465a2654265a16581949564916461546152a0526052))).map Grid.toRows)
private def box36647_15_gram151_run0 : Option (Grid 11) := box36647_15_gram151_run0Rows.map Grid.ofRows
private theorem box36647_15_gram151_run0_eq : (box36647_15_gram149_right.bind (run row36647Orientation.signs 8 0x52a6a28686a5865485738273874274515341327082307120312043a8a38432847254715470838273749243728742327082a980a943a8a384986472547083827374924372874290a1a061904182a980a943a885a682a6806586a4a96498649254725491547492a452605286a190a1a061506140519041a021502185a621a67495a465a2654265a16581949564916461546152a0526052)) = box36647_15_gram151_run0 := by decide +kernel

private def box36647_15_gram151_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram151_run0.bind (run row36647Orientation.signs 8 0x52a6a28686a5865485738273874274515341327082307120312043a8a38432847254715470838273749243728742327082a980a943a8a384986472547083827374924372874290a1a061904182a980a943a885a682a6806586a4a96498649254725491547492a452605286a190a1a061506140519041a021502185a621a67495a465a2654265))).map Grid.toRows)
private def box36647_15_gram151_run8 : Option (Grid 11) := box36647_15_gram151_run8Rows.map Grid.ofRows
private theorem box36647_15_gram151_run8_eq : (box36647_15_gram151_run0.bind (run row36647Orientation.signs 8 0x52a6a28686a5865485738273874274515341327082307120312043a8a38432847254715470838273749243728742327082a980a943a8a384986472547083827374924372874290a1a061904182a980a943a885a682a6806586a4a96498649254725491547492a452605286a190a1a061506140519041a021502185a621a67495a465a2654265)) = box36647_15_gram151_run8 := by decide +kernel

private def box36647_15_gram151_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram151_run8.bind (run row36647Orientation.signs 8 0x52a6a28686a5865485738273874274515341327082307120312043a8a38432847254715470838273749243728742327082a980a943a8a384986472547083827374924372874290a1a061904182a980a943a885a682a6806586a4a96498649254725491547492a452605286a190a1a061506140519041))).map Grid.toRows)
private def box36647_15_gram151_run16 : Option (Grid 11) := box36647_15_gram151_run16Rows.map Grid.ofRows
private theorem box36647_15_gram151_run16_eq : (box36647_15_gram151_run8.bind (run row36647Orientation.signs 8 0x52a6a28686a5865485738273874274515341327082307120312043a8a38432847254715470838273749243728742327082a980a943a8a384986472547083827374924372874290a1a061904182a980a943a885a682a6806586a4a96498649254725491547492a452605286a190a1a061506140519041)) = box36647_15_gram151_run16 := by decide +kernel

private def box36647_15_gram151_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram151_run16.bind (run row36647Orientation.signs 8 0x52a6a28686a5865485738273874274515341327082307120312043a8a38432847254715470838273749243728742327082a980a943a8a384986472547083827374924372874290a1a061904182a980a943a885a682a6806586a4a96498649254725491547492))).map Grid.toRows)
private def box36647_15_gram151_run24 : Option (Grid 11) := box36647_15_gram151_run24Rows.map Grid.ofRows
private theorem box36647_15_gram151_run24_eq : (box36647_15_gram151_run16.bind (run row36647Orientation.signs 8 0x52a6a28686a5865485738273874274515341327082307120312043a8a38432847254715470838273749243728742327082a980a943a8a384986472547083827374924372874290a1a061904182a980a943a885a682a6806586a4a96498649254725491547492)) = box36647_15_gram151_run24 := by decide +kernel

private def box36647_15_gram151_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram151_run24.bind (run row36647Orientation.signs 8 0x52a6a28686a5865485738273874274515341327082307120312043a8a38432847254715470838273749243728742327082a980a943a8a384986472547083827374924372874290a1a061904182a980a943a885a682a6))).map Grid.toRows)
private def box36647_15_gram151_run32 : Option (Grid 11) := box36647_15_gram151_run32Rows.map Grid.ofRows
private theorem box36647_15_gram151_run32_eq : (box36647_15_gram151_run24.bind (run row36647Orientation.signs 8 0x52a6a28686a5865485738273874274515341327082307120312043a8a38432847254715470838273749243728742327082a980a943a8a384986472547083827374924372874290a1a061904182a980a943a885a682a6)) = box36647_15_gram151_run32 := by decide +kernel

private def box36647_15_gram151_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram151_run32.bind (run row36647Orientation.signs 8 0x52a6a28686a5865485738273874274515341327082307120312043a8a38432847254715470838273749243728742327082a980a943a8a3849864725470838273749243728742))).map Grid.toRows)
private def box36647_15_gram151_run40 : Option (Grid 11) := box36647_15_gram151_run40Rows.map Grid.ofRows
private theorem box36647_15_gram151_run40_eq : (box36647_15_gram151_run32.bind (run row36647Orientation.signs 8 0x52a6a28686a5865485738273874274515341327082307120312043a8a38432847254715470838273749243728742327082a980a943a8a3849864725470838273749243728742)) = box36647_15_gram151_run40 := by decide +kernel

private def box36647_15_gram151_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram151_run40.bind (run row36647Orientation.signs 8 0x52a6a28686a5865485738273874274515341327082307120312043a8a38432847254715470838273749243728742327082a980a943a8))).map Grid.toRows)
private def box36647_15_gram151_run48 : Option (Grid 11) := box36647_15_gram151_run48Rows.map Grid.ofRows
private theorem box36647_15_gram151_run48_eq : (box36647_15_gram151_run40.bind (run row36647Orientation.signs 8 0x52a6a28686a5865485738273874274515341327082307120312043a8a38432847254715470838273749243728742327082a980a943a8)) = box36647_15_gram151_run48 := by decide +kernel

private def box36647_15_gram151_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram151_run48.bind (run row36647Orientation.signs 8 0x52a6a28686a5865485738273874274515341327082307120312043a8a3843284725471547083))).map Grid.toRows)
private def box36647_15_gram151_run56 : Option (Grid 11) := box36647_15_gram151_run56Rows.map Grid.ofRows
private theorem box36647_15_gram151_run56_eq : (box36647_15_gram151_run48.bind (run row36647Orientation.signs 8 0x52a6a28686a5865485738273874274515341327082307120312043a8a3843284725471547083)) = box36647_15_gram151_run56 := by decide +kernel

private def box36647_15_gram151_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram151_run56.bind (run row36647Orientation.signs 8 0x52a6a28686a586548573827387427451534132708230))).map Grid.toRows)
private def box36647_15_gram151_run64 : Option (Grid 11) := box36647_15_gram151_run64Rows.map Grid.ofRows
private theorem box36647_15_gram151_run64_eq : (box36647_15_gram151_run56.bind (run row36647Orientation.signs 8 0x52a6a28686a586548573827387427451534132708230)) = box36647_15_gram151_run64 := by decide +kernel

private def box36647_15_gram151_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram151_run64.bind (run row36647Orientation.signs 3 0x52a6a28686a5))).map Grid.toRows)
private def box36647_15_gram151_run72 : Option (Grid 11) := box36647_15_gram151_run72Rows.map Grid.ofRows
private theorem box36647_15_gram151_run72_eq : (box36647_15_gram151_run64.bind (run row36647Orientation.signs 3 0x52a6a28686a5)) = box36647_15_gram151_run72 := by decide +kernel

private theorem box36647_15_gram151_run : box36647_15_gram149_right.bind (run row36647Orientation.signs 75 0x52a6a28686a5865485738273874274515341327082307120312043a8a38432847254715470838273749243728742327082a980a943a8a384986472547083827374924372874290a1a061904182a980a943a885a682a6806586a4a96498649254725491547492a452605286a190a1a061506140519041a021502185a621a67495a465a2654265a16581949564916461546152a0526052) = box36647_15_gram151_run72 :=
  run_from_eq row36647Orientation.signs 8 67 0x52a6a28686a5865485738273874274515341327082307120312043a8a38432847254715470838273749243728742327082a980a943a8a384986472547083827374924372874290a1a061904182a980a943a885a682a6806586a4a96498649254725491547492a452605286a190a1a061506140519041a021502185a621a67495a465a2654265a16581949564916461546152a0526052 box36647_15_gram151_run0_eq (run_from_eq row36647Orientation.signs 8 59 0x52a6a28686a5865485738273874274515341327082307120312043a8a38432847254715470838273749243728742327082a980a943a8a384986472547083827374924372874290a1a061904182a980a943a885a682a6806586a4a96498649254725491547492a452605286a190a1a061506140519041a021502185a621a67495a465a2654265 box36647_15_gram151_run8_eq (run_from_eq row36647Orientation.signs 8 51 0x52a6a28686a5865485738273874274515341327082307120312043a8a38432847254715470838273749243728742327082a980a943a8a384986472547083827374924372874290a1a061904182a980a943a885a682a6806586a4a96498649254725491547492a452605286a190a1a061506140519041 box36647_15_gram151_run16_eq (run_from_eq row36647Orientation.signs 8 43 0x52a6a28686a5865485738273874274515341327082307120312043a8a38432847254715470838273749243728742327082a980a943a8a384986472547083827374924372874290a1a061904182a980a943a885a682a6806586a4a96498649254725491547492 box36647_15_gram151_run24_eq (run_from_eq row36647Orientation.signs 8 35 0x52a6a28686a5865485738273874274515341327082307120312043a8a38432847254715470838273749243728742327082a980a943a8a384986472547083827374924372874290a1a061904182a980a943a885a682a6 box36647_15_gram151_run32_eq (run_from_eq row36647Orientation.signs 8 27 0x52a6a28686a5865485738273874274515341327082307120312043a8a38432847254715470838273749243728742327082a980a943a8a3849864725470838273749243728742 box36647_15_gram151_run40_eq (run_from_eq row36647Orientation.signs 8 19 0x52a6a28686a5865485738273874274515341327082307120312043a8a38432847254715470838273749243728742327082a980a943a8 box36647_15_gram151_run48_eq (run_from_eq row36647Orientation.signs 8 11 0x52a6a28686a5865485738273874274515341327082307120312043a8a3843284725471547083 box36647_15_gram151_run56_eq (run_from_eq row36647Orientation.signs 8 3 0x52a6a28686a586548573827387427451534132708230 box36647_15_gram151_run64_eq (box36647_15_gram151_run72_eq)))))))))

def box36647_15_gram151 : Tree 11 := .close 75 0x52a6a28686a5865485738273874274515341327082307120312043a8a38432847254715470838273749243728742327082a980a943a8a384986472547083827374924372874290a1a061904182a980a943a885a682a6806586a4a96498649254725491547492a452605286a190a1a061506140519041a021502185a621a67495a465a2654265a16581949564916461546152a0526052
private theorem box36647_15_gram151_checked : box36647_15_gram151.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram149_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram151_run (by decide +kernel)

def box36647_15_gram149 : Tree 11 := .split 9 0x86a49254725491547495a465869498649564 5 6 (90587810997658) box36647_15_gram150 box36647_15_gram151
private theorem box36647_15_gram149_checked : box36647_15_gram149.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram148_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram149_run box36647_15_gram149_left_eq box36647_15_gram149_right_eq box36647_15_gram150_checked box36647_15_gram151_checked

private def box36647_15_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram148_right.bind (run row36647Orientation.signs 8 0x73212130312032103176638432847654725471546154215482737492637243726152874276423270312082a943a8a96498649264765472547492704240515021a265426586a49264925472542154a452654282a6749542659564))).map Grid.toRows)
private def box36647_15_gram152_run0 : Option (Grid 11) := box36647_15_gram152_run0Rows.map Grid.ofRows
private theorem box36647_15_gram152_run0_eq : (box36647_15_gram148_right.bind (run row36647Orientation.signs 8 0x73212130312032103176638432847654725471546154215482737492637243726152874276423270312082a943a8a96498649264765472547492704240515021a265426586a49264925472542154a452654282a6749542659564)) = box36647_15_gram152_run0 := by decide +kernel

private def box36647_15_gram152_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram152_run0.bind (run row36647Orientation.signs 8 0x73212130312032103176638432847654725471546154215482737492637243726152874276423270312082a943a8a96498649264765472547492704240515021a265426586a492649254))).map Grid.toRows)
private def box36647_15_gram152_run8 : Option (Grid 11) := box36647_15_gram152_run8Rows.map Grid.ofRows
private theorem box36647_15_gram152_run8_eq : (box36647_15_gram152_run0.bind (run row36647Orientation.signs 8 0x73212130312032103176638432847654725471546154215482737492637243726152874276423270312082a943a8a96498649264765472547492704240515021a265426586a492649254)) = box36647_15_gram152_run8 := by decide +kernel

private def box36647_15_gram152_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram152_run8.bind (run row36647Orientation.signs 8 0x73212130312032103176638432847654725471546154215482737492637243726152874276423270312082a943a8a96498649264765472547492))).map Grid.toRows)
private def box36647_15_gram152_run16 : Option (Grid 11) := box36647_15_gram152_run16Rows.map Grid.ofRows
private theorem box36647_15_gram152_run16_eq : (box36647_15_gram152_run8.bind (run row36647Orientation.signs 8 0x73212130312032103176638432847654725471546154215482737492637243726152874276423270312082a943a8a96498649264765472547492)) = box36647_15_gram152_run16 := by decide +kernel

private def box36647_15_gram152_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram152_run16.bind (run row36647Orientation.signs 8 0x732121303120321031766384328476547254715461542154827374926372437261528742764232703120))).map Grid.toRows)
private def box36647_15_gram152_run24 : Option (Grid 11) := box36647_15_gram152_run24Rows.map Grid.ofRows
private theorem box36647_15_gram152_run24_eq : (box36647_15_gram152_run16.bind (run row36647Orientation.signs 8 0x732121303120321031766384328476547254715461542154827374926372437261528742764232703120)) = box36647_15_gram152_run24 := by decide +kernel

private def box36647_15_gram152_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram152_run24.bind (run row36647Orientation.signs 8 0x7321213031203210317663843284765472547154615421548273))).map Grid.toRows)
private def box36647_15_gram152_run32 : Option (Grid 11) := box36647_15_gram152_run32Rows.map Grid.ofRows
private theorem box36647_15_gram152_run32_eq : (box36647_15_gram152_run24.bind (run row36647Orientation.signs 8 0x7321213031203210317663843284765472547154615421548273)) = box36647_15_gram152_run32 := by decide +kernel

private def box36647_15_gram152_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram152_run32.bind (run row36647Orientation.signs 5 0x73212130312032103176))).map Grid.toRows)
private def box36647_15_gram152_run40 : Option (Grid 11) := box36647_15_gram152_run40Rows.map Grid.ofRows
private theorem box36647_15_gram152_run40_eq : (box36647_15_gram152_run32.bind (run row36647Orientation.signs 5 0x73212130312032103176)) = box36647_15_gram152_run40 := by decide +kernel

private theorem box36647_15_gram152_run : box36647_15_gram148_right.bind (run row36647Orientation.signs 45 0x73212130312032103176638432847654725471546154215482737492637243726152874276423270312082a943a8a96498649264765472547492704240515021a265426586a49264925472542154a452654282a6749542659564) = box36647_15_gram152_run40 :=
  run_from_eq row36647Orientation.signs 8 37 0x73212130312032103176638432847654725471546154215482737492637243726152874276423270312082a943a8a96498649264765472547492704240515021a265426586a49264925472542154a452654282a6749542659564 box36647_15_gram152_run0_eq (run_from_eq row36647Orientation.signs 8 29 0x73212130312032103176638432847654725471546154215482737492637243726152874276423270312082a943a8a96498649264765472547492704240515021a265426586a492649254 box36647_15_gram152_run8_eq (run_from_eq row36647Orientation.signs 8 21 0x73212130312032103176638432847654725471546154215482737492637243726152874276423270312082a943a8a96498649264765472547492 box36647_15_gram152_run16_eq (run_from_eq row36647Orientation.signs 8 13 0x732121303120321031766384328476547254715461542154827374926372437261528742764232703120 box36647_15_gram152_run24_eq (run_from_eq row36647Orientation.signs 8 5 0x7321213031203210317663843284765472547154615421548273 box36647_15_gram152_run32_eq (box36647_15_gram152_run40_eq)))))

def box36647_15_gram152 : Tree 11 := .close 45 0x73212130312032103176638432847654725471546154215482737492637243726152874276423270312082a943a8a96498649264765472547492704240515021a265426586a49264925472542154a452654282a6749542659564
private theorem box36647_15_gram152_checked : box36647_15_gram152.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram148_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram152_run (by decide +kernel)

def box36647_15_gram148 : Tree 11 := .split 6 0x405150212154426521654251 4 6 (-164259653656738) box36647_15_gram149 box36647_15_gram152
private theorem box36647_15_gram148_checked : box36647_15_gram148.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram147_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram148_run box36647_15_gram148_left_eq box36647_15_gram148_right_eq box36647_15_gram149_checked box36647_15_gram152_checked

private def box36647_15_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram147_right.bind (run row36647Orientation.signs 7 0x40515021a4654265216561544251))).map Grid.toRows)
private def box36647_15_gram153_run0 : Option (Grid 11) := box36647_15_gram153_run0Rows.map Grid.ofRows
private theorem box36647_15_gram153_run0_eq : (box36647_15_gram147_right.bind (run row36647Orientation.signs 7 0x40515021a4654265216561544251)) = box36647_15_gram153_run0 := by decide +kernel

private theorem box36647_15_gram153_run : box36647_15_gram147_right.bind (run row36647Orientation.signs 7 0x40515021a4654265216561544251) = box36647_15_gram153_run0 :=
  box36647_15_gram153_run0_eq

private def box36647_15_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram153_run0 0 0 5 6 (90587810997658) false).map Grid.toRows)
private def box36647_15_gram153_left : Option (Grid 11) := box36647_15_gram153_leftRows.map Grid.ofRows
private theorem box36647_15_gram153_left_eq : splitChild? row36647Orientation.signs box36647_15_gram153_run0 0 0 5 6 (90587810997658) false = box36647_15_gram153_left := by decide +kernel

private def box36647_15_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram153_run0 0 0 5 6 (90587810997658) true).map Grid.toRows)
private def box36647_15_gram153_right : Option (Grid 11) := box36647_15_gram153_rightRows.map Grid.ofRows
private theorem box36647_15_gram153_right_eq : splitChild? row36647Orientation.signs box36647_15_gram153_run0 0 0 5 6 (90587810997658) true = box36647_15_gram153_right := by decide +kernel

private def box36647_15_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram153_left.bind (run row36647Orientation.signs 8 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120312080a943a8a3843284725471547083827380737492437287428542405190417021327080a972547154708382737492a052874282a980a980659864925472549154749285425061904182a943a886a48694a964986495649164925472549154a062a4526452a05260524051502182a67495a265426521659564615464526152))).map Grid.toRows)
private def box36647_15_gram154_run0 : Option (Grid 11) := box36647_15_gram154_run0Rows.map Grid.ofRows
private theorem box36647_15_gram154_run0_eq : (box36647_15_gram153_left.bind (run row36647Orientation.signs 8 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120312080a943a8a3843284725471547083827380737492437287428542405190417021327080a972547154708382737492a052874282a980a980659864925472549154749285425061904182a943a886a48694a964986495649164925472549154a062a4526452a05260524051502182a67495a265426521659564615464526152)) = box36647_15_gram154_run0 := by decide +kernel

private def box36647_15_gram154_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram154_run0.bind (run row36647Orientation.signs 8 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120312080a943a8a3843284725471547083827380737492437287428542405190417021327080a972547154708382737492a052874282a980a980659864925472549154749285425061904182a943a886a48694a964986495649164925472549154a062a4526452a05260524051502182a6))).map Grid.toRows)
private def box36647_15_gram154_run8 : Option (Grid 11) := box36647_15_gram154_run8Rows.map Grid.ofRows
private theorem box36647_15_gram154_run8_eq : (box36647_15_gram154_run0.bind (run row36647Orientation.signs 8 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120312080a943a8a3843284725471547083827380737492437287428542405190417021327080a972547154708382737492a052874282a980a980659864925472549154749285425061904182a943a886a48694a964986495649164925472549154a062a4526452a05260524051502182a6)) = box36647_15_gram154_run8 := by decide +kernel

private def box36647_15_gram154_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram154_run8.bind (run row36647Orientation.signs 8 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120312080a943a8a3843284725471547083827380737492437287428542405190417021327080a972547154708382737492a052874282a980a980659864925472549154749285425061904182a943a886a48694a964986495649164925472549154))).map Grid.toRows)
private def box36647_15_gram154_run16 : Option (Grid 11) := box36647_15_gram154_run16Rows.map Grid.ofRows
private theorem box36647_15_gram154_run16_eq : (box36647_15_gram154_run8.bind (run row36647Orientation.signs 8 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120312080a943a8a3843284725471547083827380737492437287428542405190417021327080a972547154708382737492a052874282a980a980659864925472549154749285425061904182a943a886a48694a964986495649164925472549154)) = box36647_15_gram154_run16 := by decide +kernel

private def box36647_15_gram154_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram154_run16.bind (run row36647Orientation.signs 8 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120312080a943a8a3843284725471547083827380737492437287428542405190417021327080a972547154708382737492a052874282a980a980659864925472549154749285425061904182a943a886a4))).map Grid.toRows)
private def box36647_15_gram154_run24 : Option (Grid 11) := box36647_15_gram154_run24Rows.map Grid.ofRows
private theorem box36647_15_gram154_run24_eq : (box36647_15_gram154_run16.bind (run row36647Orientation.signs 8 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120312080a943a8a3843284725471547083827380737492437287428542405190417021327080a972547154708382737492a052874282a980a980659864925472549154749285425061904182a943a886a4)) = box36647_15_gram154_run24 := by decide +kernel

private def box36647_15_gram154_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram154_run24.bind (run row36647Orientation.signs 8 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120312080a943a8a3843284725471547083827380737492437287428542405190417021327080a972547154708382737492a052874282a980a98065986492547254))).map Grid.toRows)
private def box36647_15_gram154_run32 : Option (Grid 11) := box36647_15_gram154_run32Rows.map Grid.ofRows
private theorem box36647_15_gram154_run32_eq : (box36647_15_gram154_run24.bind (run row36647Orientation.signs 8 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120312080a943a8a3843284725471547083827380737492437287428542405190417021327080a972547154708382737492a052874282a980a98065986492547254)) = box36647_15_gram154_run32 := by decide +kernel

private def box36647_15_gram154_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram154_run32.bind (run row36647Orientation.signs 8 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120312080a943a8a3843284725471547083827380737492437287428542405190417021327080a972547154708382737492))).map Grid.toRows)
private def box36647_15_gram154_run40 : Option (Grid 11) := box36647_15_gram154_run40Rows.map Grid.ofRows
private theorem box36647_15_gram154_run40_eq : (box36647_15_gram154_run32.bind (run row36647Orientation.signs 8 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120312080a943a8a3843284725471547083827380737492437287428542405190417021327080a972547154708382737492)) = box36647_15_gram154_run40 := by decide +kernel

private def box36647_15_gram154_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram154_run40.bind (run row36647Orientation.signs 8 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120312080a943a8a384328472547154708382738073749243728742854240519041))).map Grid.toRows)
private def box36647_15_gram154_run48 : Option (Grid 11) := box36647_15_gram154_run48Rows.map Grid.ofRows
private theorem box36647_15_gram154_run48_eq : (box36647_15_gram154_run40.bind (run row36647Orientation.signs 8 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120312080a943a8a384328472547154708382738073749243728742854240519041)) = box36647_15_gram154_run48 := by decide +kernel

private def box36647_15_gram154_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram154_run48.bind (run row36647Orientation.signs 8 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120312080a943a8a3843284725471547083))).map Grid.toRows)
private def box36647_15_gram154_run56 : Option (Grid 11) := box36647_15_gram154_run56Rows.map Grid.ofRows
private theorem box36647_15_gram154_run56_eq : (box36647_15_gram154_run48.bind (run row36647Orientation.signs 8 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120312080a943a8a3843284725471547083)) = box36647_15_gram154_run56 := by decide +kernel

private def box36647_15_gram154_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram154_run56.bind (run row36647Orientation.signs 8 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120))).map Grid.toRows)
private def box36647_15_gram154_run64 : Option (Grid 11) := box36647_15_gram154_run64Rows.map Grid.ofRows
private theorem box36647_15_gram154_run64_eq : (box36647_15_gram154_run56.bind (run row36647Orientation.signs 8 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120)) = box36647_15_gram154_run64 := by decide +kernel

private def box36647_15_gram154_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram154_run64.bind (run row36647Orientation.signs 8 0x2098928686a582a580a59075a084507486547083857382738073907280724072))).map Grid.toRows)
private def box36647_15_gram154_run72 : Option (Grid 11) := box36647_15_gram154_run72Rows.map Grid.ofRows
private theorem box36647_15_gram154_run72_eq : (box36647_15_gram154_run64.bind (run row36647Orientation.signs 8 0x2098928686a582a580a59075a084507486547083857382738073907280724072)) = box36647_15_gram154_run72 := by decide +kernel

private def box36647_15_gram154_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram154_run72.bind (run row36647Orientation.signs 8 0x2098928686a582a580a59075a0845074))).map Grid.toRows)
private def box36647_15_gram154_run80 : Option (Grid 11) := box36647_15_gram154_run80Rows.map Grid.ofRows
private theorem box36647_15_gram154_run80_eq : (box36647_15_gram154_run72.bind (run row36647Orientation.signs 8 0x2098928686a582a580a59075a0845074)) = box36647_15_gram154_run80 := by decide +kernel

private theorem box36647_15_gram154_run : box36647_15_gram153_left.bind (run row36647Orientation.signs 88 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120312080a943a8a3843284725471547083827380737492437287428542405190417021327080a972547154708382737492a052874282a980a980659864925472549154749285425061904182a943a886a48694a964986495649164925472549154a062a4526452a05260524051502182a67495a265426521659564615464526152) = box36647_15_gram154_run80 :=
  run_from_eq row36647Orientation.signs 8 80 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120312080a943a8a3843284725471547083827380737492437287428542405190417021327080a972547154708382737492a052874282a980a980659864925472549154749285425061904182a943a886a48694a964986495649164925472549154a062a4526452a05260524051502182a67495a265426521659564615464526152 box36647_15_gram154_run0_eq (run_from_eq row36647Orientation.signs 8 72 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120312080a943a8a3843284725471547083827380737492437287428542405190417021327080a972547154708382737492a052874282a980a980659864925472549154749285425061904182a943a886a48694a964986495649164925472549154a062a4526452a05260524051502182a6 box36647_15_gram154_run8_eq (run_from_eq row36647Orientation.signs 8 64 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120312080a943a8a3843284725471547083827380737492437287428542405190417021327080a972547154708382737492a052874282a980a980659864925472549154749285425061904182a943a886a48694a964986495649164925472549154 box36647_15_gram154_run16_eq (run_from_eq row36647Orientation.signs 8 56 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120312080a943a8a3843284725471547083827380737492437287428542405190417021327080a972547154708382737492a052874282a980a980659864925472549154749285425061904182a943a886a4 box36647_15_gram154_run24_eq (run_from_eq row36647Orientation.signs 8 48 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120312080a943a8a3843284725471547083827380737492437287428542405190417021327080a972547154708382737492a052874282a980a98065986492547254 box36647_15_gram154_run32_eq (run_from_eq row36647Orientation.signs 8 40 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120312080a943a8a3843284725471547083827380737492437287428542405190417021327080a972547154708382737492 box36647_15_gram154_run40_eq (run_from_eq row36647Orientation.signs 8 32 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120312080a943a8a384328472547154708382738073749243728742854240519041 box36647_15_gram154_run48_eq (run_from_eq row36647Orientation.signs 8 24 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120312080a943a8a3843284725471547083 box36647_15_gram154_run56_eq (run_from_eq row36647Orientation.signs 8 16 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120 box36647_15_gram154_run64_eq (run_from_eq row36647Orientation.signs 8 8 0x2098928686a582a580a59075a084507486547083857382738073907280724072 box36647_15_gram154_run72_eq (box36647_15_gram154_run80_eq))))))))))

def box36647_15_gram154 : Tree 11 := .close 88 0x2098928686a582a580a59075a08450748654708385738273807390728072407298428742534190417021327082307120312080a943a8a3843284725471547083827380737492437287428542405190417021327080a972547154708382737492a052874282a980a980659864925472549154749285425061904182a943a886a48694a964986495649164925472549154a062a4526452a05260524051502182a67495a265426521659564615464526152
private theorem box36647_15_gram154_checked : box36647_15_gram154.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram153_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram154_run (by decide +kernel)

private def box36647_15_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram153_right.bind (run row36647Orientation.signs 8 0x907550747083807374928742704280614051954190415021821080a982a642a681a621a67495a265a165806586a486948194a964986495649164925472549154615490547492a45264526152a052605290a14051954165419041a021502121a67495a2654265a16586a48694a96495649164615464526152a052))).map Grid.toRows)
private def box36647_15_gram155_run0 : Option (Grid 11) := box36647_15_gram155_run0Rows.map Grid.ofRows
private theorem box36647_15_gram155_run0_eq : (box36647_15_gram153_right.bind (run row36647Orientation.signs 8 0x907550747083807374928742704280614051954190415021821080a982a642a681a621a67495a265a165806586a486948194a964986495649164925472549154615490547492a45264526152a052605290a14051954165419041a021502121a67495a2654265a16586a48694a96495649164615464526152a052)) = box36647_15_gram155_run0 := by decide +kernel

private def box36647_15_gram155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram155_run0.bind (run row36647Orientation.signs 8 0x907550747083807374928742704280614051954190415021821080a982a642a681a621a67495a265a165806586a486948194a964986495649164925472549154615490547492a45264526152a052605290a14051954165419041a021502121a67495a2654265a16586a4))).map Grid.toRows)
private def box36647_15_gram155_run8 : Option (Grid 11) := box36647_15_gram155_run8Rows.map Grid.ofRows
private theorem box36647_15_gram155_run8_eq : (box36647_15_gram155_run0.bind (run row36647Orientation.signs 8 0x907550747083807374928742704280614051954190415021821080a982a642a681a621a67495a265a165806586a486948194a964986495649164925472549154615490547492a45264526152a052605290a14051954165419041a021502121a67495a2654265a16586a4)) = box36647_15_gram155_run8 := by decide +kernel

private def box36647_15_gram155_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram155_run8.bind (run row36647Orientation.signs 8 0x907550747083807374928742704280614051954190415021821080a982a642a681a621a67495a265a165806586a486948194a964986495649164925472549154615490547492a45264526152a052605290a14051954165419041))).map Grid.toRows)
private def box36647_15_gram155_run16 : Option (Grid 11) := box36647_15_gram155_run16Rows.map Grid.ofRows
private theorem box36647_15_gram155_run16_eq : (box36647_15_gram155_run8.bind (run row36647Orientation.signs 8 0x907550747083807374928742704280614051954190415021821080a982a642a681a621a67495a265a165806586a486948194a964986495649164925472549154615490547492a45264526152a052605290a14051954165419041)) = box36647_15_gram155_run16 := by decide +kernel

private def box36647_15_gram155_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram155_run16.bind (run row36647Orientation.signs 8 0x907550747083807374928742704280614051954190415021821080a982a642a681a621a67495a265a165806586a486948194a964986495649164925472549154615490547492a4526452))).map Grid.toRows)
private def box36647_15_gram155_run24 : Option (Grid 11) := box36647_15_gram155_run24Rows.map Grid.ofRows
private theorem box36647_15_gram155_run24_eq : (box36647_15_gram155_run16.bind (run row36647Orientation.signs 8 0x907550747083807374928742704280614051954190415021821080a982a642a681a621a67495a265a165806586a486948194a964986495649164925472549154615490547492a4526452)) = box36647_15_gram155_run24 := by decide +kernel

private def box36647_15_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram155_run24.bind (run row36647Orientation.signs 8 0x907550747083807374928742704280614051954190415021821080a982a642a681a621a67495a265a165806586a486948194a964986495649164))).map Grid.toRows)
private def box36647_15_gram155_run32 : Option (Grid 11) := box36647_15_gram155_run32Rows.map Grid.ofRows
private theorem box36647_15_gram155_run32_eq : (box36647_15_gram155_run24.bind (run row36647Orientation.signs 8 0x907550747083807374928742704280614051954190415021821080a982a642a681a621a67495a265a165806586a486948194a964986495649164)) = box36647_15_gram155_run32 := by decide +kernel

private def box36647_15_gram155_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram155_run32.bind (run row36647Orientation.signs 8 0x907550747083807374928742704280614051954190415021821080a982a642a681a621a67495a265a165))).map Grid.toRows)
private def box36647_15_gram155_run40 : Option (Grid 11) := box36647_15_gram155_run40Rows.map Grid.ofRows
private theorem box36647_15_gram155_run40_eq : (box36647_15_gram155_run32.bind (run row36647Orientation.signs 8 0x907550747083807374928742704280614051954190415021821080a982a642a681a621a67495a265a165)) = box36647_15_gram155_run40 := by decide +kernel

private def box36647_15_gram155_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram155_run40.bind (run row36647Orientation.signs 8 0x9075507470838073749287427042806140519541904150218210))).map Grid.toRows)
private def box36647_15_gram155_run48 : Option (Grid 11) := box36647_15_gram155_run48Rows.map Grid.ofRows
private theorem box36647_15_gram155_run48_eq : (box36647_15_gram155_run40.bind (run row36647Orientation.signs 8 0x9075507470838073749287427042806140519541904150218210)) = box36647_15_gram155_run48 := by decide +kernel

private def box36647_15_gram155_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram155_run48.bind (run row36647Orientation.signs 5 0x90755074708380737492))).map Grid.toRows)
private def box36647_15_gram155_run56 : Option (Grid 11) := box36647_15_gram155_run56Rows.map Grid.ofRows
private theorem box36647_15_gram155_run56_eq : (box36647_15_gram155_run48.bind (run row36647Orientation.signs 5 0x90755074708380737492)) = box36647_15_gram155_run56 := by decide +kernel

private theorem box36647_15_gram155_run : box36647_15_gram153_right.bind (run row36647Orientation.signs 61 0x907550747083807374928742704280614051954190415021821080a982a642a681a621a67495a265a165806586a486948194a964986495649164925472549154615490547492a45264526152a052605290a14051954165419041a021502121a67495a2654265a16586a48694a96495649164615464526152a052) = box36647_15_gram155_run56 :=
  run_from_eq row36647Orientation.signs 8 53 0x907550747083807374928742704280614051954190415021821080a982a642a681a621a67495a265a165806586a486948194a964986495649164925472549154615490547492a45264526152a052605290a14051954165419041a021502121a67495a2654265a16586a48694a96495649164615464526152a052 box36647_15_gram155_run0_eq (run_from_eq row36647Orientation.signs 8 45 0x907550747083807374928742704280614051954190415021821080a982a642a681a621a67495a265a165806586a486948194a964986495649164925472549154615490547492a45264526152a052605290a14051954165419041a021502121a67495a2654265a16586a4 box36647_15_gram155_run8_eq (run_from_eq row36647Orientation.signs 8 37 0x907550747083807374928742704280614051954190415021821080a982a642a681a621a67495a265a165806586a486948194a964986495649164925472549154615490547492a45264526152a052605290a14051954165419041 box36647_15_gram155_run16_eq (run_from_eq row36647Orientation.signs 8 29 0x907550747083807374928742704280614051954190415021821080a982a642a681a621a67495a265a165806586a486948194a964986495649164925472549154615490547492a4526452 box36647_15_gram155_run24_eq (run_from_eq row36647Orientation.signs 8 21 0x907550747083807374928742704280614051954190415021821080a982a642a681a621a67495a265a165806586a486948194a964986495649164 box36647_15_gram155_run32_eq (run_from_eq row36647Orientation.signs 8 13 0x907550747083807374928742704280614051954190415021821080a982a642a681a621a67495a265a165 box36647_15_gram155_run40_eq (run_from_eq row36647Orientation.signs 8 5 0x9075507470838073749287427042806140519541904150218210 box36647_15_gram155_run48_eq (box36647_15_gram155_run56_eq)))))))

def box36647_15_gram155 : Tree 11 := .close 61 0x907550747083807374928742704280614051954190415021821080a982a642a681a621a67495a265a165806586a486948194a964986495649164925472549154615490547492a45264526152a052605290a14051954165419041a021502121a67495a2654265a16586a48694a96495649164615464526152a052
private theorem box36647_15_gram155_checked : box36647_15_gram155.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram153_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram155_run (by decide +kernel)

def box36647_15_gram153 : Tree 11 := .split 7 0x40515021a4654265216561544251 5 6 (90587810997658) box36647_15_gram154 box36647_15_gram155
private theorem box36647_15_gram153_checked : box36647_15_gram153.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram147_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram153_run box36647_15_gram153_left_eq box36647_15_gram153_right_eq box36647_15_gram154_checked box36647_15_gram155_checked

def box36647_15_gram147 : Tree 11 := .split 1 0xa265 4 5 (41473249224938) box36647_15_gram148 box36647_15_gram153
private theorem box36647_15_gram147_checked : box36647_15_gram147.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram133_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram147_run box36647_15_gram147_left_eq box36647_15_gram147_right_eq box36647_15_gram148_checked box36647_15_gram153_checked

def box36647_15_gram133 : Tree 11 := .split 8 0xa452425121a642656194915442a69564 5 6 (78309170554478) box36647_15_gram134 box36647_15_gram147
theorem box36647_15_gram133_checked : box36647_15_gram133.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram85_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram133_run box36647_15_gram133_left_eq box36647_15_gram133_right_eq box36647_15_gram134_checked box36647_15_gram147_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
