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
private def box36647_14_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram77_right.bind (run row36647Orientation.signs 8 0xa45221a6426561949154425142a621a661949564))).map Grid.toRows)
private def box36647_14_gram119_run0 : Option (Grid 11) := box36647_14_gram119_run0Rows.map Grid.ofRows
private theorem box36647_14_gram119_run0_eq : (box36647_14_gram77_right.bind (run row36647Orientation.signs 8 0xa45221a6426561949154425142a621a661949564)) = box36647_14_gram119_run0 := by decide +kernel

private def box36647_14_gram119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram119_run0.bind (run row36647Orientation.signs 2 0xa45221a6))).map Grid.toRows)
private def box36647_14_gram119_run8 : Option (Grid 11) := box36647_14_gram119_run8Rows.map Grid.ofRows
private theorem box36647_14_gram119_run8_eq : (box36647_14_gram119_run0.bind (run row36647Orientation.signs 2 0xa45221a6)) = box36647_14_gram119_run8 := by decide +kernel

private theorem box36647_14_gram119_run : box36647_14_gram77_right.bind (run row36647Orientation.signs 10 0xa45221a6426561949154425142a621a661949564) = box36647_14_gram119_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0xa45221a6426561949154425142a621a661949564 box36647_14_gram119_run0_eq (box36647_14_gram119_run8_eq)

private def box36647_14_gram119_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram119_run8 0 0 5 6 (77382656350752) false).map Grid.toRows)
private def box36647_14_gram119_left : Option (Grid 11) := box36647_14_gram119_leftRows.map Grid.ofRows
private theorem box36647_14_gram119_left_eq : splitChild? row36647Orientation.signs box36647_14_gram119_run8 0 0 5 6 (77382656350752) false = box36647_14_gram119_left := by decide +kernel

private def box36647_14_gram119_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram119_run8 0 0 5 6 (77382656350752) true).map Grid.toRows)
private def box36647_14_gram119_right : Option (Grid 11) := box36647_14_gram119_rightRows.map Grid.ofRows
private theorem box36647_14_gram119_right_eq : splitChild? row36647Orientation.signs box36647_14_gram119_run8 0 0 5 6 (77382656350752) true = box36647_14_gram119_right := by decide +kernel

private def box36647_14_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram119_left.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_14_gram120_run0 : Option (Grid 11) := box36647_14_gram120_run0Rows.map Grid.ofRows
private theorem box36647_14_gram120_run0_eq : (box36647_14_gram119_left.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_14_gram120_run0 := by decide +kernel

private theorem box36647_14_gram120_run : box36647_14_gram119_left.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_14_gram120_run0 :=
  box36647_14_gram120_run0_eq

private def box36647_14_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram120_run0 0 0 4 5 (40397740279893) false).map Grid.toRows)
private def box36647_14_gram120_left : Option (Grid 11) := box36647_14_gram120_leftRows.map Grid.ofRows
private theorem box36647_14_gram120_left_eq : splitChild? row36647Orientation.signs box36647_14_gram120_run0 0 0 4 5 (40397740279893) false = box36647_14_gram120_left := by decide +kernel

private def box36647_14_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram120_run0 0 0 4 5 (40397740279893) true).map Grid.toRows)
private def box36647_14_gram120_right : Option (Grid 11) := box36647_14_gram120_rightRows.map Grid.ofRows
private theorem box36647_14_gram120_right_eq : splitChild? row36647Orientation.signs box36647_14_gram120_run0 0 0 4 5 (40397740279893) true = box36647_14_gram120_right := by decide +kernel

private def box36647_14_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram120_left.bind (run row36647Orientation.signs 5 0x40515021426521654251))).map Grid.toRows)
private def box36647_14_gram121_run0 : Option (Grid 11) := box36647_14_gram121_run0Rows.map Grid.ofRows
private theorem box36647_14_gram121_run0_eq : (box36647_14_gram120_left.bind (run row36647Orientation.signs 5 0x40515021426521654251)) = box36647_14_gram121_run0 := by decide +kernel

private theorem box36647_14_gram121_run : box36647_14_gram120_left.bind (run row36647Orientation.signs 5 0x40515021426521654251) = box36647_14_gram121_run0 :=
  box36647_14_gram121_run0_eq

private def box36647_14_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram121_run0 0 0 4 6 (-163680793849423) false).map Grid.toRows)
private def box36647_14_gram121_left : Option (Grid 11) := box36647_14_gram121_leftRows.map Grid.ofRows
private theorem box36647_14_gram121_left_eq : splitChild? row36647Orientation.signs box36647_14_gram121_run0 0 0 4 6 (-163680793849423) false = box36647_14_gram121_left := by decide +kernel

private def box36647_14_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram121_run0 0 0 4 6 (-163680793849423) true).map Grid.toRows)
private def box36647_14_gram121_right : Option (Grid 11) := box36647_14_gram121_rightRows.map Grid.ofRows
private theorem box36647_14_gram121_right_eq : splitChild? row36647Orientation.signs box36647_14_gram121_run0 0 0 4 6 (-163680793849423) true = box36647_14_gram121_right := by decide +kernel

private def box36647_14_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram121_left.bind (run row36647Orientation.signs 8 0x7254749272548273749287423270725482737492874270427254749282a982a598647254749285a686a4a96485649254725491547495a46586949564))).map Grid.toRows)
private def box36647_14_gram122_run0 : Option (Grid 11) := box36647_14_gram122_run0Rows.map Grid.ofRows
private theorem box36647_14_gram122_run0_eq : (box36647_14_gram121_left.bind (run row36647Orientation.signs 8 0x7254749272548273749287423270725482737492874270427254749282a982a598647254749285a686a4a96485649254725491547495a46586949564)) = box36647_14_gram122_run0 := by decide +kernel

private def box36647_14_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram122_run0.bind (run row36647Orientation.signs 8 0x7254749272548273749287423270725482737492874270427254749282a982a598647254749285a686a4a964))).map Grid.toRows)
private def box36647_14_gram122_run8 : Option (Grid 11) := box36647_14_gram122_run8Rows.map Grid.ofRows
private theorem box36647_14_gram122_run8_eq : (box36647_14_gram122_run0.bind (run row36647Orientation.signs 8 0x7254749272548273749287423270725482737492874270427254749282a982a598647254749285a686a4a964)) = box36647_14_gram122_run8 := by decide +kernel

private def box36647_14_gram122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram122_run8.bind (run row36647Orientation.signs 8 0x72547492725482737492874232707254827374928742704272547492))).map Grid.toRows)
private def box36647_14_gram122_run16 : Option (Grid 11) := box36647_14_gram122_run16Rows.map Grid.ofRows
private theorem box36647_14_gram122_run16_eq : (box36647_14_gram122_run8.bind (run row36647Orientation.signs 8 0x72547492725482737492874232707254827374928742704272547492)) = box36647_14_gram122_run16 := by decide +kernel

private def box36647_14_gram122_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram122_run16.bind (run row36647Orientation.signs 6 0x725474927254827374928742))).map Grid.toRows)
private def box36647_14_gram122_run24 : Option (Grid 11) := box36647_14_gram122_run24Rows.map Grid.ofRows
private theorem box36647_14_gram122_run24_eq : (box36647_14_gram122_run16.bind (run row36647Orientation.signs 6 0x725474927254827374928742)) = box36647_14_gram122_run24 := by decide +kernel

private theorem box36647_14_gram122_run : box36647_14_gram121_left.bind (run row36647Orientation.signs 30 0x7254749272548273749287423270725482737492874270427254749282a982a598647254749285a686a4a96485649254725491547495a46586949564) = box36647_14_gram122_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x7254749272548273749287423270725482737492874270427254749282a982a598647254749285a686a4a96485649254725491547495a46586949564 box36647_14_gram122_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x7254749272548273749287423270725482737492874270427254749282a982a598647254749285a686a4a964 box36647_14_gram122_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x72547492725482737492874232707254827374928742704272547492 box36647_14_gram122_run16_eq (box36647_14_gram122_run24_eq)))

private def box36647_14_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram122_run24 0 0 5 6 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram122_left : Option (Grid 11) := box36647_14_gram122_leftRows.map Grid.ofRows
private theorem box36647_14_gram122_left_eq : splitChild? row36647Orientation.signs box36647_14_gram122_run24 0 0 5 6 (65054350993799) false = box36647_14_gram122_left := by decide +kernel

private def box36647_14_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram122_run24 0 0 5 6 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram122_right : Option (Grid 11) := box36647_14_gram122_rightRows.map Grid.ofRows
private theorem box36647_14_gram122_right_eq : splitChild? row36647Orientation.signs box36647_14_gram122_run24 0 0 5 6 (65054350993799) true = box36647_14_gram122_right := by decide +kernel

private def box36647_14_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram122_left.bind (run row36647Orientation.signs 8 0x8073807287427021217071207254715470837492809298428742904182a97496a964986476549254725491548273749287424051502182a9749686a5a465a265426521659564856476546154827374928742))).map Grid.toRows)
private def box36647_14_gram123_run0 : Option (Grid 11) := box36647_14_gram123_run0Rows.map Grid.ofRows
private theorem box36647_14_gram123_run0_eq : (box36647_14_gram122_left.bind (run row36647Orientation.signs 8 0x8073807287427021217071207254715470837492809298428742904182a97496a964986476549254725491548273749287424051502182a9749686a5a465a265426521659564856476546154827374928742)) = box36647_14_gram123_run0 := by decide +kernel

private def box36647_14_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram123_run0.bind (run row36647Orientation.signs 8 0x8073807287427021217071207254715470837492809298428742904182a97496a964986476549254725491548273749287424051502182a9749686a5a465a2654265))).map Grid.toRows)
private def box36647_14_gram123_run8 : Option (Grid 11) := box36647_14_gram123_run8Rows.map Grid.ofRows
private theorem box36647_14_gram123_run8_eq : (box36647_14_gram123_run0.bind (run row36647Orientation.signs 8 0x8073807287427021217071207254715470837492809298428742904182a97496a964986476549254725491548273749287424051502182a9749686a5a465a2654265)) = box36647_14_gram123_run8 := by decide +kernel

private def box36647_14_gram123_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram123_run8.bind (run row36647Orientation.signs 8 0x8073807287427021217071207254715470837492809298428742904182a97496a96498647654925472549154827374928742))).map Grid.toRows)
private def box36647_14_gram123_run16 : Option (Grid 11) := box36647_14_gram123_run16Rows.map Grid.ofRows
private theorem box36647_14_gram123_run16_eq : (box36647_14_gram123_run8.bind (run row36647Orientation.signs 8 0x8073807287427021217071207254715470837492809298428742904182a97496a96498647654925472549154827374928742)) = box36647_14_gram123_run16 := by decide +kernel

private def box36647_14_gram123_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram123_run16.bind (run row36647Orientation.signs 8 0x8073807287427021217071207254715470837492809298428742904182a97496a964))).map Grid.toRows)
private def box36647_14_gram123_run24 : Option (Grid 11) := box36647_14_gram123_run24Rows.map Grid.ofRows
private theorem box36647_14_gram123_run24_eq : (box36647_14_gram123_run16.bind (run row36647Orientation.signs 8 0x8073807287427021217071207254715470837492809298428742904182a97496a964)) = box36647_14_gram123_run24 := by decide +kernel

private def box36647_14_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram123_run24.bind (run row36647Orientation.signs 8 0x807380728742702121707120725471547083))).map Grid.toRows)
private def box36647_14_gram123_run32 : Option (Grid 11) := box36647_14_gram123_run32Rows.map Grid.ofRows
private theorem box36647_14_gram123_run32_eq : (box36647_14_gram123_run24.bind (run row36647Orientation.signs 8 0x807380728742702121707120725471547083)) = box36647_14_gram123_run32 := by decide +kernel

private def box36647_14_gram123_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram123_run32.bind (run row36647Orientation.signs 1 0x8073))).map Grid.toRows)
private def box36647_14_gram123_run40 : Option (Grid 11) := box36647_14_gram123_run40Rows.map Grid.ofRows
private theorem box36647_14_gram123_run40_eq : (box36647_14_gram123_run32.bind (run row36647Orientation.signs 1 0x8073)) = box36647_14_gram123_run40 := by decide +kernel

private theorem box36647_14_gram123_run : box36647_14_gram122_left.bind (run row36647Orientation.signs 41 0x8073807287427021217071207254715470837492809298428742904182a97496a964986476549254725491548273749287424051502182a9749686a5a465a265426521659564856476546154827374928742) = box36647_14_gram123_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x8073807287427021217071207254715470837492809298428742904182a97496a964986476549254725491548273749287424051502182a9749686a5a465a265426521659564856476546154827374928742 box36647_14_gram123_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x8073807287427021217071207254715470837492809298428742904182a97496a964986476549254725491548273749287424051502182a9749686a5a465a2654265 box36647_14_gram123_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x8073807287427021217071207254715470837492809298428742904182a97496a96498647654925472549154827374928742 box36647_14_gram123_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x8073807287427021217071207254715470837492809298428742904182a97496a964 box36647_14_gram123_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x807380728742702121707120725471547083 box36647_14_gram123_run32_eq (box36647_14_gram123_run40_eq)))))

def box36647_14_gram123 : Tree 11 := .close 41 0x8073807287427021217071207254715470837492809298428742904182a97496a964986476549254725491548273749287424051502182a9749686a5a465a265426521659564856476546154827374928742
private theorem box36647_14_gram123_checked : box36647_14_gram123.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram122_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram123_run (by decide +kernel)

private def box36647_14_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram122_right.bind (run row36647Orientation.signs 8 0x207170515021217071205097715470837492809298428742904182a9a96492547254827387424051502182a9a465a265426521656154))).map Grid.toRows)
private def box36647_14_gram124_run0 : Option (Grid 11) := box36647_14_gram124_run0Rows.map Grid.ofRows
private theorem box36647_14_gram124_run0_eq : (box36647_14_gram122_right.bind (run row36647Orientation.signs 8 0x207170515021217071205097715470837492809298428742904182a9a96492547254827387424051502182a9a465a265426521656154)) = box36647_14_gram124_run0 := by decide +kernel

private def box36647_14_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram124_run0.bind (run row36647Orientation.signs 8 0x207170515021217071205097715470837492809298428742904182a9a9649254725482738742))).map Grid.toRows)
private def box36647_14_gram124_run8 : Option (Grid 11) := box36647_14_gram124_run8Rows.map Grid.ofRows
private theorem box36647_14_gram124_run8_eq : (box36647_14_gram124_run0.bind (run row36647Orientation.signs 8 0x207170515021217071205097715470837492809298428742904182a9a9649254725482738742)) = box36647_14_gram124_run8 := by decide +kernel

private def box36647_14_gram124_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram124_run8.bind (run row36647Orientation.signs 8 0x20717051502121707120509771547083749280929842))).map Grid.toRows)
private def box36647_14_gram124_run16 : Option (Grid 11) := box36647_14_gram124_run16Rows.map Grid.ofRows
private theorem box36647_14_gram124_run16_eq : (box36647_14_gram124_run8.bind (run row36647Orientation.signs 8 0x20717051502121707120509771547083749280929842)) = box36647_14_gram124_run16 := by decide +kernel

private def box36647_14_gram124_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram124_run16.bind (run row36647Orientation.signs 3 0x207170515021))).map Grid.toRows)
private def box36647_14_gram124_run24 : Option (Grid 11) := box36647_14_gram124_run24Rows.map Grid.ofRows
private theorem box36647_14_gram124_run24_eq : (box36647_14_gram124_run16.bind (run row36647Orientation.signs 3 0x207170515021)) = box36647_14_gram124_run24 := by decide +kernel

private theorem box36647_14_gram124_run : box36647_14_gram122_right.bind (run row36647Orientation.signs 27 0x207170515021217071205097715470837492809298428742904182a9a96492547254827387424051502182a9a465a265426521656154) = box36647_14_gram124_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x207170515021217071205097715470837492809298428742904182a9a96492547254827387424051502182a9a465a265426521656154 box36647_14_gram124_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x207170515021217071205097715470837492809298428742904182a9a9649254725482738742 box36647_14_gram124_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x20717051502121707120509771547083749280929842 box36647_14_gram124_run16_eq (box36647_14_gram124_run24_eq)))

def box36647_14_gram124 : Tree 11 := .close 27 0x207170515021217071205097715470837492809298428742904182a9a96492547254827387424051502182a9a465a265426521656154
private theorem box36647_14_gram124_checked : box36647_14_gram124.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram122_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram124_run (by decide +kernel)

def box36647_14_gram122 : Tree 11 := .split 30 0x7254749272548273749287423270725482737492874270427254749282a982a598647254749285a686a4a96485649254725491547495a46586949564 5 6 (65054350993799) box36647_14_gram123 box36647_14_gram124
private theorem box36647_14_gram122_checked : box36647_14_gram122.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram121_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram122_run box36647_14_gram122_left_eq box36647_14_gram122_right_eq box36647_14_gram123_checked box36647_14_gram124_checked

private def box36647_14_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram121_right.bind (run row36647Orientation.signs 8 0x8073807287427451702121707120708380738072874270217154708382737492809287427254827374928742904182a982a59864725474924051502186a4a96492649254725421547495a4654265956485649164))).map Grid.toRows)
private def box36647_14_gram125_run0 : Option (Grid 11) := box36647_14_gram125_run0Rows.map Grid.ofRows
private theorem box36647_14_gram125_run0_eq : (box36647_14_gram121_right.bind (run row36647Orientation.signs 8 0x8073807287427451702121707120708380738072874270217154708382737492809287427254827374928742904182a982a59864725474924051502186a4a96492649254725421547495a4654265956485649164)) = box36647_14_gram125_run0 := by decide +kernel

private def box36647_14_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram125_run0.bind (run row36647Orientation.signs 8 0x8073807287427451702121707120708380738072874270217154708382737492809287427254827374928742904182a982a59864725474924051502186a4a96492649254))).map Grid.toRows)
private def box36647_14_gram125_run8 : Option (Grid 11) := box36647_14_gram125_run8Rows.map Grid.ofRows
private theorem box36647_14_gram125_run8_eq : (box36647_14_gram125_run0.bind (run row36647Orientation.signs 8 0x8073807287427451702121707120708380738072874270217154708382737492809287427254827374928742904182a982a59864725474924051502186a4a96492649254)) = box36647_14_gram125_run8 := by decide +kernel

private def box36647_14_gram125_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram125_run8.bind (run row36647Orientation.signs 8 0x8073807287427451702121707120708380738072874270217154708382737492809287427254827374928742904182a982a59864))).map Grid.toRows)
private def box36647_14_gram125_run16 : Option (Grid 11) := box36647_14_gram125_run16Rows.map Grid.ofRows
private theorem box36647_14_gram125_run16_eq : (box36647_14_gram125_run8.bind (run row36647Orientation.signs 8 0x8073807287427451702121707120708380738072874270217154708382737492809287427254827374928742904182a982a59864)) = box36647_14_gram125_run16 := by decide +kernel

private def box36647_14_gram125_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram125_run16.bind (run row36647Orientation.signs 8 0x807380728742745170212170712070838073807287427021715470838273749280928742))).map Grid.toRows)
private def box36647_14_gram125_run24 : Option (Grid 11) := box36647_14_gram125_run24Rows.map Grid.ofRows
private theorem box36647_14_gram125_run24_eq : (box36647_14_gram125_run16.bind (run row36647Orientation.signs 8 0x807380728742745170212170712070838073807287427021715470838273749280928742)) = box36647_14_gram125_run24 := by decide +kernel

private def box36647_14_gram125_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram125_run24.bind (run row36647Orientation.signs 8 0x8073807287427451702121707120708380738072))).map Grid.toRows)
private def box36647_14_gram125_run32 : Option (Grid 11) := box36647_14_gram125_run32Rows.map Grid.ofRows
private theorem box36647_14_gram125_run32_eq : (box36647_14_gram125_run24.bind (run row36647Orientation.signs 8 0x8073807287427451702121707120708380738072)) = box36647_14_gram125_run32 := by decide +kernel

private def box36647_14_gram125_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram125_run32.bind (run row36647Orientation.signs 2 0x80738072))).map Grid.toRows)
private def box36647_14_gram125_run40 : Option (Grid 11) := box36647_14_gram125_run40Rows.map Grid.ofRows
private theorem box36647_14_gram125_run40_eq : (box36647_14_gram125_run32.bind (run row36647Orientation.signs 2 0x80738072)) = box36647_14_gram125_run40 := by decide +kernel

private theorem box36647_14_gram125_run : box36647_14_gram121_right.bind (run row36647Orientation.signs 42 0x8073807287427451702121707120708380738072874270217154708382737492809287427254827374928742904182a982a59864725474924051502186a4a96492649254725421547495a4654265956485649164) = box36647_14_gram125_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x8073807287427451702121707120708380738072874270217154708382737492809287427254827374928742904182a982a59864725474924051502186a4a96492649254725421547495a4654265956485649164 box36647_14_gram125_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x8073807287427451702121707120708380738072874270217154708382737492809287427254827374928742904182a982a59864725474924051502186a4a96492649254 box36647_14_gram125_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x8073807287427451702121707120708380738072874270217154708382737492809287427254827374928742904182a982a59864 box36647_14_gram125_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x807380728742745170212170712070838073807287427021715470838273749280928742 box36647_14_gram125_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x8073807287427451702121707120708380738072 box36647_14_gram125_run32_eq (box36647_14_gram125_run40_eq)))))

def box36647_14_gram125 : Tree 11 := .close 42 0x8073807287427451702121707120708380738072874270217154708382737492809287427254827374928742904182a982a59864725474924051502186a4a96492649254725421547495a4654265956485649164
private theorem box36647_14_gram125_checked : box36647_14_gram125.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram121_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram125_run (by decide +kernel)

def box36647_14_gram121 : Tree 11 := .split 5 0x40515021426521654251 4 6 (-163680793849423) box36647_14_gram122 box36647_14_gram125
private theorem box36647_14_gram121_checked : box36647_14_gram121.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram120_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram121_run box36647_14_gram121_left_eq box36647_14_gram121_right_eq box36647_14_gram122_checked box36647_14_gram125_checked

private def box36647_14_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram120_right.bind (run row36647Orientation.signs 7 0x4051502192542154426595644251))).map Grid.toRows)
private def box36647_14_gram126_run0 : Option (Grid 11) := box36647_14_gram126_run0Rows.map Grid.ofRows
private theorem box36647_14_gram126_run0_eq : (box36647_14_gram120_right.bind (run row36647Orientation.signs 7 0x4051502192542154426595644251)) = box36647_14_gram126_run0 := by decide +kernel

private theorem box36647_14_gram126_run : box36647_14_gram120_right.bind (run row36647Orientation.signs 7 0x4051502192542154426595644251) = box36647_14_gram126_run0 :=
  box36647_14_gram126_run0_eq

private def box36647_14_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram126_run0 0 0 4 6 (-163680793849423) false).map Grid.toRows)
private def box36647_14_gram126_left : Option (Grid 11) := box36647_14_gram126_leftRows.map Grid.ofRows
private theorem box36647_14_gram126_left_eq : splitChild? row36647Orientation.signs box36647_14_gram126_run0 0 0 4 6 (-163680793849423) false = box36647_14_gram126_left := by decide +kernel

private def box36647_14_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram126_run0 0 0 4 6 (-163680793849423) true).map Grid.toRows)
private def box36647_14_gram126_right : Option (Grid 11) := box36647_14_gram126_rightRows.map Grid.ofRows
private theorem box36647_14_gram126_right_eq : splitChild? row36647Orientation.signs box36647_14_gram126_run0 0 0 4 6 (-163680793849423) true = box36647_14_gram126_right := by decide +kernel

private def box36647_14_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram126_left.bind (run row36647Orientation.signs 8 0x725474927254749282a998647254749286a4a964925482a6a46586949564))).map Grid.toRows)
private def box36647_14_gram127_run0 : Option (Grid 11) := box36647_14_gram127_run0Rows.map Grid.ofRows
private theorem box36647_14_gram127_run0_eq : (box36647_14_gram126_left.bind (run row36647Orientation.signs 8 0x725474927254749282a998647254749286a4a964925482a6a46586949564)) = box36647_14_gram127_run0 := by decide +kernel

private def box36647_14_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram127_run0.bind (run row36647Orientation.signs 7 0x725474927254749282a998647254))).map Grid.toRows)
private def box36647_14_gram127_run8 : Option (Grid 11) := box36647_14_gram127_run8Rows.map Grid.ofRows
private theorem box36647_14_gram127_run8_eq : (box36647_14_gram127_run0.bind (run row36647Orientation.signs 7 0x725474927254749282a998647254)) = box36647_14_gram127_run8 := by decide +kernel

private theorem box36647_14_gram127_run : box36647_14_gram126_left.bind (run row36647Orientation.signs 15 0x725474927254749282a998647254749286a4a964925482a6a46586949564) = box36647_14_gram127_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x725474927254749282a998647254749286a4a964925482a6a46586949564 box36647_14_gram127_run0_eq (box36647_14_gram127_run8_eq)

private def box36647_14_gram127_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram127_run8 0 0 5 6 (65054350993799) false).map Grid.toRows)
private def box36647_14_gram127_left : Option (Grid 11) := box36647_14_gram127_leftRows.map Grid.ofRows
private theorem box36647_14_gram127_left_eq : splitChild? row36647Orientation.signs box36647_14_gram127_run8 0 0 5 6 (65054350993799) false = box36647_14_gram127_left := by decide +kernel

private def box36647_14_gram127_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram127_run8 0 0 5 6 (65054350993799) true).map Grid.toRows)
private def box36647_14_gram127_right : Option (Grid 11) := box36647_14_gram127_rightRows.map Grid.ofRows
private theorem box36647_14_gram127_right_eq : splitChild? row36647Orientation.signs box36647_14_gram127_run8 0 0 5 6 (65054350993799) true = box36647_14_gram127_right := by decide +kernel

private def box36647_14_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram127_left.bind (run row36647Orientation.signs 8 0x8073807287427021712082a972547154708382737492809298428742904182a9a964925472549154405240515021a465a2654265216595646154))).map Grid.toRows)
private def box36647_14_gram128_run0 : Option (Grid 11) := box36647_14_gram128_run0Rows.map Grid.ofRows
private theorem box36647_14_gram128_run0_eq : (box36647_14_gram127_left.bind (run row36647Orientation.signs 8 0x8073807287427021712082a972547154708382737492809298428742904182a9a964925472549154405240515021a465a2654265216595646154)) = box36647_14_gram128_run0 := by decide +kernel

private def box36647_14_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram128_run0.bind (run row36647Orientation.signs 8 0x8073807287427021712082a972547154708382737492809298428742904182a9a9649254725491544052))).map Grid.toRows)
private def box36647_14_gram128_run8 : Option (Grid 11) := box36647_14_gram128_run8Rows.map Grid.ofRows
private theorem box36647_14_gram128_run8_eq : (box36647_14_gram128_run0.bind (run row36647Orientation.signs 8 0x8073807287427021712082a972547154708382737492809298428742904182a9a9649254725491544052)) = box36647_14_gram128_run8 := by decide +kernel

private def box36647_14_gram128_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram128_run8.bind (run row36647Orientation.signs 8 0x8073807287427021712082a97254715470838273749280929842))).map Grid.toRows)
private def box36647_14_gram128_run16 : Option (Grid 11) := box36647_14_gram128_run16Rows.map Grid.ofRows
private theorem box36647_14_gram128_run16_eq : (box36647_14_gram128_run8.bind (run row36647Orientation.signs 8 0x8073807287427021712082a97254715470838273749280929842)) = box36647_14_gram128_run16 := by decide +kernel

private def box36647_14_gram128_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram128_run16.bind (run row36647Orientation.signs 5 0x80738072874270217120))).map Grid.toRows)
private def box36647_14_gram128_run24 : Option (Grid 11) := box36647_14_gram128_run24Rows.map Grid.ofRows
private theorem box36647_14_gram128_run24_eq : (box36647_14_gram128_run16.bind (run row36647Orientation.signs 5 0x80738072874270217120)) = box36647_14_gram128_run24 := by decide +kernel

private theorem box36647_14_gram128_run : box36647_14_gram127_left.bind (run row36647Orientation.signs 29 0x8073807287427021712082a972547154708382737492809298428742904182a9a964925472549154405240515021a465a2654265216595646154) = box36647_14_gram128_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x8073807287427021712082a972547154708382737492809298428742904182a9a964925472549154405240515021a465a2654265216595646154 box36647_14_gram128_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x8073807287427021712082a972547154708382737492809298428742904182a9a9649254725491544052 box36647_14_gram128_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x8073807287427021712082a97254715470838273749280929842 box36647_14_gram128_run16_eq (box36647_14_gram128_run24_eq)))

def box36647_14_gram128 : Tree 11 := .close 29 0x8073807287427021712082a972547154708382737492809298428742904182a9a964925472549154405240515021a465a2654265216595646154
private theorem box36647_14_gram128_checked : box36647_14_gram128.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram127_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram128_run (by decide +kernel)

private def box36647_14_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram127_right.bind (run row36647Orientation.signs 8 0x807370827042408180418120821082a980a9a9649264925472548073a062605298428742405190417021502182a9a465a2654265216581949164715461548273749261528742))).map Grid.toRows)
private def box36647_14_gram129_run0 : Option (Grid 11) := box36647_14_gram129_run0Rows.map Grid.ofRows
private theorem box36647_14_gram129_run0_eq : (box36647_14_gram127_right.bind (run row36647Orientation.signs 8 0x807370827042408180418120821082a980a9a9649264925472548073a062605298428742405190417021502182a9a465a2654265216581949164715461548273749261528742)) = box36647_14_gram129_run0 := by decide +kernel

private def box36647_14_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram129_run0.bind (run row36647Orientation.signs 8 0x807370827042408180418120821082a980a9a9649264925472548073a062605298428742405190417021502182a9a465a26542652165))).map Grid.toRows)
private def box36647_14_gram129_run8 : Option (Grid 11) := box36647_14_gram129_run8Rows.map Grid.ofRows
private theorem box36647_14_gram129_run8_eq : (box36647_14_gram129_run0.bind (run row36647Orientation.signs 8 0x807370827042408180418120821082a980a9a9649264925472548073a062605298428742405190417021502182a9a465a26542652165)) = box36647_14_gram129_run8 := by decide +kernel

private def box36647_14_gram129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram129_run8.bind (run row36647Orientation.signs 8 0x807370827042408180418120821082a980a9a9649264925472548073a0626052984287424051))).map Grid.toRows)
private def box36647_14_gram129_run16 : Option (Grid 11) := box36647_14_gram129_run16Rows.map Grid.ofRows
private theorem box36647_14_gram129_run16_eq : (box36647_14_gram129_run8.bind (run row36647Orientation.signs 8 0x807370827042408180418120821082a980a9a9649264925472548073a0626052984287424051)) = box36647_14_gram129_run16 := by decide +kernel

private def box36647_14_gram129_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram129_run16.bind (run row36647Orientation.signs 8 0x807370827042408180418120821082a980a9a9649264))).map Grid.toRows)
private def box36647_14_gram129_run24 : Option (Grid 11) := box36647_14_gram129_run24Rows.map Grid.ofRows
private theorem box36647_14_gram129_run24_eq : (box36647_14_gram129_run16.bind (run row36647Orientation.signs 8 0x807370827042408180418120821082a980a9a9649264)) = box36647_14_gram129_run24 := by decide +kernel

private def box36647_14_gram129_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram129_run24.bind (run row36647Orientation.signs 3 0x807370827042))).map Grid.toRows)
private def box36647_14_gram129_run32 : Option (Grid 11) := box36647_14_gram129_run32Rows.map Grid.ofRows
private theorem box36647_14_gram129_run32_eq : (box36647_14_gram129_run24.bind (run row36647Orientation.signs 3 0x807370827042)) = box36647_14_gram129_run32 := by decide +kernel

private theorem box36647_14_gram129_run : box36647_14_gram127_right.bind (run row36647Orientation.signs 35 0x807370827042408180418120821082a980a9a9649264925472548073a062605298428742405190417021502182a9a465a2654265216581949164715461548273749261528742) = box36647_14_gram129_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x807370827042408180418120821082a980a9a9649264925472548073a062605298428742405190417021502182a9a465a2654265216581949164715461548273749261528742 box36647_14_gram129_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x807370827042408180418120821082a980a9a9649264925472548073a062605298428742405190417021502182a9a465a26542652165 box36647_14_gram129_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x807370827042408180418120821082a980a9a9649264925472548073a0626052984287424051 box36647_14_gram129_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x807370827042408180418120821082a980a9a9649264 box36647_14_gram129_run24_eq (box36647_14_gram129_run32_eq))))

def box36647_14_gram129 : Tree 11 := .close 35 0x807370827042408180418120821082a980a9a9649264925472548073a062605298428742405190417021502182a9a465a2654265216581949164715461548273749261528742
private theorem box36647_14_gram129_checked : box36647_14_gram129.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram127_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram129_run (by decide +kernel)

def box36647_14_gram127 : Tree 11 := .split 15 0x725474927254749282a998647254749286a4a964925482a6a46586949564 5 6 (65054350993799) box36647_14_gram128 box36647_14_gram129
private theorem box36647_14_gram127_checked : box36647_14_gram127.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram126_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram127_run box36647_14_gram127_left_eq box36647_14_gram127_right_eq box36647_14_gram128_checked box36647_14_gram129_checked

private def box36647_14_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram126_right.bind (run row36647Orientation.signs 8 0x7210725471542154708374928092984287429041702182a9a96492649164725471547492a4524051502182a5426521659864856492646154))).map Grid.toRows)
private def box36647_14_gram130_run0 : Option (Grid 11) := box36647_14_gram130_run0Rows.map Grid.ofRows
private theorem box36647_14_gram130_run0_eq : (box36647_14_gram126_right.bind (run row36647Orientation.signs 8 0x7210725471542154708374928092984287429041702182a9a96492649164725471547492a4524051502182a5426521659864856492646154)) = box36647_14_gram130_run0 := by decide +kernel

private def box36647_14_gram130_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram130_run0.bind (run row36647Orientation.signs 8 0x7210725471542154708374928092984287429041702182a9a96492649164725471547492a4524051))).map Grid.toRows)
private def box36647_14_gram130_run8 : Option (Grid 11) := box36647_14_gram130_run8Rows.map Grid.ofRows
private theorem box36647_14_gram130_run8_eq : (box36647_14_gram130_run0.bind (run row36647Orientation.signs 8 0x7210725471542154708374928092984287429041702182a9a96492649164725471547492a4524051)) = box36647_14_gram130_run8 := by decide +kernel

private def box36647_14_gram130_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram130_run8.bind (run row36647Orientation.signs 8 0x7210725471542154708374928092984287429041702182a9))).map Grid.toRows)
private def box36647_14_gram130_run16 : Option (Grid 11) := box36647_14_gram130_run16Rows.map Grid.ofRows
private theorem box36647_14_gram130_run16_eq : (box36647_14_gram130_run8.bind (run row36647Orientation.signs 8 0x7210725471542154708374928092984287429041702182a9)) = box36647_14_gram130_run16 := by decide +kernel

private def box36647_14_gram130_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram130_run16.bind (run row36647Orientation.signs 4 0x7210725471542154))).map Grid.toRows)
private def box36647_14_gram130_run24 : Option (Grid 11) := box36647_14_gram130_run24Rows.map Grid.ofRows
private theorem box36647_14_gram130_run24_eq : (box36647_14_gram130_run16.bind (run row36647Orientation.signs 4 0x7210725471542154)) = box36647_14_gram130_run24 := by decide +kernel

private theorem box36647_14_gram130_run : box36647_14_gram126_right.bind (run row36647Orientation.signs 28 0x7210725471542154708374928092984287429041702182a9a96492649164725471547492a4524051502182a5426521659864856492646154) = box36647_14_gram130_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x7210725471542154708374928092984287429041702182a9a96492649164725471547492a4524051502182a5426521659864856492646154 box36647_14_gram130_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x7210725471542154708374928092984287429041702182a9a96492649164725471547492a4524051 box36647_14_gram130_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x7210725471542154708374928092984287429041702182a9 box36647_14_gram130_run16_eq (box36647_14_gram130_run24_eq)))

def box36647_14_gram130 : Tree 11 := .close 28 0x7210725471542154708374928092984287429041702182a9a96492649164725471547492a4524051502182a5426521659864856492646154
private theorem box36647_14_gram130_checked : box36647_14_gram130.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram126_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram130_run (by decide +kernel)

def box36647_14_gram126 : Tree 11 := .split 7 0x4051502192542154426595644251 4 6 (-163680793849423) box36647_14_gram127 box36647_14_gram130
private theorem box36647_14_gram126_checked : box36647_14_gram126.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram120_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram126_run box36647_14_gram126_left_eq box36647_14_gram126_right_eq box36647_14_gram127_checked box36647_14_gram130_checked

def box36647_14_gram120 : Tree 11 := .split 2 0xa2656152 4 5 (40397740279893) box36647_14_gram121 box36647_14_gram126
private theorem box36647_14_gram120_checked : box36647_14_gram120.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram119_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram120_run box36647_14_gram120_left_eq box36647_14_gram120_right_eq box36647_14_gram121_checked box36647_14_gram126_checked

private def box36647_14_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram119_right.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_14_gram131_run0 : Option (Grid 11) := box36647_14_gram131_run0Rows.map Grid.ofRows
private theorem box36647_14_gram131_run0_eq : (box36647_14_gram119_right.bind (run row36647Orientation.signs 1 0xa265)) = box36647_14_gram131_run0 := by decide +kernel

private theorem box36647_14_gram131_run : box36647_14_gram119_right.bind (run row36647Orientation.signs 1 0xa265) = box36647_14_gram131_run0 :=
  box36647_14_gram131_run0_eq

private def box36647_14_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram131_run0 0 0 4 5 (40397740279893) false).map Grid.toRows)
private def box36647_14_gram131_left : Option (Grid 11) := box36647_14_gram131_leftRows.map Grid.ofRows
private theorem box36647_14_gram131_left_eq : splitChild? row36647Orientation.signs box36647_14_gram131_run0 0 0 4 5 (40397740279893) false = box36647_14_gram131_left := by decide +kernel

private def box36647_14_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram131_run0 0 0 4 5 (40397740279893) true).map Grid.toRows)
private def box36647_14_gram131_right : Option (Grid 11) := box36647_14_gram131_rightRows.map Grid.ofRows
private theorem box36647_14_gram131_right_eq : splitChild? row36647Orientation.signs box36647_14_gram131_run0 0 0 4 5 (40397740279893) true = box36647_14_gram131_right := by decide +kernel

private def box36647_14_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram131_left.bind (run row36647Orientation.signs 7 0x405150212154a465426521654251))).map Grid.toRows)
private def box36647_14_gram132_run0 : Option (Grid 11) := box36647_14_gram132_run0Rows.map Grid.ofRows
private theorem box36647_14_gram132_run0_eq : (box36647_14_gram131_left.bind (run row36647Orientation.signs 7 0x405150212154a465426521654251)) = box36647_14_gram132_run0 := by decide +kernel

private theorem box36647_14_gram132_run : box36647_14_gram131_left.bind (run row36647Orientation.signs 7 0x405150212154a465426521654251) = box36647_14_gram132_run0 :=
  box36647_14_gram132_run0_eq

private def box36647_14_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram132_run0 0 0 4 6 (-163680793849423) false).map Grid.toRows)
private def box36647_14_gram132_left : Option (Grid 11) := box36647_14_gram132_leftRows.map Grid.ofRows
private theorem box36647_14_gram132_left_eq : splitChild? row36647Orientation.signs box36647_14_gram132_run0 0 0 4 6 (-163680793849423) false = box36647_14_gram132_left := by decide +kernel

private def box36647_14_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram132_run0 0 0 4 6 (-163680793849423) true).map Grid.toRows)
private def box36647_14_gram132_right : Option (Grid 11) := box36647_14_gram132_rightRows.map Grid.ofRows
private theorem box36647_14_gram132_right_eq : splitChild? row36647Orientation.signs box36647_14_gram132_run0 0 0 4 6 (-163680793849423) true = box36647_14_gram132_right := by decide +kernel

private def box36647_14_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram132_left.bind (run row36647Orientation.signs 8 0x72547492925472549154749586a48694a96498649564))).map Grid.toRows)
private def box36647_14_gram133_run0 : Option (Grid 11) := box36647_14_gram133_run0Rows.map Grid.ofRows
private theorem box36647_14_gram133_run0_eq : (box36647_14_gram132_left.bind (run row36647Orientation.signs 8 0x72547492925472549154749586a48694a96498649564)) = box36647_14_gram133_run0 := by decide +kernel

private def box36647_14_gram133_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram133_run0.bind (run row36647Orientation.signs 3 0x725474929254))).map Grid.toRows)
private def box36647_14_gram133_run8 : Option (Grid 11) := box36647_14_gram133_run8Rows.map Grid.ofRows
private theorem box36647_14_gram133_run8_eq : (box36647_14_gram133_run0.bind (run row36647Orientation.signs 3 0x725474929254)) = box36647_14_gram133_run8 := by decide +kernel

private theorem box36647_14_gram133_run : box36647_14_gram132_left.bind (run row36647Orientation.signs 11 0x72547492925472549154749586a48694a96498649564) = box36647_14_gram133_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x72547492925472549154749586a48694a96498649564 box36647_14_gram133_run0_eq (box36647_14_gram133_run8_eq)

private def box36647_14_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram133_run8 0 0 5 6 (89710961707705) false).map Grid.toRows)
private def box36647_14_gram133_left : Option (Grid 11) := box36647_14_gram133_leftRows.map Grid.ofRows
private theorem box36647_14_gram133_left_eq : splitChild? row36647Orientation.signs box36647_14_gram133_run8 0 0 5 6 (89710961707705) false = box36647_14_gram133_left := by decide +kernel

private def box36647_14_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram133_run8 0 0 5 6 (89710961707705) true).map Grid.toRows)
private def box36647_14_gram133_right : Option (Grid 11) := box36647_14_gram133_rightRows.map Grid.ofRows
private theorem box36647_14_gram133_right_eq : splitChild? row36647Orientation.signs box36647_14_gram133_run8 0 0 5 6 (89710961707705) true = box36647_14_gram133_right := by decide +kernel

private def box36647_14_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram133_left.bind (run row36647Orientation.signs 8 0x52105097708380738072874282a9986472547083827374928092984287429041327082a9806586a4a9649864925472548273a45260528742704286a150614051502182a985a682a57495a465a2654265a1652165819495648564916472546154749261526052))).map Grid.toRows)
private def box36647_14_gram134_run0 : Option (Grid 11) := box36647_14_gram134_run0Rows.map Grid.ofRows
private theorem box36647_14_gram134_run0_eq : (box36647_14_gram133_left.bind (run row36647Orientation.signs 8 0x52105097708380738072874282a9986472547083827374928092984287429041327082a9806586a4a9649864925472548273a45260528742704286a150614051502182a985a682a57495a465a2654265a1652165819495648564916472546154749261526052)) = box36647_14_gram134_run0 := by decide +kernel

private def box36647_14_gram134_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram134_run0.bind (run row36647Orientation.signs 8 0x52105097708380738072874282a9986472547083827374928092984287429041327082a9806586a4a9649864925472548273a45260528742704286a150614051502182a985a682a57495a465a2654265a16521658194))).map Grid.toRows)
private def box36647_14_gram134_run8 : Option (Grid 11) := box36647_14_gram134_run8Rows.map Grid.ofRows
private theorem box36647_14_gram134_run8_eq : (box36647_14_gram134_run0.bind (run row36647Orientation.signs 8 0x52105097708380738072874282a9986472547083827374928092984287429041327082a9806586a4a9649864925472548273a45260528742704286a150614051502182a985a682a57495a465a2654265a16521658194)) = box36647_14_gram134_run8 := by decide +kernel

private def box36647_14_gram134_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram134_run8.bind (run row36647Orientation.signs 8 0x52105097708380738072874282a9986472547083827374928092984287429041327082a9806586a4a9649864925472548273a45260528742704286a150614051502182a985a6))).map Grid.toRows)
private def box36647_14_gram134_run16 : Option (Grid 11) := box36647_14_gram134_run16Rows.map Grid.ofRows
private theorem box36647_14_gram134_run16_eq : (box36647_14_gram134_run8.bind (run row36647Orientation.signs 8 0x52105097708380738072874282a9986472547083827374928092984287429041327082a9806586a4a9649864925472548273a45260528742704286a150614051502182a985a6)) = box36647_14_gram134_run16 := by decide +kernel

private def box36647_14_gram134_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram134_run16.bind (run row36647Orientation.signs 8 0x52105097708380738072874282a9986472547083827374928092984287429041327082a9806586a4a9649864925472548273a4526052))).map Grid.toRows)
private def box36647_14_gram134_run24 : Option (Grid 11) := box36647_14_gram134_run24Rows.map Grid.ofRows
private theorem box36647_14_gram134_run24_eq : (box36647_14_gram134_run16.bind (run row36647Orientation.signs 8 0x52105097708380738072874282a9986472547083827374928092984287429041327082a9806586a4a9649864925472548273a4526052)) = box36647_14_gram134_run24 := by decide +kernel

private def box36647_14_gram134_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram134_run24.bind (run row36647Orientation.signs 8 0x52105097708380738072874282a9986472547083827374928092984287429041327082a98065))).map Grid.toRows)
private def box36647_14_gram134_run32 : Option (Grid 11) := box36647_14_gram134_run32Rows.map Grid.ofRows
private theorem box36647_14_gram134_run32_eq : (box36647_14_gram134_run24.bind (run row36647Orientation.signs 8 0x52105097708380738072874282a9986472547083827374928092984287429041327082a98065)) = box36647_14_gram134_run32 := by decide +kernel

private def box36647_14_gram134_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram134_run32.bind (run row36647Orientation.signs 8 0x52105097708380738072874282a99864725470838273))).map Grid.toRows)
private def box36647_14_gram134_run40 : Option (Grid 11) := box36647_14_gram134_run40Rows.map Grid.ofRows
private theorem box36647_14_gram134_run40_eq : (box36647_14_gram134_run32.bind (run row36647Orientation.signs 8 0x52105097708380738072874282a99864725470838273)) = box36647_14_gram134_run40 := by decide +kernel

private def box36647_14_gram134_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram134_run40.bind (run row36647Orientation.signs 3 0x521050977083))).map Grid.toRows)
private def box36647_14_gram134_run48 : Option (Grid 11) := box36647_14_gram134_run48Rows.map Grid.ofRows
private theorem box36647_14_gram134_run48_eq : (box36647_14_gram134_run40.bind (run row36647Orientation.signs 3 0x521050977083)) = box36647_14_gram134_run48 := by decide +kernel

private theorem box36647_14_gram134_run : box36647_14_gram133_left.bind (run row36647Orientation.signs 51 0x52105097708380738072874282a9986472547083827374928092984287429041327082a9806586a4a9649864925472548273a45260528742704286a150614051502182a985a682a57495a465a2654265a1652165819495648564916472546154749261526052) = box36647_14_gram134_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0x52105097708380738072874282a9986472547083827374928092984287429041327082a9806586a4a9649864925472548273a45260528742704286a150614051502182a985a682a57495a465a2654265a1652165819495648564916472546154749261526052 box36647_14_gram134_run0_eq (run_from_eq row36647Orientation.signs 8 35 0x52105097708380738072874282a9986472547083827374928092984287429041327082a9806586a4a9649864925472548273a45260528742704286a150614051502182a985a682a57495a465a2654265a16521658194 box36647_14_gram134_run8_eq (run_from_eq row36647Orientation.signs 8 27 0x52105097708380738072874282a9986472547083827374928092984287429041327082a9806586a4a9649864925472548273a45260528742704286a150614051502182a985a6 box36647_14_gram134_run16_eq (run_from_eq row36647Orientation.signs 8 19 0x52105097708380738072874282a9986472547083827374928092984287429041327082a9806586a4a9649864925472548273a4526052 box36647_14_gram134_run24_eq (run_from_eq row36647Orientation.signs 8 11 0x52105097708380738072874282a9986472547083827374928092984287429041327082a98065 box36647_14_gram134_run32_eq (run_from_eq row36647Orientation.signs 8 3 0x52105097708380738072874282a99864725470838273 box36647_14_gram134_run40_eq (box36647_14_gram134_run48_eq))))))

def box36647_14_gram134 : Tree 11 := .close 51 0x52105097708380738072874282a9986472547083827374928092984287429041327082a9806586a4a9649864925472548273a45260528742704286a150614051502182a985a682a57495a465a2654265a1652165819495648564916472546154749261526052
private theorem box36647_14_gram134_checked : box36647_14_gram134.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram133_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram134_run (by decide +kernel)

private def box36647_14_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram133_right.bind (run row36647Orientation.signs 8 0x509770838073807287427451702171207254715470838273749287429041821082a980a982a681a68065a9649864925472549154a452605286a190a1a06140519041a021502185a621a67495a2654265a16581949564916461546152a0526052))).map Grid.toRows)
private def box36647_14_gram135_run0 : Option (Grid 11) := box36647_14_gram135_run0Rows.map Grid.ofRows
private theorem box36647_14_gram135_run0_eq : (box36647_14_gram133_right.bind (run row36647Orientation.signs 8 0x509770838073807287427451702171207254715470838273749287429041821082a980a982a681a68065a9649864925472549154a452605286a190a1a06140519041a021502185a621a67495a2654265a16581949564916461546152a0526052)) = box36647_14_gram135_run0 := by decide +kernel

private def box36647_14_gram135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram135_run0.bind (run row36647Orientation.signs 8 0x509770838073807287427451702171207254715470838273749287429041821082a980a982a681a68065a9649864925472549154a452605286a190a1a06140519041a021502185a621a67495a2654265))).map Grid.toRows)
private def box36647_14_gram135_run8 : Option (Grid 11) := box36647_14_gram135_run8Rows.map Grid.ofRows
private theorem box36647_14_gram135_run8_eq : (box36647_14_gram135_run0.bind (run row36647Orientation.signs 8 0x509770838073807287427451702171207254715470838273749287429041821082a980a982a681a68065a9649864925472549154a452605286a190a1a06140519041a021502185a621a67495a2654265)) = box36647_14_gram135_run8 := by decide +kernel

private def box36647_14_gram135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram135_run8.bind (run row36647Orientation.signs 8 0x509770838073807287427451702171207254715470838273749287429041821082a980a982a681a68065a9649864925472549154a452605286a190a1a0614051))).map Grid.toRows)
private def box36647_14_gram135_run16 : Option (Grid 11) := box36647_14_gram135_run16Rows.map Grid.ofRows
private theorem box36647_14_gram135_run16_eq : (box36647_14_gram135_run8.bind (run row36647Orientation.signs 8 0x509770838073807287427451702171207254715470838273749287429041821082a980a982a681a68065a9649864925472549154a452605286a190a1a0614051)) = box36647_14_gram135_run16 := by decide +kernel

private def box36647_14_gram135_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram135_run16.bind (run row36647Orientation.signs 8 0x509770838073807287427451702171207254715470838273749287429041821082a980a982a681a68065a96498649254))).map Grid.toRows)
private def box36647_14_gram135_run24 : Option (Grid 11) := box36647_14_gram135_run24Rows.map Grid.ofRows
private theorem box36647_14_gram135_run24_eq : (box36647_14_gram135_run16.bind (run row36647Orientation.signs 8 0x509770838073807287427451702171207254715470838273749287429041821082a980a982a681a68065a96498649254)) = box36647_14_gram135_run24 := by decide +kernel

private def box36647_14_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram135_run24.bind (run row36647Orientation.signs 8 0x5097708380738072874274517021712072547154708382737492874290418210))).map Grid.toRows)
private def box36647_14_gram135_run32 : Option (Grid 11) := box36647_14_gram135_run32Rows.map Grid.ofRows
private theorem box36647_14_gram135_run32_eq : (box36647_14_gram135_run24.bind (run row36647Orientation.signs 8 0x5097708380738072874274517021712072547154708382737492874290418210)) = box36647_14_gram135_run32 := by decide +kernel

private def box36647_14_gram135_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram135_run32.bind (run row36647Orientation.signs 8 0x50977083807380728742745170217120))).map Grid.toRows)
private def box36647_14_gram135_run40 : Option (Grid 11) := box36647_14_gram135_run40Rows.map Grid.ofRows
private theorem box36647_14_gram135_run40_eq : (box36647_14_gram135_run32.bind (run row36647Orientation.signs 8 0x50977083807380728742745170217120)) = box36647_14_gram135_run40 := by decide +kernel

private theorem box36647_14_gram135_run : box36647_14_gram133_right.bind (run row36647Orientation.signs 48 0x509770838073807287427451702171207254715470838273749287429041821082a980a982a681a68065a9649864925472549154a452605286a190a1a06140519041a021502185a621a67495a2654265a16581949564916461546152a0526052) = box36647_14_gram135_run40 :=
  run_from_eq row36647Orientation.signs 8 40 0x509770838073807287427451702171207254715470838273749287429041821082a980a982a681a68065a9649864925472549154a452605286a190a1a06140519041a021502185a621a67495a2654265a16581949564916461546152a0526052 box36647_14_gram135_run0_eq (run_from_eq row36647Orientation.signs 8 32 0x509770838073807287427451702171207254715470838273749287429041821082a980a982a681a68065a9649864925472549154a452605286a190a1a06140519041a021502185a621a67495a2654265 box36647_14_gram135_run8_eq (run_from_eq row36647Orientation.signs 8 24 0x509770838073807287427451702171207254715470838273749287429041821082a980a982a681a68065a9649864925472549154a452605286a190a1a0614051 box36647_14_gram135_run16_eq (run_from_eq row36647Orientation.signs 8 16 0x509770838073807287427451702171207254715470838273749287429041821082a980a982a681a68065a96498649254 box36647_14_gram135_run24_eq (run_from_eq row36647Orientation.signs 8 8 0x5097708380738072874274517021712072547154708382737492874290418210 box36647_14_gram135_run32_eq (box36647_14_gram135_run40_eq)))))

def box36647_14_gram135 : Tree 11 := .close 48 0x509770838073807287427451702171207254715470838273749287429041821082a980a982a681a68065a9649864925472549154a452605286a190a1a06140519041a021502185a621a67495a2654265a16581949564916461546152a0526052
private theorem box36647_14_gram135_checked : box36647_14_gram135.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram133_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram135_run (by decide +kernel)

def box36647_14_gram133 : Tree 11 := .split 11 0x72547492925472549154749586a48694a96498649564 5 6 (89710961707705) box36647_14_gram134 box36647_14_gram135
private theorem box36647_14_gram133_checked : box36647_14_gram133.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram132_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram133_run box36647_14_gram133_left_eq box36647_14_gram133_right_eq box36647_14_gram134_checked box36647_14_gram135_checked

private def box36647_14_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram132_right.bind (run row36647Orientation.signs 8 0x7210725471547054708387927492809298429041502182a9a2654265a96498649264925472549154a452654286a182a574954265a165216586a481949864956485649164615461526542))).map Grid.toRows)
private def box36647_14_gram136_run0 : Option (Grid 11) := box36647_14_gram136_run0Rows.map Grid.ofRows
private theorem box36647_14_gram136_run0_eq : (box36647_14_gram132_right.bind (run row36647Orientation.signs 8 0x7210725471547054708387927492809298429041502182a9a2654265a96498649264925472549154a452654286a182a574954265a165216586a481949864956485649164615461526542)) = box36647_14_gram136_run0 := by decide +kernel

private def box36647_14_gram136_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram136_run0.bind (run row36647Orientation.signs 8 0x7210725471547054708387927492809298429041502182a9a2654265a96498649264925472549154a452654286a182a574954265a165216586a4))).map Grid.toRows)
private def box36647_14_gram136_run8 : Option (Grid 11) := box36647_14_gram136_run8Rows.map Grid.ofRows
private theorem box36647_14_gram136_run8_eq : (box36647_14_gram136_run0.bind (run row36647Orientation.signs 8 0x7210725471547054708387927492809298429041502182a9a2654265a96498649264925472549154a452654286a182a574954265a165216586a4)) = box36647_14_gram136_run8 := by decide +kernel

private def box36647_14_gram136_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram136_run8.bind (run row36647Orientation.signs 8 0x7210725471547054708387927492809298429041502182a9a2654265a96498649264925472549154a452))).map Grid.toRows)
private def box36647_14_gram136_run16 : Option (Grid 11) := box36647_14_gram136_run16Rows.map Grid.ofRows
private theorem box36647_14_gram136_run16_eq : (box36647_14_gram136_run8.bind (run row36647Orientation.signs 8 0x7210725471547054708387927492809298429041502182a9a2654265a96498649264925472549154a452)) = box36647_14_gram136_run16 := by decide +kernel

private def box36647_14_gram136_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram136_run16.bind (run row36647Orientation.signs 8 0x7210725471547054708387927492809298429041502182a9a265))).map Grid.toRows)
private def box36647_14_gram136_run24 : Option (Grid 11) := box36647_14_gram136_run24Rows.map Grid.ofRows
private theorem box36647_14_gram136_run24_eq : (box36647_14_gram136_run16.bind (run row36647Orientation.signs 8 0x7210725471547054708387927492809298429041502182a9a265)) = box36647_14_gram136_run24 := by decide +kernel

private def box36647_14_gram136_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram136_run24.bind (run row36647Orientation.signs 5 0x72107254715470547083))).map Grid.toRows)
private def box36647_14_gram136_run32 : Option (Grid 11) := box36647_14_gram136_run32Rows.map Grid.ofRows
private theorem box36647_14_gram136_run32_eq : (box36647_14_gram136_run24.bind (run row36647Orientation.signs 5 0x72107254715470547083)) = box36647_14_gram136_run32 := by decide +kernel

private theorem box36647_14_gram136_run : box36647_14_gram132_right.bind (run row36647Orientation.signs 37 0x7210725471547054708387927492809298429041502182a9a2654265a96498649264925472549154a452654286a182a574954265a165216586a481949864956485649164615461526542) = box36647_14_gram136_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x7210725471547054708387927492809298429041502182a9a2654265a96498649264925472549154a452654286a182a574954265a165216586a481949864956485649164615461526542 box36647_14_gram136_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x7210725471547054708387927492809298429041502182a9a2654265a96498649264925472549154a452654286a182a574954265a165216586a4 box36647_14_gram136_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x7210725471547054708387927492809298429041502182a9a2654265a96498649264925472549154a452 box36647_14_gram136_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x7210725471547054708387927492809298429041502182a9a265 box36647_14_gram136_run24_eq (box36647_14_gram136_run32_eq))))

def box36647_14_gram136 : Tree 11 := .close 37 0x7210725471547054708387927492809298429041502182a9a2654265a96498649264925472549154a452654286a182a574954265a165216586a481949864956485649164615461526542
private theorem box36647_14_gram136_checked : box36647_14_gram136.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram132_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram136_run (by decide +kernel)

def box36647_14_gram132 : Tree 11 := .split 7 0x405150212154a465426521654251 4 6 (-163680793849423) box36647_14_gram133 box36647_14_gram136
private theorem box36647_14_gram132_checked : box36647_14_gram132.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram131_left = true :=
  Tree.checkToFrom_split_eq box36647_14_gram132_run box36647_14_gram132_left_eq box36647_14_gram132_right_eq box36647_14_gram133_checked box36647_14_gram136_checked

private def box36647_14_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram131_right.bind (run row36647Orientation.signs 8 0x72547492a4526542a265426586a4925472547492a452645265424051954150214265916492549154215464526152654274959564645242654251))).map Grid.toRows)
private def box36647_14_gram137_run0 : Option (Grid 11) := box36647_14_gram137_run0Rows.map Grid.ofRows
private theorem box36647_14_gram137_run0_eq : (box36647_14_gram131_right.bind (run row36647Orientation.signs 8 0x72547492a4526542a265426586a4925472547492a452645265424051954150214265916492549154215464526152654274959564645242654251)) = box36647_14_gram137_run0 := by decide +kernel

private def box36647_14_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram137_run0.bind (run row36647Orientation.signs 8 0x72547492a4526542a265426586a4925472547492a4526452654240519541502142659164925491542154))).map Grid.toRows)
private def box36647_14_gram137_run8 : Option (Grid 11) := box36647_14_gram137_run8Rows.map Grid.ofRows
private theorem box36647_14_gram137_run8_eq : (box36647_14_gram137_run0.bind (run row36647Orientation.signs 8 0x72547492a4526542a265426586a4925472547492a4526452654240519541502142659164925491542154)) = box36647_14_gram137_run8 := by decide +kernel

private def box36647_14_gram137_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram137_run8.bind (run row36647Orientation.signs 8 0x72547492a4526542a265426586a4925472547492a45264526542))).map Grid.toRows)
private def box36647_14_gram137_run16 : Option (Grid 11) := box36647_14_gram137_run16Rows.map Grid.ofRows
private theorem box36647_14_gram137_run16_eq : (box36647_14_gram137_run8.bind (run row36647Orientation.signs 8 0x72547492a4526542a265426586a4925472547492a45264526542)) = box36647_14_gram137_run16 := by decide +kernel

private def box36647_14_gram137_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram137_run16.bind (run row36647Orientation.signs 5 0x72547492a4526542a265))).map Grid.toRows)
private def box36647_14_gram137_run24 : Option (Grid 11) := box36647_14_gram137_run24Rows.map Grid.ofRows
private theorem box36647_14_gram137_run24_eq : (box36647_14_gram137_run16.bind (run row36647Orientation.signs 5 0x72547492a4526542a265)) = box36647_14_gram137_run24 := by decide +kernel

private theorem box36647_14_gram137_run : box36647_14_gram131_right.bind (run row36647Orientation.signs 29 0x72547492a4526542a265426586a4925472547492a452645265424051954150214265916492549154215464526152654274959564645242654251) = box36647_14_gram137_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x72547492a4526542a265426586a4925472547492a452645265424051954150214265916492549154215464526152654274959564645242654251 box36647_14_gram137_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x72547492a4526542a265426586a4925472547492a4526452654240519541502142659164925491542154 box36647_14_gram137_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x72547492a4526542a265426586a4925472547492a45264526542 box36647_14_gram137_run16_eq (box36647_14_gram137_run24_eq)))

private def box36647_14_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram137_run24 0 0 5 6 (89206866941412) false).map Grid.toRows)
private def box36647_14_gram137_left : Option (Grid 11) := box36647_14_gram137_leftRows.map Grid.ofRows
private theorem box36647_14_gram137_left_eq : splitChild? row36647Orientation.signs box36647_14_gram137_run24 0 0 5 6 (89206866941412) false = box36647_14_gram137_left := by decide +kernel

private def box36647_14_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_14_gram137_run24 0 0 5 6 (89206866941412) true).map Grid.toRows)
private def box36647_14_gram137_right : Option (Grid 11) := box36647_14_gram137_rightRows.map Grid.ofRows
private theorem box36647_14_gram137_right_eq : splitChild? row36647Orientation.signs box36647_14_gram137_run24 0 0 5 6 (89206866941412) true = box36647_14_gram137_right := by decide +kernel

private def box36647_14_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram137_left.bind (run row36647Orientation.signs 8 0xa098907550747054708380737492874290a1702182a980a9986492547254715474929541904186a48694a9649164925472549154a4526452a05240519541502182a6a2654265a1652165956491646154749264526152))).map Grid.toRows)
private def box36647_14_gram138_run0 : Option (Grid 11) := box36647_14_gram138_run0Rows.map Grid.ofRows
private theorem box36647_14_gram138_run0_eq : (box36647_14_gram137_left.bind (run row36647Orientation.signs 8 0xa098907550747054708380737492874290a1702182a980a9986492547254715474929541904186a48694a9649164925472549154a4526452a05240519541502182a6a2654265a1652165956491646154749264526152)) = box36647_14_gram138_run0 := by decide +kernel

private def box36647_14_gram138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram138_run0.bind (run row36647Orientation.signs 8 0xa098907550747054708380737492874290a1702182a980a9986492547254715474929541904186a48694a9649164925472549154a4526452a05240519541502182a6a2654265))).map Grid.toRows)
private def box36647_14_gram138_run8 : Option (Grid 11) := box36647_14_gram138_run8Rows.map Grid.ofRows
private theorem box36647_14_gram138_run8_eq : (box36647_14_gram138_run0.bind (run row36647Orientation.signs 8 0xa098907550747054708380737492874290a1702182a980a9986492547254715474929541904186a48694a9649164925472549154a4526452a05240519541502182a6a2654265)) = box36647_14_gram138_run8 := by decide +kernel

private def box36647_14_gram138_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram138_run8.bind (run row36647Orientation.signs 8 0xa098907550747054708380737492874290a1702182a980a9986492547254715474929541904186a48694a9649164925472549154a452))).map Grid.toRows)
private def box36647_14_gram138_run16 : Option (Grid 11) := box36647_14_gram138_run16Rows.map Grid.ofRows
private theorem box36647_14_gram138_run16_eq : (box36647_14_gram138_run8.bind (run row36647Orientation.signs 8 0xa098907550747054708380737492874290a1702182a980a9986492547254715474929541904186a48694a9649164925472549154a452)) = box36647_14_gram138_run16 := by decide +kernel

private def box36647_14_gram138_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram138_run16.bind (run row36647Orientation.signs 8 0xa098907550747054708380737492874290a1702182a980a99864925472547154749295419041))).map Grid.toRows)
private def box36647_14_gram138_run24 : Option (Grid 11) := box36647_14_gram138_run24Rows.map Grid.ofRows
private theorem box36647_14_gram138_run24_eq : (box36647_14_gram138_run16.bind (run row36647Orientation.signs 8 0xa098907550747054708380737492874290a1702182a980a99864925472547154749295419041)) = box36647_14_gram138_run24 := by decide +kernel

private def box36647_14_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram138_run24.bind (run row36647Orientation.signs 8 0xa098907550747054708380737492874290a1702182a9))).map Grid.toRows)
private def box36647_14_gram138_run32 : Option (Grid 11) := box36647_14_gram138_run32Rows.map Grid.ofRows
private theorem box36647_14_gram138_run32_eq : (box36647_14_gram138_run24.bind (run row36647Orientation.signs 8 0xa098907550747054708380737492874290a1702182a9)) = box36647_14_gram138_run32 := by decide +kernel

private def box36647_14_gram138_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram138_run32.bind (run row36647Orientation.signs 3 0xa09890755074))).map Grid.toRows)
private def box36647_14_gram138_run40 : Option (Grid 11) := box36647_14_gram138_run40Rows.map Grid.ofRows
private theorem box36647_14_gram138_run40_eq : (box36647_14_gram138_run32.bind (run row36647Orientation.signs 3 0xa09890755074)) = box36647_14_gram138_run40 := by decide +kernel

private theorem box36647_14_gram138_run : box36647_14_gram137_left.bind (run row36647Orientation.signs 43 0xa098907550747054708380737492874290a1702182a980a9986492547254715474929541904186a48694a9649164925472549154a4526452a05240519541502182a6a2654265a1652165956491646154749264526152) = box36647_14_gram138_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0xa098907550747054708380737492874290a1702182a980a9986492547254715474929541904186a48694a9649164925472549154a4526452a05240519541502182a6a2654265a1652165956491646154749264526152 box36647_14_gram138_run0_eq (run_from_eq row36647Orientation.signs 8 27 0xa098907550747054708380737492874290a1702182a980a9986492547254715474929541904186a48694a9649164925472549154a4526452a05240519541502182a6a2654265 box36647_14_gram138_run8_eq (run_from_eq row36647Orientation.signs 8 19 0xa098907550747054708380737492874290a1702182a980a9986492547254715474929541904186a48694a9649164925472549154a452 box36647_14_gram138_run16_eq (run_from_eq row36647Orientation.signs 8 11 0xa098907550747054708380737492874290a1702182a980a99864925472547154749295419041 box36647_14_gram138_run24_eq (run_from_eq row36647Orientation.signs 8 3 0xa098907550747054708380737492874290a1702182a9 box36647_14_gram138_run32_eq (box36647_14_gram138_run40_eq)))))

def box36647_14_gram138 : Tree 11 := .close 43 0xa098907550747054708380737492874290a1702182a980a9986492547254715474929541904186a48694a9649164925472549154a4526452a05240519541502182a6a2654265a1652165956491646154749264526152
private theorem box36647_14_gram138_checked : box36647_14_gram138.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram137_left = true :=
  Tree.checkToFrom_close_eq box36647_14_gram138_run (by decide +kernel)

private def box36647_14_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram137_right.bind (run row36647Orientation.signs 8 0xa09890758065a96498649564856490547054708380737492a4625462a4526452a05260528742704286a190a1a061806192514251605140518641654190418041502182a982a681a621a67495a2654265a16586a486948194a964986495649164725461547492546264526152a052))).map Grid.toRows)
private def box36647_14_gram139_run0 : Option (Grid 11) := box36647_14_gram139_run0Rows.map Grid.ofRows
private theorem box36647_14_gram139_run0_eq : (box36647_14_gram137_right.bind (run row36647Orientation.signs 8 0xa09890758065a96498649564856490547054708380737492a4625462a4526452a05260528742704286a190a1a061806192514251605140518641654190418041502182a982a681a621a67495a2654265a16586a486948194a964986495649164725461547492546264526152a052)) = box36647_14_gram139_run0 := by decide +kernel

private def box36647_14_gram139_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram139_run0.bind (run row36647Orientation.signs 8 0xa09890758065a96498649564856490547054708380737492a4625462a4526452a05260528742704286a190a1a061806192514251605140518641654190418041502182a982a681a621a67495a2654265a16586a486948194a96498649564))).map Grid.toRows)
private def box36647_14_gram139_run8 : Option (Grid 11) := box36647_14_gram139_run8Rows.map Grid.ofRows
private theorem box36647_14_gram139_run8_eq : (box36647_14_gram139_run0.bind (run row36647Orientation.signs 8 0xa09890758065a96498649564856490547054708380737492a4625462a4526452a05260528742704286a190a1a061806192514251605140518641654190418041502182a982a681a621a67495a2654265a16586a486948194a96498649564)) = box36647_14_gram139_run8 := by decide +kernel

private def box36647_14_gram139_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram139_run8.bind (run row36647Orientation.signs 8 0xa09890758065a96498649564856490547054708380737492a4625462a4526452a05260528742704286a190a1a061806192514251605140518641654190418041502182a982a681a621a67495a265))).map Grid.toRows)
private def box36647_14_gram139_run16 : Option (Grid 11) := box36647_14_gram139_run16Rows.map Grid.ofRows
private theorem box36647_14_gram139_run16_eq : (box36647_14_gram139_run8.bind (run row36647Orientation.signs 8 0xa09890758065a96498649564856490547054708380737492a4625462a4526452a05260528742704286a190a1a061806192514251605140518641654190418041502182a982a681a621a67495a265)) = box36647_14_gram139_run16 := by decide +kernel

private def box36647_14_gram139_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram139_run16.bind (run row36647Orientation.signs 8 0xa09890758065a96498649564856490547054708380737492a4625462a4526452a05260528742704286a190a1a06180619251425160514051864165419041))).map Grid.toRows)
private def box36647_14_gram139_run24 : Option (Grid 11) := box36647_14_gram139_run24Rows.map Grid.ofRows
private theorem box36647_14_gram139_run24_eq : (box36647_14_gram139_run16.bind (run row36647Orientation.signs 8 0xa09890758065a96498649564856490547054708380737492a4625462a4526452a05260528742704286a190a1a06180619251425160514051864165419041)) = box36647_14_gram139_run24 := by decide +kernel

private def box36647_14_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram139_run24.bind (run row36647Orientation.signs 8 0xa09890758065a96498649564856490547054708380737492a4625462a4526452a05260528742704286a190a1a061))).map Grid.toRows)
private def box36647_14_gram139_run32 : Option (Grid 11) := box36647_14_gram139_run32Rows.map Grid.ofRows
private theorem box36647_14_gram139_run32_eq : (box36647_14_gram139_run24.bind (run row36647Orientation.signs 8 0xa09890758065a96498649564856490547054708380737492a4625462a4526452a05260528742704286a190a1a061)) = box36647_14_gram139_run32 := by decide +kernel

private def box36647_14_gram139_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram139_run32.bind (run row36647Orientation.signs 8 0xa09890758065a96498649564856490547054708380737492a4625462a452))).map Grid.toRows)
private def box36647_14_gram139_run40 : Option (Grid 11) := box36647_14_gram139_run40Rows.map Grid.ofRows
private theorem box36647_14_gram139_run40_eq : (box36647_14_gram139_run32.bind (run row36647Orientation.signs 8 0xa09890758065a96498649564856490547054708380737492a4625462a452)) = box36647_14_gram139_run40 := by decide +kernel

private def box36647_14_gram139_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_14_gram139_run40.bind (run row36647Orientation.signs 7 0xa09890758065a964986495648564))).map Grid.toRows)
private def box36647_14_gram139_run48 : Option (Grid 11) := box36647_14_gram139_run48Rows.map Grid.ofRows
private theorem box36647_14_gram139_run48_eq : (box36647_14_gram139_run40.bind (run row36647Orientation.signs 7 0xa09890758065a964986495648564)) = box36647_14_gram139_run48 := by decide +kernel

private theorem box36647_14_gram139_run : box36647_14_gram137_right.bind (run row36647Orientation.signs 55 0xa09890758065a96498649564856490547054708380737492a4625462a4526452a05260528742704286a190a1a061806192514251605140518641654190418041502182a982a681a621a67495a2654265a16586a486948194a964986495649164725461547492546264526152a052) = box36647_14_gram139_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0xa09890758065a96498649564856490547054708380737492a4625462a4526452a05260528742704286a190a1a061806192514251605140518641654190418041502182a982a681a621a67495a2654265a16586a486948194a964986495649164725461547492546264526152a052 box36647_14_gram139_run0_eq (run_from_eq row36647Orientation.signs 8 39 0xa09890758065a96498649564856490547054708380737492a4625462a4526452a05260528742704286a190a1a061806192514251605140518641654190418041502182a982a681a621a67495a2654265a16586a486948194a96498649564 box36647_14_gram139_run8_eq (run_from_eq row36647Orientation.signs 8 31 0xa09890758065a96498649564856490547054708380737492a4625462a4526452a05260528742704286a190a1a061806192514251605140518641654190418041502182a982a681a621a67495a265 box36647_14_gram139_run16_eq (run_from_eq row36647Orientation.signs 8 23 0xa09890758065a96498649564856490547054708380737492a4625462a4526452a05260528742704286a190a1a06180619251425160514051864165419041 box36647_14_gram139_run24_eq (run_from_eq row36647Orientation.signs 8 15 0xa09890758065a96498649564856490547054708380737492a4625462a4526452a05260528742704286a190a1a061 box36647_14_gram139_run32_eq (run_from_eq row36647Orientation.signs 8 7 0xa09890758065a96498649564856490547054708380737492a4625462a452 box36647_14_gram139_run40_eq (box36647_14_gram139_run48_eq))))))

def box36647_14_gram139 : Tree 11 := .close 55 0xa09890758065a96498649564856490547054708380737492a4625462a4526452a05260528742704286a190a1a061806192514251605140518641654190418041502182a982a681a621a67495a2654265a16586a486948194a964986495649164725461547492546264526152a052
private theorem box36647_14_gram139_checked : box36647_14_gram139.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram137_right = true :=
  Tree.checkToFrom_close_eq box36647_14_gram139_run (by decide +kernel)

def box36647_14_gram137 : Tree 11 := .split 29 0x72547492a4526542a265426586a4925472547492a452645265424051954150214265916492549154215464526152654274959564645242654251 5 6 (89206866941412) box36647_14_gram138 box36647_14_gram139
private theorem box36647_14_gram137_checked : box36647_14_gram137.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram131_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram137_run box36647_14_gram137_left_eq box36647_14_gram137_right_eq box36647_14_gram138_checked box36647_14_gram139_checked

def box36647_14_gram131 : Tree 11 := .split 1 0xa265 4 5 (40397740279893) box36647_14_gram132 box36647_14_gram137
private theorem box36647_14_gram131_checked : box36647_14_gram131.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram119_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram131_run box36647_14_gram131_left_eq box36647_14_gram131_right_eq box36647_14_gram132_checked box36647_14_gram137_checked

def box36647_14_gram119 : Tree 11 := .split 10 0xa45221a6426561949154425142a621a661949564 5 6 (77382656350752) box36647_14_gram120 box36647_14_gram131
theorem box36647_14_gram119_checked : box36647_14_gram119.checkToFrom row36647Orientation.signs (fun _ => false) box36647_14_gram77_right = true :=
  Tree.checkToFrom_split_eq box36647_14_gram119_run box36647_14_gram119_left_eq box36647_14_gram119_right_eq box36647_14_gram120_checked box36647_14_gram131_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
