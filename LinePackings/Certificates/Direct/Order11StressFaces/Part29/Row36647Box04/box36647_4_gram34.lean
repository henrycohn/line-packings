module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box04.Bounds

/-! # Gram checks for row 36647 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram4_right.bind (run row36647Orientation.signs 6 0x21a66194915442a698649564))).map Grid.toRows)
private def box36647_4_gram34_run0 : Option (Grid 11) := box36647_4_gram34_run0Rows.map Grid.ofRows
private theorem box36647_4_gram34_run0_eq : (box36647_4_gram4_right.bind (run row36647Orientation.signs 6 0x21a66194915442a698649564)) = box36647_4_gram34_run0 := by decide +kernel

private theorem box36647_4_gram34_run : box36647_4_gram4_right.bind (run row36647Orientation.signs 6 0x21a66194915442a698649564) = box36647_4_gram34_run0 :=
  box36647_4_gram34_run0_eq

private def box36647_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram34_run0 0 0 5 6 (44662066142535) false).map Grid.toRows)
private def box36647_4_gram34_left : Option (Grid 11) := box36647_4_gram34_leftRows.map Grid.ofRows
private theorem box36647_4_gram34_left_eq : splitChild? row36647Orientation.signs box36647_4_gram34_run0 0 0 5 6 (44662066142535) false = box36647_4_gram34_left := by decide +kernel

private def box36647_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram34_run0 0 0 5 6 (44662066142535) true).map Grid.toRows)
private def box36647_4_gram34_right : Option (Grid 11) := box36647_4_gram34_rightRows.map Grid.ofRows
private theorem box36647_4_gram34_right_eq : splitChild? row36647Orientation.signs box36647_4_gram34_run0 0 0 5 6 (44662066142535) true = box36647_4_gram34_right := by decide +kernel

private def box36647_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram34_left.bind (run row36647Orientation.signs 8 0x906260526051927050979075507470838073879280929072928682a5708387927492809285619041928682a5986486a18561405150212165816465a286a186a5a265819461949164915465a261a5a26595648564))).map Grid.toRows)
private def box36647_4_gram35_run0 : Option (Grid 11) := box36647_4_gram35_run0Rows.map Grid.ofRows
private theorem box36647_4_gram35_run0_eq : (box36647_4_gram34_left.bind (run row36647Orientation.signs 8 0x906260526051927050979075507470838073879280929072928682a5708387927492809285619041928682a5986486a18561405150212165816465a286a186a5a265819461949164915465a261a5a26595648564)) = box36647_4_gram35_run0 := by decide +kernel

private def box36647_4_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram35_run0.bind (run row36647Orientation.signs 8 0x906260526051927050979075507470838073879280929072928682a5708387927492809285619041928682a5986486a18561405150212165816465a286a186a5a2658194))).map Grid.toRows)
private def box36647_4_gram35_run8 : Option (Grid 11) := box36647_4_gram35_run8Rows.map Grid.ofRows
private theorem box36647_4_gram35_run8_eq : (box36647_4_gram35_run0.bind (run row36647Orientation.signs 8 0x906260526051927050979075507470838073879280929072928682a5708387927492809285619041928682a5986486a18561405150212165816465a286a186a5a2658194)) = box36647_4_gram35_run8 := by decide +kernel

private def box36647_4_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram35_run8.bind (run row36647Orientation.signs 8 0x906260526051927050979075507470838073879280929072928682a5708387927492809285619041928682a5986486a185614051))).map Grid.toRows)
private def box36647_4_gram35_run16 : Option (Grid 11) := box36647_4_gram35_run16Rows.map Grid.ofRows
private theorem box36647_4_gram35_run16_eq : (box36647_4_gram35_run8.bind (run row36647Orientation.signs 8 0x906260526051927050979075507470838073879280929072928682a5708387927492809285619041928682a5986486a185614051)) = box36647_4_gram35_run16 := by decide +kernel

private def box36647_4_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram35_run16.bind (run row36647Orientation.signs 8 0x906260526051927050979075507470838073879280929072928682a57083879274928092))).map Grid.toRows)
private def box36647_4_gram35_run24 : Option (Grid 11) := box36647_4_gram35_run24Rows.map Grid.ofRows
private theorem box36647_4_gram35_run24_eq : (box36647_4_gram35_run16.bind (run row36647Orientation.signs 8 0x906260526051927050979075507470838073879280929072928682a57083879274928092)) = box36647_4_gram35_run24 := by decide +kernel

private def box36647_4_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram35_run24.bind (run row36647Orientation.signs 8 0x9062605260519270509790755074708380738792))).map Grid.toRows)
private def box36647_4_gram35_run32 : Option (Grid 11) := box36647_4_gram35_run32Rows.map Grid.ofRows
private theorem box36647_4_gram35_run32_eq : (box36647_4_gram35_run24.bind (run row36647Orientation.signs 8 0x9062605260519270509790755074708380738792)) = box36647_4_gram35_run32 := by decide +kernel

private def box36647_4_gram35_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram35_run32.bind (run row36647Orientation.signs 2 0x90626052))).map Grid.toRows)
private def box36647_4_gram35_run40 : Option (Grid 11) := box36647_4_gram35_run40Rows.map Grid.ofRows
private theorem box36647_4_gram35_run40_eq : (box36647_4_gram35_run32.bind (run row36647Orientation.signs 2 0x90626052)) = box36647_4_gram35_run40 := by decide +kernel

private theorem box36647_4_gram35_run : box36647_4_gram34_left.bind (run row36647Orientation.signs 42 0x906260526051927050979075507470838073879280929072928682a5708387927492809285619041928682a5986486a18561405150212165816465a286a186a5a265819461949164915465a261a5a26595648564) = box36647_4_gram35_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x906260526051927050979075507470838073879280929072928682a5708387927492809285619041928682a5986486a18561405150212165816465a286a186a5a265819461949164915465a261a5a26595648564 box36647_4_gram35_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x906260526051927050979075507470838073879280929072928682a5708387927492809285619041928682a5986486a18561405150212165816465a286a186a5a2658194 box36647_4_gram35_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x906260526051927050979075507470838073879280929072928682a5708387927492809285619041928682a5986486a185614051 box36647_4_gram35_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x906260526051927050979075507470838073879280929072928682a57083879274928092 box36647_4_gram35_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x9062605260519270509790755074708380738792 box36647_4_gram35_run32_eq (box36647_4_gram35_run40_eq)))))

def box36647_4_gram35 : Tree 11 := .close 42 0x906260526051927050979075507470838073879280929072928682a5708387927492809285619041928682a5986486a18561405150212165816465a286a186a5a265819461949164915465a261a5a26595648564
private theorem box36647_4_gram35_checked : box36647_4_gram35.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram34_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram35_run (by decide +kernel)

private def box36647_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram34_right.bind (run row36647Orientation.signs 4 0xa452a26542656152))).map Grid.toRows)
private def box36647_4_gram36_run0 : Option (Grid 11) := box36647_4_gram36_run0Rows.map Grid.ofRows
private theorem box36647_4_gram36_run0_eq : (box36647_4_gram34_right.bind (run row36647Orientation.signs 4 0xa452a26542656152)) = box36647_4_gram36_run0 := by decide +kernel

private theorem box36647_4_gram36_run : box36647_4_gram34_right.bind (run row36647Orientation.signs 4 0xa452a26542656152) = box36647_4_gram36_run0 :=
  box36647_4_gram36_run0_eq

private def box36647_4_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram36_run0 0 0 4 6 (-119471492268052) false).map Grid.toRows)
private def box36647_4_gram36_left : Option (Grid 11) := box36647_4_gram36_leftRows.map Grid.ofRows
private theorem box36647_4_gram36_left_eq : splitChild? row36647Orientation.signs box36647_4_gram36_run0 0 0 4 6 (-119471492268052) false = box36647_4_gram36_left := by decide +kernel

private def box36647_4_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram36_run0 0 0 4 6 (-119471492268052) true).map Grid.toRows)
private def box36647_4_gram36_right : Option (Grid 11) := box36647_4_gram36_rightRows.map Grid.ofRows
private theorem box36647_4_gram36_right_eq : splitChild? row36647Orientation.signs box36647_4_gram36_run0 0 0 4 6 (-119471492268052) true = box36647_4_gram36_right := by decide +kernel

private def box36647_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram36_left.bind (run row36647Orientation.signs 8 0x986486a142a68164a461502121a68194619491646194))).map Grid.toRows)
private def box36647_4_gram37_run0 : Option (Grid 11) := box36647_4_gram37_run0Rows.map Grid.ofRows
private theorem box36647_4_gram37_run0_eq : (box36647_4_gram36_left.bind (run row36647Orientation.signs 8 0x986486a142a68164a461502121a68194619491646194)) = box36647_4_gram37_run0 := by decide +kernel

private def box36647_4_gram37_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram37_run0.bind (run row36647Orientation.signs 3 0x986486a142a6))).map Grid.toRows)
private def box36647_4_gram37_run8 : Option (Grid 11) := box36647_4_gram37_run8Rows.map Grid.ofRows
private theorem box36647_4_gram37_run8_eq : (box36647_4_gram37_run0.bind (run row36647Orientation.signs 3 0x986486a142a6)) = box36647_4_gram37_run8 := by decide +kernel

private theorem box36647_4_gram37_run : box36647_4_gram36_left.bind (run row36647Orientation.signs 11 0x986486a142a68164a461502121a68194619491646194) = box36647_4_gram37_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x986486a142a68164a461502121a68194619491646194 box36647_4_gram37_run0_eq (box36647_4_gram37_run8_eq)

private def box36647_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram37_run8 0 0 4 5 (16944069611682) false).map Grid.toRows)
private def box36647_4_gram37_left : Option (Grid 11) := box36647_4_gram37_leftRows.map Grid.ofRows
private theorem box36647_4_gram37_left_eq : splitChild? row36647Orientation.signs box36647_4_gram37_run8 0 0 4 5 (16944069611682) false = box36647_4_gram37_left := by decide +kernel

private def box36647_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram37_run8 0 0 4 5 (16944069611682) true).map Grid.toRows)
private def box36647_4_gram37_right : Option (Grid 11) := box36647_4_gram37_rightRows.map Grid.ofRows
private theorem box36647_4_gram37_right_eq : splitChild? row36647Orientation.signs box36647_4_gram37_run8 0 0 4 5 (16944069611682) true = box36647_4_gram37_right := by decide +kernel

private def box36647_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram37_left.bind (run row36647Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36647_4_gram38_run0 : Option (Grid 11) := box36647_4_gram38_run0Rows.map Grid.ofRows
private theorem box36647_4_gram38_run0_eq : (box36647_4_gram37_left.bind (run row36647Orientation.signs 1 0x4051)) = box36647_4_gram38_run0 := by decide +kernel

private theorem box36647_4_gram38_run : box36647_4_gram37_left.bind (run row36647Orientation.signs 1 0x4051) = box36647_4_gram38_run0 :=
  box36647_4_gram38_run0_eq

private def box36647_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram38_run0 0 0 5 6 (69250851373247) false).map Grid.toRows)
private def box36647_4_gram38_left : Option (Grid 11) := box36647_4_gram38_leftRows.map Grid.ofRows
private theorem box36647_4_gram38_left_eq : splitChild? row36647Orientation.signs box36647_4_gram38_run0 0 0 5 6 (69250851373247) false = box36647_4_gram38_left := by decide +kernel

private def box36647_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_4_gram38_run0 0 0 5 6 (69250851373247) true).map Grid.toRows)
private def box36647_4_gram38_right : Option (Grid 11) := box36647_4_gram38_rightRows.map Grid.ofRows
private theorem box36647_4_gram38_right_eq : splitChild? row36647Orientation.signs box36647_4_gram38_run0 0 0 5 6 (69250851373247) true = box36647_4_gram38_right := by decide +kernel

private def box36647_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram38_left.bind (run row36647Orientation.signs 8 0x509770838792809290415021928682a5a265216595648564))).map Grid.toRows)
private def box36647_4_gram39_run0 : Option (Grid 11) := box36647_4_gram39_run0Rows.map Grid.ofRows
private theorem box36647_4_gram39_run0_eq : (box36647_4_gram38_left.bind (run row36647Orientation.signs 8 0x509770838792809290415021928682a5a265216595648564)) = box36647_4_gram39_run0 := by decide +kernel

private def box36647_4_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram39_run0.bind (run row36647Orientation.signs 4 0x5097708387928092))).map Grid.toRows)
private def box36647_4_gram39_run8 : Option (Grid 11) := box36647_4_gram39_run8Rows.map Grid.ofRows
private theorem box36647_4_gram39_run8_eq : (box36647_4_gram39_run0.bind (run row36647Orientation.signs 4 0x5097708387928092)) = box36647_4_gram39_run8 := by decide +kernel

private theorem box36647_4_gram39_run : box36647_4_gram38_left.bind (run row36647Orientation.signs 12 0x509770838792809290415021928682a5a265216595648564) = box36647_4_gram39_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x509770838792809290415021928682a5a265216595648564 box36647_4_gram39_run0_eq (box36647_4_gram39_run8_eq)

def box36647_4_gram39 : Tree 11 := .close 12 0x509770838792809290415021928682a5a265216595648564
private theorem box36647_4_gram39_checked : box36647_4_gram39.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram38_left = true :=
  Tree.checkToFrom_close_eq box36647_4_gram39_run (by decide +kernel)

private def box36647_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram38_right.bind (run row36647Orientation.signs 8 0x50977083879280619041928682a5406598645062605286a1856150616041a265a1659564916481646152))).map Grid.toRows)
private def box36647_4_gram40_run0 : Option (Grid 11) := box36647_4_gram40_run0Rows.map Grid.ofRows
private theorem box36647_4_gram40_run0_eq : (box36647_4_gram38_right.bind (run row36647Orientation.signs 8 0x50977083879280619041928682a5406598645062605286a1856150616041a265a1659564916481646152)) = box36647_4_gram40_run0 := by decide +kernel

private def box36647_4_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram40_run0.bind (run row36647Orientation.signs 8 0x50977083879280619041928682a5406598645062605286a18561))).map Grid.toRows)
private def box36647_4_gram40_run8 : Option (Grid 11) := box36647_4_gram40_run8Rows.map Grid.ofRows
private theorem box36647_4_gram40_run8_eq : (box36647_4_gram40_run0.bind (run row36647Orientation.signs 8 0x50977083879280619041928682a5406598645062605286a18561)) = box36647_4_gram40_run8 := by decide +kernel

private def box36647_4_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram40_run8.bind (run row36647Orientation.signs 5 0x50977083879280619041))).map Grid.toRows)
private def box36647_4_gram40_run16 : Option (Grid 11) := box36647_4_gram40_run16Rows.map Grid.ofRows
private theorem box36647_4_gram40_run16_eq : (box36647_4_gram40_run8.bind (run row36647Orientation.signs 5 0x50977083879280619041)) = box36647_4_gram40_run16 := by decide +kernel

private theorem box36647_4_gram40_run : box36647_4_gram38_right.bind (run row36647Orientation.signs 21 0x50977083879280619041928682a5406598645062605286a1856150616041a265a1659564916481646152) = box36647_4_gram40_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x50977083879280619041928682a5406598645062605286a1856150616041a265a1659564916481646152 box36647_4_gram40_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x50977083879280619041928682a5406598645062605286a18561 box36647_4_gram40_run8_eq (box36647_4_gram40_run16_eq))

def box36647_4_gram40 : Tree 11 := .close 21 0x50977083879280619041928682a5406598645062605286a1856150616041a265a1659564916481646152
private theorem box36647_4_gram40_checked : box36647_4_gram40.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram38_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram40_run (by decide +kernel)

def box36647_4_gram38 : Tree 11 := .split 1 0x4051 5 6 (69250851373247) box36647_4_gram39 box36647_4_gram40
private theorem box36647_4_gram38_checked : box36647_4_gram38.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram37_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram38_run box36647_4_gram38_left_eq box36647_4_gram38_right_eq box36647_4_gram39_checked box36647_4_gram40_checked

private def box36647_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram37_right.bind (run row36647Orientation.signs 8 0x807380929842874290427042925142519051405195415021749682a5a26542652165916476547254615476927492546264526152654285619251425195416541))).map Grid.toRows)
private def box36647_4_gram41_run0 : Option (Grid 11) := box36647_4_gram41_run0Rows.map Grid.ofRows
private theorem box36647_4_gram41_run0_eq : (box36647_4_gram37_right.bind (run row36647Orientation.signs 8 0x807380929842874290427042925142519051405195415021749682a5a26542652165916476547254615476927492546264526152654285619251425195416541)) = box36647_4_gram41_run0 := by decide +kernel

private def box36647_4_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram41_run0.bind (run row36647Orientation.signs 8 0x807380929842874290427042925142519051405195415021749682a5a265426521659164765472546154769274925462))).map Grid.toRows)
private def box36647_4_gram41_run8 : Option (Grid 11) := box36647_4_gram41_run8Rows.map Grid.ofRows
private theorem box36647_4_gram41_run8_eq : (box36647_4_gram41_run0.bind (run row36647Orientation.signs 8 0x807380929842874290427042925142519051405195415021749682a5a265426521659164765472546154769274925462)) = box36647_4_gram41_run8 := by decide +kernel

private def box36647_4_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram41_run8.bind (run row36647Orientation.signs 8 0x807380929842874290427042925142519051405195415021749682a5a2654265))).map Grid.toRows)
private def box36647_4_gram41_run16 : Option (Grid 11) := box36647_4_gram41_run16Rows.map Grid.ofRows
private theorem box36647_4_gram41_run16_eq : (box36647_4_gram41_run8.bind (run row36647Orientation.signs 8 0x807380929842874290427042925142519051405195415021749682a5a2654265)) = box36647_4_gram41_run16 := by decide +kernel

private def box36647_4_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram41_run16.bind (run row36647Orientation.signs 8 0x80738092984287429042704292514251))).map Grid.toRows)
private def box36647_4_gram41_run24 : Option (Grid 11) := box36647_4_gram41_run24Rows.map Grid.ofRows
private theorem box36647_4_gram41_run24_eq : (box36647_4_gram41_run16.bind (run row36647Orientation.signs 8 0x80738092984287429042704292514251)) = box36647_4_gram41_run24 := by decide +kernel

private theorem box36647_4_gram41_run : box36647_4_gram37_right.bind (run row36647Orientation.signs 32 0x807380929842874290427042925142519051405195415021749682a5a26542652165916476547254615476927492546264526152654285619251425195416541) = box36647_4_gram41_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x807380929842874290427042925142519051405195415021749682a5a26542652165916476547254615476927492546264526152654285619251425195416541 box36647_4_gram41_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x807380929842874290427042925142519051405195415021749682a5a265426521659164765472546154769274925462 box36647_4_gram41_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x807380929842874290427042925142519051405195415021749682a5a2654265 box36647_4_gram41_run16_eq (box36647_4_gram41_run24_eq)))

def box36647_4_gram41 : Tree 11 := .close 32 0x807380929842874290427042925142519051405195415021749682a5a26542652165916476547254615476927492546264526152654285619251425195416541
private theorem box36647_4_gram41_checked : box36647_4_gram41.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram37_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram41_run (by decide +kernel)

def box36647_4_gram37 : Tree 11 := .split 11 0x986486a142a68164a461502121a68194619491646194 4 5 (16944069611682) box36647_4_gram38 box36647_4_gram41
private theorem box36647_4_gram37_checked : box36647_4_gram37.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram36_left = true :=
  Tree.checkToFrom_split_eq box36647_4_gram37_run box36647_4_gram37_left_eq box36647_4_gram37_right_eq box36647_4_gram38_checked box36647_4_gram41_checked

private def box36647_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram36_right.bind (run row36647Orientation.signs 8 0x20979286829370838273807387928092709293729041321082969286918682a5986486a185614051502131202165619491648164915486a49564a461))).map Grid.toRows)
private def box36647_4_gram42_run0 : Option (Grid 11) := box36647_4_gram42_run0Rows.map Grid.ofRows
private theorem box36647_4_gram42_run0_eq : (box36647_4_gram36_right.bind (run row36647Orientation.signs 8 0x20979286829370838273807387928092709293729041321082969286918682a5986486a185614051502131202165619491648164915486a49564a461)) = box36647_4_gram42_run0 := by decide +kernel

private def box36647_4_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram42_run0.bind (run row36647Orientation.signs 8 0x20979286829370838273807387928092709293729041321082969286918682a5986486a18561405150213120))).map Grid.toRows)
private def box36647_4_gram42_run8 : Option (Grid 11) := box36647_4_gram42_run8Rows.map Grid.ofRows
private theorem box36647_4_gram42_run8_eq : (box36647_4_gram42_run0.bind (run row36647Orientation.signs 8 0x20979286829370838273807387928092709293729041321082969286918682a5986486a18561405150213120)) = box36647_4_gram42_run8 := by decide +kernel

private def box36647_4_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram42_run8.bind (run row36647Orientation.signs 8 0x20979286829370838273807387928092709293729041321082969286))).map Grid.toRows)
private def box36647_4_gram42_run16 : Option (Grid 11) := box36647_4_gram42_run16Rows.map Grid.ofRows
private theorem box36647_4_gram42_run16_eq : (box36647_4_gram42_run8.bind (run row36647Orientation.signs 8 0x20979286829370838273807387928092709293729041321082969286)) = box36647_4_gram42_run16 := by decide +kernel

private def box36647_4_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_4_gram42_run16.bind (run row36647Orientation.signs 6 0x209792868293708382738073))).map Grid.toRows)
private def box36647_4_gram42_run24 : Option (Grid 11) := box36647_4_gram42_run24Rows.map Grid.ofRows
private theorem box36647_4_gram42_run24_eq : (box36647_4_gram42_run16.bind (run row36647Orientation.signs 6 0x209792868293708382738073)) = box36647_4_gram42_run24 := by decide +kernel

private theorem box36647_4_gram42_run : box36647_4_gram36_right.bind (run row36647Orientation.signs 30 0x20979286829370838273807387928092709293729041321082969286918682a5986486a185614051502131202165619491648164915486a49564a461) = box36647_4_gram42_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x20979286829370838273807387928092709293729041321082969286918682a5986486a185614051502131202165619491648164915486a49564a461 box36647_4_gram42_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x20979286829370838273807387928092709293729041321082969286918682a5986486a18561405150213120 box36647_4_gram42_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x20979286829370838273807387928092709293729041321082969286 box36647_4_gram42_run16_eq (box36647_4_gram42_run24_eq)))

def box36647_4_gram42 : Tree 11 := .close 30 0x20979286829370838273807387928092709293729041321082969286918682a5986486a185614051502131202165619491648164915486a49564a461
private theorem box36647_4_gram42_checked : box36647_4_gram42.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram36_right = true :=
  Tree.checkToFrom_close_eq box36647_4_gram42_run (by decide +kernel)

def box36647_4_gram36 : Tree 11 := .split 4 0xa452a26542656152 4 6 (-119471492268052) box36647_4_gram37 box36647_4_gram42
private theorem box36647_4_gram36_checked : box36647_4_gram36.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram34_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram36_run box36647_4_gram36_left_eq box36647_4_gram36_right_eq box36647_4_gram37_checked box36647_4_gram42_checked

def box36647_4_gram34 : Tree 11 := .split 6 0x21a66194915442a698649564 5 6 (44662066142535) box36647_4_gram35 box36647_4_gram36
theorem box36647_4_gram34_checked : box36647_4_gram34.checkToFrom row36647Orientation.signs (fun _ => false) box36647_4_gram4_right = true :=
  Tree.checkToFrom_split_eq box36647_4_gram34_run box36647_4_gram34_left_eq box36647_4_gram34_right_eq box36647_4_gram35_checked box36647_4_gram36_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
