module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box13.Bounds

/-! # Gram checks for row 36647 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram61_right.bind (run row36647Orientation.signs 8 0xa45221a6426591546154425142a621a661949564))).map Grid.toRows)
private def box36647_13_gram95_run0 : Option (Grid 11) := box36647_13_gram95_run0Rows.map Grid.ofRows
private theorem box36647_13_gram95_run0_eq : (box36647_13_gram61_right.bind (run row36647Orientation.signs 8 0xa45221a6426591546154425142a621a661949564)) = box36647_13_gram95_run0 := by decide +kernel

private def box36647_13_gram95_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram95_run0.bind (run row36647Orientation.signs 2 0xa45221a6))).map Grid.toRows)
private def box36647_13_gram95_run8 : Option (Grid 11) := box36647_13_gram95_run8Rows.map Grid.ofRows
private theorem box36647_13_gram95_run8_eq : (box36647_13_gram95_run0.bind (run row36647Orientation.signs 2 0xa45221a6)) = box36647_13_gram95_run8 := by decide +kernel

private theorem box36647_13_gram95_run : box36647_13_gram61_right.bind (run row36647Orientation.signs 10 0xa45221a6426591546154425142a621a661949564) = box36647_13_gram95_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0xa45221a6426591546154425142a621a661949564 box36647_13_gram95_run0_eq (box36647_13_gram95_run8_eq)

private def box36647_13_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram95_run8 0 0 5 6 (76457783358413) false).map Grid.toRows)
private def box36647_13_gram95_left : Option (Grid 11) := box36647_13_gram95_leftRows.map Grid.ofRows
private theorem box36647_13_gram95_left_eq : splitChild? row36647Orientation.signs box36647_13_gram95_run8 0 0 5 6 (76457783358413) false = box36647_13_gram95_left := by decide +kernel

private def box36647_13_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram95_run8 0 0 5 6 (76457783358413) true).map Grid.toRows)
private def box36647_13_gram95_right : Option (Grid 11) := box36647_13_gram95_rightRows.map Grid.ofRows
private theorem box36647_13_gram95_right_eq : splitChild? row36647Orientation.signs box36647_13_gram95_run8 0 0 5 6 (76457783358413) true = box36647_13_gram95_right := by decide +kernel

private def box36647_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram95_left.bind (run row36647Orientation.signs 2 0xa2656152))).map Grid.toRows)
private def box36647_13_gram96_run0 : Option (Grid 11) := box36647_13_gram96_run0Rows.map Grid.ofRows
private theorem box36647_13_gram96_run0_eq : (box36647_13_gram95_left.bind (run row36647Orientation.signs 2 0xa2656152)) = box36647_13_gram96_run0 := by decide +kernel

private theorem box36647_13_gram96_run : box36647_13_gram95_left.bind (run row36647Orientation.signs 2 0xa2656152) = box36647_13_gram96_run0 :=
  box36647_13_gram96_run0_eq

private def box36647_13_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram96_run0 0 0 4 5 (39324364909651) false).map Grid.toRows)
private def box36647_13_gram96_left : Option (Grid 11) := box36647_13_gram96_leftRows.map Grid.ofRows
private theorem box36647_13_gram96_left_eq : splitChild? row36647Orientation.signs box36647_13_gram96_run0 0 0 4 5 (39324364909651) false = box36647_13_gram96_left := by decide +kernel

private def box36647_13_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram96_run0 0 0 4 5 (39324364909651) true).map Grid.toRows)
private def box36647_13_gram96_right : Option (Grid 11) := box36647_13_gram96_rightRows.map Grid.ofRows
private theorem box36647_13_gram96_right_eq : splitChild? row36647Orientation.signs box36647_13_gram96_run0 0 0 4 5 (39324364909651) true = box36647_13_gram96_right := by decide +kernel

private def box36647_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram96_left.bind (run row36647Orientation.signs 7 0x40515021a4654265216561544251))).map Grid.toRows)
private def box36647_13_gram97_run0 : Option (Grid 11) := box36647_13_gram97_run0Rows.map Grid.ofRows
private theorem box36647_13_gram97_run0_eq : (box36647_13_gram96_left.bind (run row36647Orientation.signs 7 0x40515021a4654265216561544251)) = box36647_13_gram97_run0 := by decide +kernel

private theorem box36647_13_gram97_run : box36647_13_gram96_left.bind (run row36647Orientation.signs 7 0x40515021a4654265216561544251) = box36647_13_gram97_run0 :=
  box36647_13_gram97_run0_eq

private def box36647_13_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram97_run0 0 0 4 6 (-163102426405526) false).map Grid.toRows)
private def box36647_13_gram97_left : Option (Grid 11) := box36647_13_gram97_leftRows.map Grid.ofRows
private theorem box36647_13_gram97_left_eq : splitChild? row36647Orientation.signs box36647_13_gram97_run0 0 0 4 6 (-163102426405526) false = box36647_13_gram97_left := by decide +kernel

private def box36647_13_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram97_run0 0 0 4 6 (-163102426405526) true).map Grid.toRows)
private def box36647_13_gram97_right : Option (Grid 11) := box36647_13_gram97_rightRows.map Grid.ofRows
private theorem box36647_13_gram97_right_eq : splitChild? row36647Orientation.signs box36647_13_gram97_run0 0 0 4 6 (-163102426405526) true = box36647_13_gram97_right := by decide +kernel

private def box36647_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram97_left.bind (run row36647Orientation.signs 8 0x708374928742725482737492874243a8a3847254827374924372874243a8a3847254827374924372874243a87254749282a982a598647254749286a4a96485649254a46586949564))).map Grid.toRows)
private def box36647_13_gram98_run0 : Option (Grid 11) := box36647_13_gram98_run0Rows.map Grid.ofRows
private theorem box36647_13_gram98_run0_eq : (box36647_13_gram97_left.bind (run row36647Orientation.signs 8 0x708374928742725482737492874243a8a3847254827374924372874243a8a3847254827374924372874243a87254749282a982a598647254749286a4a96485649254a46586949564)) = box36647_13_gram98_run0 := by decide +kernel

private def box36647_13_gram98_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram98_run0.bind (run row36647Orientation.signs 8 0x708374928742725482737492874243a8a3847254827374924372874243a8a3847254827374924372874243a87254749282a982a598647254))).map Grid.toRows)
private def box36647_13_gram98_run8 : Option (Grid 11) := box36647_13_gram98_run8Rows.map Grid.ofRows
private theorem box36647_13_gram98_run8_eq : (box36647_13_gram98_run0.bind (run row36647Orientation.signs 8 0x708374928742725482737492874243a8a3847254827374924372874243a8a3847254827374924372874243a87254749282a982a598647254)) = box36647_13_gram98_run8 := by decide +kernel

private def box36647_13_gram98_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram98_run8.bind (run row36647Orientation.signs 8 0x708374928742725482737492874243a8a3847254827374924372874243a8a3847254827374924372))).map Grid.toRows)
private def box36647_13_gram98_run16 : Option (Grid 11) := box36647_13_gram98_run16Rows.map Grid.ofRows
private theorem box36647_13_gram98_run16_eq : (box36647_13_gram98_run8.bind (run row36647Orientation.signs 8 0x708374928742725482737492874243a8a3847254827374924372874243a8a3847254827374924372)) = box36647_13_gram98_run16 := by decide +kernel

private def box36647_13_gram98_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram98_run16.bind (run row36647Orientation.signs 8 0x708374928742725482737492874243a8a384725482737492))).map Grid.toRows)
private def box36647_13_gram98_run24 : Option (Grid 11) := box36647_13_gram98_run24Rows.map Grid.ofRows
private theorem box36647_13_gram98_run24_eq : (box36647_13_gram98_run16.bind (run row36647Orientation.signs 8 0x708374928742725482737492874243a8a384725482737492)) = box36647_13_gram98_run24 := by decide +kernel

private def box36647_13_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram98_run24.bind (run row36647Orientation.signs 4 0x7083749287427254))).map Grid.toRows)
private def box36647_13_gram98_run32 : Option (Grid 11) := box36647_13_gram98_run32Rows.map Grid.ofRows
private theorem box36647_13_gram98_run32_eq : (box36647_13_gram98_run24.bind (run row36647Orientation.signs 4 0x7083749287427254)) = box36647_13_gram98_run32 := by decide +kernel

private theorem box36647_13_gram98_run : box36647_13_gram97_left.bind (run row36647Orientation.signs 36 0x708374928742725482737492874243a8a3847254827374924372874243a8a3847254827374924372874243a87254749282a982a598647254749286a4a96485649254a46586949564) = box36647_13_gram98_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x708374928742725482737492874243a8a3847254827374924372874243a8a3847254827374924372874243a87254749282a982a598647254749286a4a96485649254a46586949564 box36647_13_gram98_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x708374928742725482737492874243a8a3847254827374924372874243a8a3847254827374924372874243a87254749282a982a598647254 box36647_13_gram98_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x708374928742725482737492874243a8a3847254827374924372874243a8a3847254827374924372 box36647_13_gram98_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x708374928742725482737492874243a8a384725482737492 box36647_13_gram98_run24_eq (box36647_13_gram98_run32_eq))))

private def box36647_13_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram98_run32 0 0 5 6 (64079977208826) false).map Grid.toRows)
private def box36647_13_gram98_left : Option (Grid 11) := box36647_13_gram98_leftRows.map Grid.ofRows
private theorem box36647_13_gram98_left_eq : splitChild? row36647Orientation.signs box36647_13_gram98_run32 0 0 5 6 (64079977208826) false = box36647_13_gram98_left := by decide +kernel

private def box36647_13_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram98_run32 0 0 5 6 (64079977208826) true).map Grid.toRows)
private def box36647_13_gram98_right : Option (Grid 11) := box36647_13_gram98_rightRows.map Grid.ofRows
private theorem box36647_13_gram98_right_eq : splitChild? row36647Orientation.signs box36647_13_gram98_run32 0 0 5 6 (64079977208826) true = box36647_13_gram98_right := by decide +kernel

private def box36647_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram98_left.bind (run row36647Orientation.signs 8 0x72107254715470837492809298428742904182a992547254915440515021426521659564))).map Grid.toRows)
private def box36647_13_gram99_run0 : Option (Grid 11) := box36647_13_gram99_run0Rows.map Grid.ofRows
private theorem box36647_13_gram99_run0_eq : (box36647_13_gram98_left.bind (run row36647Orientation.signs 8 0x72107254715470837492809298428742904182a992547254915440515021426521659564)) = box36647_13_gram99_run0 := by decide +kernel

private def box36647_13_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram99_run0.bind (run row36647Orientation.signs 8 0x72107254715470837492809298428742904182a9))).map Grid.toRows)
private def box36647_13_gram99_run8 : Option (Grid 11) := box36647_13_gram99_run8Rows.map Grid.ofRows
private theorem box36647_13_gram99_run8_eq : (box36647_13_gram99_run0.bind (run row36647Orientation.signs 8 0x72107254715470837492809298428742904182a9)) = box36647_13_gram99_run8 := by decide +kernel

private def box36647_13_gram99_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram99_run8.bind (run row36647Orientation.signs 2 0x72107254))).map Grid.toRows)
private def box36647_13_gram99_run16 : Option (Grid 11) := box36647_13_gram99_run16Rows.map Grid.ofRows
private theorem box36647_13_gram99_run16_eq : (box36647_13_gram99_run8.bind (run row36647Orientation.signs 2 0x72107254)) = box36647_13_gram99_run16 := by decide +kernel

private theorem box36647_13_gram99_run : box36647_13_gram98_left.bind (run row36647Orientation.signs 18 0x72107254715470837492809298428742904182a992547254915440515021426521659564) = box36647_13_gram99_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x72107254715470837492809298428742904182a992547254915440515021426521659564 box36647_13_gram99_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x72107254715470837492809298428742904182a9 box36647_13_gram99_run8_eq (box36647_13_gram99_run16_eq))

def box36647_13_gram99 : Tree 11 := .close 18 0x72107254715470837492809298428742904182a992547254915440515021426521659564
private theorem box36647_13_gram99_checked : box36647_13_gram99.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram98_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram99_run (by decide +kernel)

private def box36647_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram98_right.bind (run row36647Orientation.signs 8 0x32103175537432747254715474924382437253413270312082a943a8538785a6a984a3843284a96492547254708374928092437298428742904182a943a8a465a26542652165a3849164725461548273437261523270))).map Grid.toRows)
private def box36647_13_gram100_run0 : Option (Grid 11) := box36647_13_gram100_run0Rows.map Grid.ofRows
private theorem box36647_13_gram100_run0_eq : (box36647_13_gram98_right.bind (run row36647Orientation.signs 8 0x32103175537432747254715474924382437253413270312082a943a8538785a6a984a3843284a96492547254708374928092437298428742904182a943a8a465a26542652165a3849164725461548273437261523270)) = box36647_13_gram100_run0 := by decide +kernel

private def box36647_13_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram100_run0.bind (run row36647Orientation.signs 8 0x32103175537432747254715474924382437253413270312082a943a8538785a6a984a3843284a96492547254708374928092437298428742904182a943a8a465a26542652165))).map Grid.toRows)
private def box36647_13_gram100_run8 : Option (Grid 11) := box36647_13_gram100_run8Rows.map Grid.ofRows
private theorem box36647_13_gram100_run8_eq : (box36647_13_gram100_run0.bind (run row36647Orientation.signs 8 0x32103175537432747254715474924382437253413270312082a943a8538785a6a984a3843284a96492547254708374928092437298428742904182a943a8a465a26542652165)) = box36647_13_gram100_run8 := by decide +kernel

private def box36647_13_gram100_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram100_run8.bind (run row36647Orientation.signs 8 0x32103175537432747254715474924382437253413270312082a943a8538785a6a984a3843284a9649254725470837492809243729842))).map Grid.toRows)
private def box36647_13_gram100_run16 : Option (Grid 11) := box36647_13_gram100_run16Rows.map Grid.ofRows
private theorem box36647_13_gram100_run16_eq : (box36647_13_gram100_run8.bind (run row36647Orientation.signs 8 0x32103175537432747254715474924382437253413270312082a943a8538785a6a984a3843284a9649254725470837492809243729842)) = box36647_13_gram100_run16 := by decide +kernel

private def box36647_13_gram100_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram100_run16.bind (run row36647Orientation.signs 8 0x32103175537432747254715474924382437253413270312082a943a8538785a6a984a3843284))).map Grid.toRows)
private def box36647_13_gram100_run24 : Option (Grid 11) := box36647_13_gram100_run24Rows.map Grid.ofRows
private theorem box36647_13_gram100_run24_eq : (box36647_13_gram100_run16.bind (run row36647Orientation.signs 8 0x32103175537432747254715474924382437253413270312082a943a8538785a6a984a3843284)) = box36647_13_gram100_run24 := by decide +kernel

private def box36647_13_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram100_run24.bind (run row36647Orientation.signs 8 0x32103175537432747254715474924382437253413270))).map Grid.toRows)
private def box36647_13_gram100_run32 : Option (Grid 11) := box36647_13_gram100_run32Rows.map Grid.ofRows
private theorem box36647_13_gram100_run32_eq : (box36647_13_gram100_run24.bind (run row36647Orientation.signs 8 0x32103175537432747254715474924382437253413270)) = box36647_13_gram100_run32 := by decide +kernel

private def box36647_13_gram100_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram100_run32.bind (run row36647Orientation.signs 3 0x321031755374))).map Grid.toRows)
private def box36647_13_gram100_run40 : Option (Grid 11) := box36647_13_gram100_run40Rows.map Grid.ofRows
private theorem box36647_13_gram100_run40_eq : (box36647_13_gram100_run32.bind (run row36647Orientation.signs 3 0x321031755374)) = box36647_13_gram100_run40 := by decide +kernel

private theorem box36647_13_gram100_run : box36647_13_gram98_right.bind (run row36647Orientation.signs 43 0x32103175537432747254715474924382437253413270312082a943a8538785a6a984a3843284a96492547254708374928092437298428742904182a943a8a465a26542652165a3849164725461548273437261523270) = box36647_13_gram100_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x32103175537432747254715474924382437253413270312082a943a8538785a6a984a3843284a96492547254708374928092437298428742904182a943a8a465a26542652165a3849164725461548273437261523270 box36647_13_gram100_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x32103175537432747254715474924382437253413270312082a943a8538785a6a984a3843284a96492547254708374928092437298428742904182a943a8a465a26542652165 box36647_13_gram100_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x32103175537432747254715474924382437253413270312082a943a8538785a6a984a3843284a9649254725470837492809243729842 box36647_13_gram100_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x32103175537432747254715474924382437253413270312082a943a8538785a6a984a3843284 box36647_13_gram100_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x32103175537432747254715474924382437253413270 box36647_13_gram100_run32_eq (box36647_13_gram100_run40_eq)))))

def box36647_13_gram100 : Tree 11 := .close 43 0x32103175537432747254715474924382437253413270312082a943a8538785a6a984a3843284a96492547254708374928092437298428742904182a943a8a465a26542652165a3849164725461548273437261523270
private theorem box36647_13_gram100_checked : box36647_13_gram100.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram98_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram100_run (by decide +kernel)

def box36647_13_gram98 : Tree 11 := .split 36 0x708374928742725482737492874243a8a3847254827374924372874243a8a3847254827374924372874243a87254749282a982a598647254749286a4a96485649254a46586949564 5 6 (64079977208826) box36647_13_gram99 box36647_13_gram100
private theorem box36647_13_gram98_checked : box36647_13_gram98.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram97_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram98_run box36647_13_gram98_left_eq box36647_13_gram98_right_eq box36647_13_gram99_checked box36647_13_gram100_checked

private def box36647_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram97_right.bind (run row36647Orientation.signs 8 0x7042407174514051702150212170712071547083807374928092984287429041702182a97254715482737492984287424051502182a97496a96498649264765492547254215482a57495a465426586a4956485649164))).map Grid.toRows)
private def box36647_13_gram101_run0 : Option (Grid 11) := box36647_13_gram101_run0Rows.map Grid.ofRows
private theorem box36647_13_gram101_run0_eq : (box36647_13_gram97_right.bind (run row36647Orientation.signs 8 0x7042407174514051702150212170712071547083807374928092984287429041702182a97254715482737492984287424051502182a97496a96498649264765492547254215482a57495a465426586a4956485649164)) = box36647_13_gram101_run0 := by decide +kernel

private def box36647_13_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram101_run0.bind (run row36647Orientation.signs 8 0x7042407174514051702150212170712071547083807374928092984287429041702182a97254715482737492984287424051502182a97496a964986492647654925472542154))).map Grid.toRows)
private def box36647_13_gram101_run8 : Option (Grid 11) := box36647_13_gram101_run8Rows.map Grid.ofRows
private theorem box36647_13_gram101_run8_eq : (box36647_13_gram101_run0.bind (run row36647Orientation.signs 8 0x7042407174514051702150212170712071547083807374928092984287429041702182a97254715482737492984287424051502182a97496a964986492647654925472542154)) = box36647_13_gram101_run8 := by decide +kernel

private def box36647_13_gram101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram101_run8.bind (run row36647Orientation.signs 8 0x7042407174514051702150212170712071547083807374928092984287429041702182a97254715482737492984287424051502182a9))).map Grid.toRows)
private def box36647_13_gram101_run16 : Option (Grid 11) := box36647_13_gram101_run16Rows.map Grid.ofRows
private theorem box36647_13_gram101_run16_eq : (box36647_13_gram101_run8.bind (run row36647Orientation.signs 8 0x7042407174514051702150212170712071547083807374928092984287429041702182a97254715482737492984287424051502182a9)) = box36647_13_gram101_run16 := by decide +kernel

private def box36647_13_gram101_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram101_run16.bind (run row36647Orientation.signs 8 0x7042407174514051702150212170712071547083807374928092984287429041702182a97254))).map Grid.toRows)
private def box36647_13_gram101_run24 : Option (Grid 11) := box36647_13_gram101_run24Rows.map Grid.ofRows
private theorem box36647_13_gram101_run24_eq : (box36647_13_gram101_run16.bind (run row36647Orientation.signs 8 0x7042407174514051702150212170712071547083807374928092984287429041702182a97254)) = box36647_13_gram101_run24 := by decide +kernel

private def box36647_13_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram101_run24.bind (run row36647Orientation.signs 8 0x70424071745140517021502121707120715470838073))).map Grid.toRows)
private def box36647_13_gram101_run32 : Option (Grid 11) := box36647_13_gram101_run32Rows.map Grid.ofRows
private theorem box36647_13_gram101_run32_eq : (box36647_13_gram101_run24.bind (run row36647Orientation.signs 8 0x70424071745140517021502121707120715470838073)) = box36647_13_gram101_run32 := by decide +kernel

private def box36647_13_gram101_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram101_run32.bind (run row36647Orientation.signs 3 0x704240717451))).map Grid.toRows)
private def box36647_13_gram101_run40 : Option (Grid 11) := box36647_13_gram101_run40Rows.map Grid.ofRows
private theorem box36647_13_gram101_run40_eq : (box36647_13_gram101_run32.bind (run row36647Orientation.signs 3 0x704240717451)) = box36647_13_gram101_run40 := by decide +kernel

private theorem box36647_13_gram101_run : box36647_13_gram97_right.bind (run row36647Orientation.signs 43 0x7042407174514051702150212170712071547083807374928092984287429041702182a97254715482737492984287424051502182a97496a96498649264765492547254215482a57495a465426586a4956485649164) = box36647_13_gram101_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x7042407174514051702150212170712071547083807374928092984287429041702182a97254715482737492984287424051502182a97496a96498649264765492547254215482a57495a465426586a4956485649164 box36647_13_gram101_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x7042407174514051702150212170712071547083807374928092984287429041702182a97254715482737492984287424051502182a97496a964986492647654925472542154 box36647_13_gram101_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x7042407174514051702150212170712071547083807374928092984287429041702182a97254715482737492984287424051502182a9 box36647_13_gram101_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x7042407174514051702150212170712071547083807374928092984287429041702182a97254 box36647_13_gram101_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x70424071745140517021502121707120715470838073 box36647_13_gram101_run32_eq (box36647_13_gram101_run40_eq)))))

def box36647_13_gram101 : Tree 11 := .close 43 0x7042407174514051702150212170712071547083807374928092984287429041702182a97254715482737492984287424051502182a97496a96498649264765492547254215482a57495a465426586a4956485649164
private theorem box36647_13_gram101_checked : box36647_13_gram101.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram97_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram101_run (by decide +kernel)

def box36647_13_gram97 : Tree 11 := .split 7 0x40515021a4654265216561544251 4 6 (-163102426405526) box36647_13_gram98 box36647_13_gram101
private theorem box36647_13_gram97_checked : box36647_13_gram97.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram96_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram97_run box36647_13_gram97_left_eq box36647_13_gram97_right_eq box36647_13_gram98_checked box36647_13_gram101_checked

private def box36647_13_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram96_right.bind (run row36647Orientation.signs 8 0x7254749272547492725474924051502192542154a465426595644251))).map Grid.toRows)
private def box36647_13_gram102_run0 : Option (Grid 11) := box36647_13_gram102_run0Rows.map Grid.ofRows
private theorem box36647_13_gram102_run0_eq : (box36647_13_gram96_right.bind (run row36647Orientation.signs 8 0x7254749272547492725474924051502192542154a465426595644251)) = box36647_13_gram102_run0 := by decide +kernel

private def box36647_13_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram102_run0.bind (run row36647Orientation.signs 6 0x725474927254749272547492))).map Grid.toRows)
private def box36647_13_gram102_run8 : Option (Grid 11) := box36647_13_gram102_run8Rows.map Grid.ofRows
private theorem box36647_13_gram102_run8_eq : (box36647_13_gram102_run0.bind (run row36647Orientation.signs 6 0x725474927254749272547492)) = box36647_13_gram102_run8 := by decide +kernel

private theorem box36647_13_gram102_run : box36647_13_gram96_right.bind (run row36647Orientation.signs 14 0x7254749272547492725474924051502192542154a465426595644251) = box36647_13_gram102_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x7254749272547492725474924051502192542154a465426595644251 box36647_13_gram102_run0_eq (box36647_13_gram102_run8_eq)

private def box36647_13_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram102_run8 0 0 4 6 (-163102426405526) false).map Grid.toRows)
private def box36647_13_gram102_left : Option (Grid 11) := box36647_13_gram102_leftRows.map Grid.ofRows
private theorem box36647_13_gram102_left_eq : splitChild? row36647Orientation.signs box36647_13_gram102_run8 0 0 4 6 (-163102426405526) false = box36647_13_gram102_left := by decide +kernel

private def box36647_13_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram102_run8 0 0 4 6 (-163102426405526) true).map Grid.toRows)
private def box36647_13_gram102_right : Option (Grid 11) := box36647_13_gram102_rightRows.map Grid.ofRows
private theorem box36647_13_gram102_right_eq : splitChild? row36647Orientation.signs box36647_13_gram102_run8 0 0 4 6 (-163102426405526) true = box36647_13_gram102_right := by decide +kernel

private def box36647_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram102_left.bind (run row36647Orientation.signs 8 0x80212180813081203120321082a931763284a96476547154807374928092637243729842874263a170213270312082a9a475a38463843284765472547154708382737492437298428742a751702182a9986472547154827374928742904182a986a4a96498649264925472549154749243a882a6a46586a486949564725461547492))).map Grid.toRows)
private def box36647_13_gram103_run0 : Option (Grid 11) := box36647_13_gram103_run0Rows.map Grid.ofRows
private theorem box36647_13_gram103_run0_eq : (box36647_13_gram102_left.bind (run row36647Orientation.signs 8 0x80212180813081203120321082a931763284a96476547154807374928092637243729842874263a170213270312082a9a475a38463843284765472547154708382737492437298428742a751702182a9986472547154827374928742904182a986a4a96498649264925472549154749243a882a6a46586a486949564725461547492)) = box36647_13_gram103_run0 := by decide +kernel

private def box36647_13_gram103_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram103_run0.bind (run row36647Orientation.signs 8 0x80212180813081203120321082a931763284a96476547154807374928092637243729842874263a170213270312082a9a475a38463843284765472547154708382737492437298428742a751702182a9986472547154827374928742904182a986a4a96498649264925472549154749243a8))).map Grid.toRows)
private def box36647_13_gram103_run8 : Option (Grid 11) := box36647_13_gram103_run8Rows.map Grid.ofRows
private theorem box36647_13_gram103_run8_eq : (box36647_13_gram103_run0.bind (run row36647Orientation.signs 8 0x80212180813081203120321082a931763284a96476547154807374928092637243729842874263a170213270312082a9a475a38463843284765472547154708382737492437298428742a751702182a9986472547154827374928742904182a986a4a96498649264925472549154749243a8)) = box36647_13_gram103_run8 := by decide +kernel

private def box36647_13_gram103_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram103_run8.bind (run row36647Orientation.signs 8 0x80212180813081203120321082a931763284a96476547154807374928092637243729842874263a170213270312082a9a475a38463843284765472547154708382737492437298428742a751702182a9986472547154827374928742904182a986a4))).map Grid.toRows)
private def box36647_13_gram103_run16 : Option (Grid 11) := box36647_13_gram103_run16Rows.map Grid.ofRows
private theorem box36647_13_gram103_run16_eq : (box36647_13_gram103_run8.bind (run row36647Orientation.signs 8 0x80212180813081203120321082a931763284a96476547154807374928092637243729842874263a170213270312082a9a475a38463843284765472547154708382737492437298428742a751702182a9986472547154827374928742904182a986a4)) = box36647_13_gram103_run16 := by decide +kernel

private def box36647_13_gram103_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram103_run16.bind (run row36647Orientation.signs 8 0x80212180813081203120321082a931763284a96476547154807374928092637243729842874263a170213270312082a9a475a38463843284765472547154708382737492437298428742a751702182a99864))).map Grid.toRows)
private def box36647_13_gram103_run24 : Option (Grid 11) := box36647_13_gram103_run24Rows.map Grid.ofRows
private theorem box36647_13_gram103_run24_eq : (box36647_13_gram103_run16.bind (run row36647Orientation.signs 8 0x80212180813081203120321082a931763284a96476547154807374928092637243729842874263a170213270312082a9a475a38463843284765472547154708382737492437298428742a751702182a99864)) = box36647_13_gram103_run24 := by decide +kernel

private def box36647_13_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram103_run24.bind (run row36647Orientation.signs 8 0x80212180813081203120321082a931763284a96476547154807374928092637243729842874263a170213270312082a9a475a3846384328476547254715470838273))).map Grid.toRows)
private def box36647_13_gram103_run32 : Option (Grid 11) := box36647_13_gram103_run32Rows.map Grid.ofRows
private theorem box36647_13_gram103_run32_eq : (box36647_13_gram103_run24.bind (run row36647Orientation.signs 8 0x80212180813081203120321082a931763284a96476547154807374928092637243729842874263a170213270312082a9a475a3846384328476547254715470838273)) = box36647_13_gram103_run32 := by decide +kernel

private def box36647_13_gram103_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram103_run32.bind (run row36647Orientation.signs 8 0x80212180813081203120321082a931763284a96476547154807374928092637243729842874263a170213270312082a9a475))).map Grid.toRows)
private def box36647_13_gram103_run40 : Option (Grid 11) := box36647_13_gram103_run40Rows.map Grid.ofRows
private theorem box36647_13_gram103_run40_eq : (box36647_13_gram103_run32.bind (run row36647Orientation.signs 8 0x80212180813081203120321082a931763284a96476547154807374928092637243729842874263a170213270312082a9a475)) = box36647_13_gram103_run40 := by decide +kernel

private def box36647_13_gram103_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram103_run40.bind (run row36647Orientation.signs 8 0x80212180813081203120321082a931763284a9647654715480737492809263724372))).map Grid.toRows)
private def box36647_13_gram103_run48 : Option (Grid 11) := box36647_13_gram103_run48Rows.map Grid.ofRows
private theorem box36647_13_gram103_run48_eq : (box36647_13_gram103_run40.bind (run row36647Orientation.signs 8 0x80212180813081203120321082a931763284a9647654715480737492809263724372)) = box36647_13_gram103_run48 := by decide +kernel

private def box36647_13_gram103_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram103_run48.bind (run row36647Orientation.signs 8 0x80212180813081203120321082a931763284))).map Grid.toRows)
private def box36647_13_gram103_run56 : Option (Grid 11) := box36647_13_gram103_run56Rows.map Grid.ofRows
private theorem box36647_13_gram103_run56_eq : (box36647_13_gram103_run48.bind (run row36647Orientation.signs 8 0x80212180813081203120321082a931763284)) = box36647_13_gram103_run56 := by decide +kernel

private def box36647_13_gram103_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram103_run56.bind (run row36647Orientation.signs 1 0x8021))).map Grid.toRows)
private def box36647_13_gram103_run64 : Option (Grid 11) := box36647_13_gram103_run64Rows.map Grid.ofRows
private theorem box36647_13_gram103_run64_eq : (box36647_13_gram103_run56.bind (run row36647Orientation.signs 1 0x8021)) = box36647_13_gram103_run64 := by decide +kernel

private theorem box36647_13_gram103_run : box36647_13_gram102_left.bind (run row36647Orientation.signs 65 0x80212180813081203120321082a931763284a96476547154807374928092637243729842874263a170213270312082a9a475a38463843284765472547154708382737492437298428742a751702182a9986472547154827374928742904182a986a4a96498649264925472549154749243a882a6a46586a486949564725461547492) = box36647_13_gram103_run64 :=
  run_from_eq row36647Orientation.signs 8 57 0x80212180813081203120321082a931763284a96476547154807374928092637243729842874263a170213270312082a9a475a38463843284765472547154708382737492437298428742a751702182a9986472547154827374928742904182a986a4a96498649264925472549154749243a882a6a46586a486949564725461547492 box36647_13_gram103_run0_eq (run_from_eq row36647Orientation.signs 8 49 0x80212180813081203120321082a931763284a96476547154807374928092637243729842874263a170213270312082a9a475a38463843284765472547154708382737492437298428742a751702182a9986472547154827374928742904182a986a4a96498649264925472549154749243a8 box36647_13_gram103_run8_eq (run_from_eq row36647Orientation.signs 8 41 0x80212180813081203120321082a931763284a96476547154807374928092637243729842874263a170213270312082a9a475a38463843284765472547154708382737492437298428742a751702182a9986472547154827374928742904182a986a4 box36647_13_gram103_run16_eq (run_from_eq row36647Orientation.signs 8 33 0x80212180813081203120321082a931763284a96476547154807374928092637243729842874263a170213270312082a9a475a38463843284765472547154708382737492437298428742a751702182a99864 box36647_13_gram103_run24_eq (run_from_eq row36647Orientation.signs 8 25 0x80212180813081203120321082a931763284a96476547154807374928092637243729842874263a170213270312082a9a475a3846384328476547254715470838273 box36647_13_gram103_run32_eq (run_from_eq row36647Orientation.signs 8 17 0x80212180813081203120321082a931763284a96476547154807374928092637243729842874263a170213270312082a9a475 box36647_13_gram103_run40_eq (run_from_eq row36647Orientation.signs 8 9 0x80212180813081203120321082a931763284a9647654715480737492809263724372 box36647_13_gram103_run48_eq (run_from_eq row36647Orientation.signs 8 1 0x80212180813081203120321082a931763284 box36647_13_gram103_run56_eq (box36647_13_gram103_run64_eq))))))))

def box36647_13_gram103 : Tree 11 := .close 65 0x80212180813081203120321082a931763284a96476547154807374928092637243729842874263a170213270312082a9a475a38463843284765472547154708382737492437298428742a751702182a9986472547154827374928742904182a986a4a96498649264925472549154749243a882a6a46586a486949564725461547492
private theorem box36647_13_gram103_checked : box36647_13_gram103.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram102_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram103_run (by decide +kernel)

private def box36647_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram102_right.bind (run row36647Orientation.signs 8 0x807380929842874270429041702182a9a2654265a9649264916472549154715474924052984265424051502182a982a5a465a26542652165a964986495648564926461546542))).map Grid.toRows)
private def box36647_13_gram104_run0 : Option (Grid 11) := box36647_13_gram104_run0Rows.map Grid.ofRows
private theorem box36647_13_gram104_run0_eq : (box36647_13_gram102_right.bind (run row36647Orientation.signs 8 0x807380929842874270429041702182a9a2654265a9649264916472549154715474924052984265424051502182a982a5a465a26542652165a964986495648564926461546542)) = box36647_13_gram104_run0 := by decide +kernel

private def box36647_13_gram104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram104_run0.bind (run row36647Orientation.signs 8 0x807380929842874270429041702182a9a2654265a9649264916472549154715474924052984265424051502182a982a5a465a2654265))).map Grid.toRows)
private def box36647_13_gram104_run8 : Option (Grid 11) := box36647_13_gram104_run8Rows.map Grid.ofRows
private theorem box36647_13_gram104_run8_eq : (box36647_13_gram104_run0.bind (run row36647Orientation.signs 8 0x807380929842874270429041702182a9a2654265a9649264916472549154715474924052984265424051502182a982a5a465a2654265)) = box36647_13_gram104_run8 := by decide +kernel

private def box36647_13_gram104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram104_run8.bind (run row36647Orientation.signs 8 0x807380929842874270429041702182a9a2654265a96492649164725491547154749240529842))).map Grid.toRows)
private def box36647_13_gram104_run16 : Option (Grid 11) := box36647_13_gram104_run16Rows.map Grid.ofRows
private theorem box36647_13_gram104_run16_eq : (box36647_13_gram104_run8.bind (run row36647Orientation.signs 8 0x807380929842874270429041702182a9a2654265a96492649164725491547154749240529842)) = box36647_13_gram104_run16 := by decide +kernel

private def box36647_13_gram104_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram104_run16.bind (run row36647Orientation.signs 8 0x807380929842874270429041702182a9a2654265a964))).map Grid.toRows)
private def box36647_13_gram104_run24 : Option (Grid 11) := box36647_13_gram104_run24Rows.map Grid.ofRows
private theorem box36647_13_gram104_run24_eq : (box36647_13_gram104_run16.bind (run row36647Orientation.signs 8 0x807380929842874270429041702182a9a2654265a964)) = box36647_13_gram104_run24 := by decide +kernel

private def box36647_13_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram104_run24.bind (run row36647Orientation.signs 3 0x807380929842))).map Grid.toRows)
private def box36647_13_gram104_run32 : Option (Grid 11) := box36647_13_gram104_run32Rows.map Grid.ofRows
private theorem box36647_13_gram104_run32_eq : (box36647_13_gram104_run24.bind (run row36647Orientation.signs 3 0x807380929842)) = box36647_13_gram104_run32 := by decide +kernel

private theorem box36647_13_gram104_run : box36647_13_gram102_right.bind (run row36647Orientation.signs 35 0x807380929842874270429041702182a9a2654265a9649264916472549154715474924052984265424051502182a982a5a465a26542652165a964986495648564926461546542) = box36647_13_gram104_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x807380929842874270429041702182a9a2654265a9649264916472549154715474924052984265424051502182a982a5a465a26542652165a964986495648564926461546542 box36647_13_gram104_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x807380929842874270429041702182a9a2654265a9649264916472549154715474924052984265424051502182a982a5a465a2654265 box36647_13_gram104_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x807380929842874270429041702182a9a2654265a96492649164725491547154749240529842 box36647_13_gram104_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x807380929842874270429041702182a9a2654265a964 box36647_13_gram104_run24_eq (box36647_13_gram104_run32_eq))))

def box36647_13_gram104 : Tree 11 := .close 35 0x807380929842874270429041702182a9a2654265a9649264916472549154715474924052984265424051502182a982a5a465a26542652165a964986495648564926461546542
private theorem box36647_13_gram104_checked : box36647_13_gram104.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram102_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram104_run (by decide +kernel)

def box36647_13_gram102 : Tree 11 := .split 14 0x7254749272547492725474924051502192542154a465426595644251 4 6 (-163102426405526) box36647_13_gram103 box36647_13_gram104
private theorem box36647_13_gram102_checked : box36647_13_gram102.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram96_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram102_run box36647_13_gram102_left_eq box36647_13_gram102_right_eq box36647_13_gram103_checked box36647_13_gram104_checked

def box36647_13_gram96 : Tree 11 := .split 2 0xa2656152 4 5 (39324364909651) box36647_13_gram97 box36647_13_gram102
private theorem box36647_13_gram96_checked : box36647_13_gram96.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram95_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram96_run box36647_13_gram96_left_eq box36647_13_gram96_right_eq box36647_13_gram97_checked box36647_13_gram102_checked

private def box36647_13_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram95_right.bind (run row36647Orientation.signs 3 0xa26542656152))).map Grid.toRows)
private def box36647_13_gram105_run0 : Option (Grid 11) := box36647_13_gram105_run0Rows.map Grid.ofRows
private theorem box36647_13_gram105_run0_eq : (box36647_13_gram95_right.bind (run row36647Orientation.signs 3 0xa26542656152)) = box36647_13_gram105_run0 := by decide +kernel

private theorem box36647_13_gram105_run : box36647_13_gram95_right.bind (run row36647Orientation.signs 3 0xa26542656152) = box36647_13_gram105_run0 :=
  box36647_13_gram105_run0_eq

private def box36647_13_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram105_run0 0 0 4 5 (39324364909651) false).map Grid.toRows)
private def box36647_13_gram105_left : Option (Grid 11) := box36647_13_gram105_leftRows.map Grid.ofRows
private theorem box36647_13_gram105_left_eq : splitChild? row36647Orientation.signs box36647_13_gram105_run0 0 0 4 5 (39324364909651) false = box36647_13_gram105_left := by decide +kernel

private def box36647_13_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram105_run0 0 0 4 5 (39324364909651) true).map Grid.toRows)
private def box36647_13_gram105_right : Option (Grid 11) := box36647_13_gram105_rightRows.map Grid.ofRows
private theorem box36647_13_gram105_right_eq : splitChild? row36647Orientation.signs box36647_13_gram105_run0 0 0 4 5 (39324364909651) true = box36647_13_gram105_right := by decide +kernel

private def box36647_13_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram105_left.bind (run row36647Orientation.signs 6 0x405150212154a45242654251))).map Grid.toRows)
private def box36647_13_gram106_run0 : Option (Grid 11) := box36647_13_gram106_run0Rows.map Grid.ofRows
private theorem box36647_13_gram106_run0_eq : (box36647_13_gram105_left.bind (run row36647Orientation.signs 6 0x405150212154a45242654251)) = box36647_13_gram106_run0 := by decide +kernel

private theorem box36647_13_gram106_run : box36647_13_gram105_left.bind (run row36647Orientation.signs 6 0x405150212154a45242654251) = box36647_13_gram106_run0 :=
  box36647_13_gram106_run0_eq

private def box36647_13_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram106_run0 0 0 4 6 (-163102426405526) false).map Grid.toRows)
private def box36647_13_gram106_left : Option (Grid 11) := box36647_13_gram106_leftRows.map Grid.ofRows
private theorem box36647_13_gram106_left_eq : splitChild? row36647Orientation.signs box36647_13_gram106_run0 0 0 4 6 (-163102426405526) false = box36647_13_gram106_left := by decide +kernel

private def box36647_13_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_13_gram106_run0 0 0 4 6 (-163102426405526) true).map Grid.toRows)
private def box36647_13_gram106_right : Option (Grid 11) := box36647_13_gram106_rightRows.map Grid.ofRows
private theorem box36647_13_gram106_right_eq : splitChild? row36647Orientation.signs box36647_13_gram106_run0 0 0 4 6 (-163102426405526) true = box36647_13_gram106_right := by decide +kernel

private def box36647_13_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram106_left.bind (run row36647Orientation.signs 8 0x704240717451405171205097708380738072874270838273749280928742321082a59864725471548273874285423270312085a686a582a5328470838273749280924382437287428542327085a67254708382737492874243a8725482737492874272548273749287427254827374928742327082a998648254725474927042904186a4a964856492547254915482a67495a465869495649164))).map Grid.toRows)
private def box36647_13_gram107_run0 : Option (Grid 11) := box36647_13_gram107_run0Rows.map Grid.ofRows
private theorem box36647_13_gram107_run0_eq : (box36647_13_gram106_left.bind (run row36647Orientation.signs 8 0x704240717451405171205097708380738072874270838273749280928742321082a59864725471548273874285423270312085a686a582a5328470838273749280924382437287428542327085a67254708382737492874243a8725482737492874272548273749287427254827374928742327082a998648254725474927042904186a4a964856492547254915482a67495a465869495649164)) = box36647_13_gram107_run0 := by decide +kernel

private def box36647_13_gram107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram107_run0.bind (run row36647Orientation.signs 8 0x704240717451405171205097708380738072874270838273749280928742321082a59864725471548273874285423270312085a686a582a5328470838273749280924382437287428542327085a67254708382737492874243a8725482737492874272548273749287427254827374928742327082a998648254725474927042904186a4a96485649254))).map Grid.toRows)
private def box36647_13_gram107_run8 : Option (Grid 11) := box36647_13_gram107_run8Rows.map Grid.ofRows
private theorem box36647_13_gram107_run8_eq : (box36647_13_gram107_run0.bind (run row36647Orientation.signs 8 0x704240717451405171205097708380738072874270838273749280928742321082a59864725471548273874285423270312085a686a582a5328470838273749280924382437287428542327085a67254708382737492874243a8725482737492874272548273749287427254827374928742327082a998648254725474927042904186a4a96485649254)) = box36647_13_gram107_run8 := by decide +kernel

private def box36647_13_gram107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram107_run8.bind (run row36647Orientation.signs 8 0x704240717451405171205097708380738072874270838273749280928742321082a59864725471548273874285423270312085a686a582a5328470838273749280924382437287428542327085a67254708382737492874243a8725482737492874272548273749287427254827374928742327082a998648254))).map Grid.toRows)
private def box36647_13_gram107_run16 : Option (Grid 11) := box36647_13_gram107_run16Rows.map Grid.ofRows
private theorem box36647_13_gram107_run16_eq : (box36647_13_gram107_run8.bind (run row36647Orientation.signs 8 0x704240717451405171205097708380738072874270838273749280928742321082a59864725471548273874285423270312085a686a582a5328470838273749280924382437287428542327085a67254708382737492874243a8725482737492874272548273749287427254827374928742327082a998648254)) = box36647_13_gram107_run16 := by decide +kernel

private def box36647_13_gram107_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram107_run16.bind (run row36647Orientation.signs 8 0x704240717451405171205097708380738072874270838273749280928742321082a59864725471548273874285423270312085a686a582a5328470838273749280924382437287428542327085a67254708382737492874243a872548273749287427254827374928742))).map Grid.toRows)
private def box36647_13_gram107_run24 : Option (Grid 11) := box36647_13_gram107_run24Rows.map Grid.ofRows
private theorem box36647_13_gram107_run24_eq : (box36647_13_gram107_run16.bind (run row36647Orientation.signs 8 0x704240717451405171205097708380738072874270838273749280928742321082a59864725471548273874285423270312085a686a582a5328470838273749280924382437287428542327085a67254708382737492874243a872548273749287427254827374928742)) = box36647_13_gram107_run24 := by decide +kernel

private def box36647_13_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram107_run24.bind (run row36647Orientation.signs 8 0x704240717451405171205097708380738072874270838273749280928742321082a59864725471548273874285423270312085a686a582a5328470838273749280924382437287428542327085a67254708382737492874243a8))).map Grid.toRows)
private def box36647_13_gram107_run32 : Option (Grid 11) := box36647_13_gram107_run32Rows.map Grid.ofRows
private theorem box36647_13_gram107_run32_eq : (box36647_13_gram107_run24.bind (run row36647Orientation.signs 8 0x704240717451405171205097708380738072874270838273749280928742321082a59864725471548273874285423270312085a686a582a5328470838273749280924382437287428542327085a67254708382737492874243a8)) = box36647_13_gram107_run32 := by decide +kernel

private def box36647_13_gram107_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram107_run32.bind (run row36647Orientation.signs 8 0x704240717451405171205097708380738072874270838273749280928742321082a59864725471548273874285423270312085a686a582a5328470838273749280924382437287428542))).map Grid.toRows)
private def box36647_13_gram107_run40 : Option (Grid 11) := box36647_13_gram107_run40Rows.map Grid.ofRows
private theorem box36647_13_gram107_run40_eq : (box36647_13_gram107_run32.bind (run row36647Orientation.signs 8 0x704240717451405171205097708380738072874270838273749280928742321082a59864725471548273874285423270312085a686a582a5328470838273749280924382437287428542)) = box36647_13_gram107_run40 := by decide +kernel

private def box36647_13_gram107_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram107_run40.bind (run row36647Orientation.signs 8 0x704240717451405171205097708380738072874270838273749280928742321082a59864725471548273874285423270312085a686a582a53284))).map Grid.toRows)
private def box36647_13_gram107_run48 : Option (Grid 11) := box36647_13_gram107_run48Rows.map Grid.ofRows
private theorem box36647_13_gram107_run48_eq : (box36647_13_gram107_run40.bind (run row36647Orientation.signs 8 0x704240717451405171205097708380738072874270838273749280928742321082a59864725471548273874285423270312085a686a582a53284)) = box36647_13_gram107_run48 := by decide +kernel

private def box36647_13_gram107_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram107_run48.bind (run row36647Orientation.signs 8 0x704240717451405171205097708380738072874270838273749280928742321082a59864725471548273))).map Grid.toRows)
private def box36647_13_gram107_run56 : Option (Grid 11) := box36647_13_gram107_run56Rows.map Grid.ofRows
private theorem box36647_13_gram107_run56_eq : (box36647_13_gram107_run48.bind (run row36647Orientation.signs 8 0x704240717451405171205097708380738072874270838273749280928742321082a59864725471548273)) = box36647_13_gram107_run56 := by decide +kernel

private def box36647_13_gram107_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram107_run56.bind (run row36647Orientation.signs 8 0x7042407174514051712050977083807380728742708382737492))).map Grid.toRows)
private def box36647_13_gram107_run64 : Option (Grid 11) := box36647_13_gram107_run64Rows.map Grid.ofRows
private theorem box36647_13_gram107_run64_eq : (box36647_13_gram107_run56.bind (run row36647Orientation.signs 8 0x7042407174514051712050977083807380728742708382737492)) = box36647_13_gram107_run64 := by decide +kernel

private def box36647_13_gram107_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram107_run64.bind (run row36647Orientation.signs 5 0x70424071745140517120))).map Grid.toRows)
private def box36647_13_gram107_run72 : Option (Grid 11) := box36647_13_gram107_run72Rows.map Grid.ofRows
private theorem box36647_13_gram107_run72_eq : (box36647_13_gram107_run64.bind (run row36647Orientation.signs 5 0x70424071745140517120)) = box36647_13_gram107_run72 := by decide +kernel

private theorem box36647_13_gram107_run : box36647_13_gram106_left.bind (run row36647Orientation.signs 77 0x704240717451405171205097708380738072874270838273749280928742321082a59864725471548273874285423270312085a686a582a5328470838273749280924382437287428542327085a67254708382737492874243a8725482737492874272548273749287427254827374928742327082a998648254725474927042904186a4a964856492547254915482a67495a465869495649164) = box36647_13_gram107_run72 :=
  run_from_eq row36647Orientation.signs 8 69 0x704240717451405171205097708380738072874270838273749280928742321082a59864725471548273874285423270312085a686a582a5328470838273749280924382437287428542327085a67254708382737492874243a8725482737492874272548273749287427254827374928742327082a998648254725474927042904186a4a964856492547254915482a67495a465869495649164 box36647_13_gram107_run0_eq (run_from_eq row36647Orientation.signs 8 61 0x704240717451405171205097708380738072874270838273749280928742321082a59864725471548273874285423270312085a686a582a5328470838273749280924382437287428542327085a67254708382737492874243a8725482737492874272548273749287427254827374928742327082a998648254725474927042904186a4a96485649254 box36647_13_gram107_run8_eq (run_from_eq row36647Orientation.signs 8 53 0x704240717451405171205097708380738072874270838273749280928742321082a59864725471548273874285423270312085a686a582a5328470838273749280924382437287428542327085a67254708382737492874243a8725482737492874272548273749287427254827374928742327082a998648254 box36647_13_gram107_run16_eq (run_from_eq row36647Orientation.signs 8 45 0x704240717451405171205097708380738072874270838273749280928742321082a59864725471548273874285423270312085a686a582a5328470838273749280924382437287428542327085a67254708382737492874243a872548273749287427254827374928742 box36647_13_gram107_run24_eq (run_from_eq row36647Orientation.signs 8 37 0x704240717451405171205097708380738072874270838273749280928742321082a59864725471548273874285423270312085a686a582a5328470838273749280924382437287428542327085a67254708382737492874243a8 box36647_13_gram107_run32_eq (run_from_eq row36647Orientation.signs 8 29 0x704240717451405171205097708380738072874270838273749280928742321082a59864725471548273874285423270312085a686a582a5328470838273749280924382437287428542 box36647_13_gram107_run40_eq (run_from_eq row36647Orientation.signs 8 21 0x704240717451405171205097708380738072874270838273749280928742321082a59864725471548273874285423270312085a686a582a53284 box36647_13_gram107_run48_eq (run_from_eq row36647Orientation.signs 8 13 0x704240717451405171205097708380738072874270838273749280928742321082a59864725471548273 box36647_13_gram107_run56_eq (run_from_eq row36647Orientation.signs 8 5 0x7042407174514051712050977083807380728742708382737492 box36647_13_gram107_run64_eq (box36647_13_gram107_run72_eq)))))))))

def box36647_13_gram107 : Tree 11 := .close 77 0x704240717451405171205097708380738072874270838273749280928742321082a59864725471548273874285423270312085a686a582a5328470838273749280924382437287428542327085a67254708382737492874243a8725482737492874272548273749287427254827374928742327082a998648254725474927042904186a4a964856492547254915482a67495a465869495649164
private theorem box36647_13_gram107_checked : box36647_13_gram107.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram106_left = true :=
  Tree.checkToFrom_close_eq box36647_13_gram107_run (by decide +kernel)

private def box36647_13_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram106_right.bind (run row36647Orientation.signs 8 0x70547083408380738792749243928092709293729842904182a9a964986492649164925472549154a4524051502121a682a57495a2654265a16586a49564615461526542))).map Grid.toRows)
private def box36647_13_gram108_run0 : Option (Grid 11) := box36647_13_gram108_run0Rows.map Grid.ofRows
private theorem box36647_13_gram108_run0_eq : (box36647_13_gram106_right.bind (run row36647Orientation.signs 8 0x70547083408380738792749243928092709293729842904182a9a964986492649164925472549154a4524051502121a682a57495a2654265a16586a49564615461526542)) = box36647_13_gram108_run0 := by decide +kernel

private def box36647_13_gram108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram108_run0.bind (run row36647Orientation.signs 8 0x70547083408380738792749243928092709293729842904182a9a964986492649164925472549154a4524051502121a682a57495))).map Grid.toRows)
private def box36647_13_gram108_run8 : Option (Grid 11) := box36647_13_gram108_run8Rows.map Grid.ofRows
private theorem box36647_13_gram108_run8_eq : (box36647_13_gram108_run0.bind (run row36647Orientation.signs 8 0x70547083408380738792749243928092709293729842904182a9a964986492649164925472549154a4524051502121a682a57495)) = box36647_13_gram108_run8 := by decide +kernel

private def box36647_13_gram108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram108_run8.bind (run row36647Orientation.signs 8 0x70547083408380738792749243928092709293729842904182a9a9649864926491649254))).map Grid.toRows)
private def box36647_13_gram108_run16 : Option (Grid 11) := box36647_13_gram108_run16Rows.map Grid.ofRows
private theorem box36647_13_gram108_run16_eq : (box36647_13_gram108_run8.bind (run row36647Orientation.signs 8 0x70547083408380738792749243928092709293729842904182a9a9649864926491649254)) = box36647_13_gram108_run16 := by decide +kernel

private def box36647_13_gram108_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram108_run16.bind (run row36647Orientation.signs 8 0x7054708340838073879274924392809270929372))).map Grid.toRows)
private def box36647_13_gram108_run24 : Option (Grid 11) := box36647_13_gram108_run24Rows.map Grid.ofRows
private theorem box36647_13_gram108_run24_eq : (box36647_13_gram108_run16.bind (run row36647Orientation.signs 8 0x7054708340838073879274924392809270929372)) = box36647_13_gram108_run24 := by decide +kernel

private def box36647_13_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram108_run24.bind (run row36647Orientation.signs 2 0x70547083))).map Grid.toRows)
private def box36647_13_gram108_run32 : Option (Grid 11) := box36647_13_gram108_run32Rows.map Grid.ofRows
private theorem box36647_13_gram108_run32_eq : (box36647_13_gram108_run24.bind (run row36647Orientation.signs 2 0x70547083)) = box36647_13_gram108_run32 := by decide +kernel

private theorem box36647_13_gram108_run : box36647_13_gram106_right.bind (run row36647Orientation.signs 34 0x70547083408380738792749243928092709293729842904182a9a964986492649164925472549154a4524051502121a682a57495a2654265a16586a49564615461526542) = box36647_13_gram108_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x70547083408380738792749243928092709293729842904182a9a964986492649164925472549154a4524051502121a682a57495a2654265a16586a49564615461526542 box36647_13_gram108_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x70547083408380738792749243928092709293729842904182a9a964986492649164925472549154a4524051502121a682a57495 box36647_13_gram108_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x70547083408380738792749243928092709293729842904182a9a9649864926491649254 box36647_13_gram108_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x7054708340838073879274924392809270929372 box36647_13_gram108_run24_eq (box36647_13_gram108_run32_eq))))

def box36647_13_gram108 : Tree 11 := .close 34 0x70547083408380738792749243928092709293729842904182a9a964986492649164925472549154a4524051502121a682a57495a2654265a16586a49564615461526542
private theorem box36647_13_gram108_checked : box36647_13_gram108.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram106_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram108_run (by decide +kernel)

def box36647_13_gram106 : Tree 11 := .split 6 0x405150212154a45242654251 4 6 (-163102426405526) box36647_13_gram107 box36647_13_gram108
private theorem box36647_13_gram106_checked : box36647_13_gram106.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram105_left = true :=
  Tree.checkToFrom_split_eq box36647_13_gram106_run box36647_13_gram106_left_eq box36647_13_gram106_right_eq box36647_13_gram107_checked box36647_13_gram108_checked

private def box36647_13_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram105_right.bind (run row36647Orientation.signs 8 0x40755074708380737492809298428742904182a9986492649254725491548273749264524052874240519541502182a982a621a6a2654265a165a9649864956491649254725461547492a4526452615265429541426586a486949164925472549154a45264526152654295417495a2654265956491646452615265424251))).map Grid.toRows)
private def box36647_13_gram109_run0 : Option (Grid 11) := box36647_13_gram109_run0Rows.map Grid.ofRows
private theorem box36647_13_gram109_run0_eq : (box36647_13_gram105_right.bind (run row36647Orientation.signs 8 0x40755074708380737492809298428742904182a9986492649254725491548273749264524052874240519541502182a982a621a6a2654265a165a9649864956491649254725461547492a4526452615265429541426586a486949164925472549154a45264526152654295417495a2654265956491646452615265424251)) = box36647_13_gram109_run0 := by decide +kernel

private def box36647_13_gram109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram109_run0.bind (run row36647Orientation.signs 8 0x40755074708380737492809298428742904182a9986492649254725491548273749264524052874240519541502182a982a621a6a2654265a165a9649864956491649254725461547492a4526452615265429541426586a486949164925472549154a45264526152654295417495))).map Grid.toRows)
private def box36647_13_gram109_run8 : Option (Grid 11) := box36647_13_gram109_run8Rows.map Grid.ofRows
private theorem box36647_13_gram109_run8_eq : (box36647_13_gram109_run0.bind (run row36647Orientation.signs 8 0x40755074708380737492809298428742904182a9986492649254725491548273749264524052874240519541502182a982a621a6a2654265a165a9649864956491649254725461547492a4526452615265429541426586a486949164925472549154a45264526152654295417495)) = box36647_13_gram109_run8 := by decide +kernel

private def box36647_13_gram109_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram109_run8.bind (run row36647Orientation.signs 8 0x40755074708380737492809298428742904182a9986492649254725491548273749264524052874240519541502182a982a621a6a2654265a165a9649864956491649254725461547492a4526452615265429541426586a4869491649254))).map Grid.toRows)
private def box36647_13_gram109_run16 : Option (Grid 11) := box36647_13_gram109_run16Rows.map Grid.ofRows
private theorem box36647_13_gram109_run16_eq : (box36647_13_gram109_run8.bind (run row36647Orientation.signs 8 0x40755074708380737492809298428742904182a9986492649254725491548273749264524052874240519541502182a982a621a6a2654265a165a9649864956491649254725461547492a4526452615265429541426586a4869491649254)) = box36647_13_gram109_run16 := by decide +kernel

private def box36647_13_gram109_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram109_run16.bind (run row36647Orientation.signs 8 0x40755074708380737492809298428742904182a9986492649254725491548273749264524052874240519541502182a982a621a6a2654265a165a9649864956491649254725461547492a4526452))).map Grid.toRows)
private def box36647_13_gram109_run24 : Option (Grid 11) := box36647_13_gram109_run24Rows.map Grid.ofRows
private theorem box36647_13_gram109_run24_eq : (box36647_13_gram109_run16.bind (run row36647Orientation.signs 8 0x40755074708380737492809298428742904182a9986492649254725491548273749264524052874240519541502182a982a621a6a2654265a165a9649864956491649254725461547492a4526452)) = box36647_13_gram109_run24 := by decide +kernel

private def box36647_13_gram109_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram109_run24.bind (run row36647Orientation.signs 8 0x40755074708380737492809298428742904182a9986492649254725491548273749264524052874240519541502182a982a621a6a2654265a165a9649864))).map Grid.toRows)
private def box36647_13_gram109_run32 : Option (Grid 11) := box36647_13_gram109_run32Rows.map Grid.ofRows
private theorem box36647_13_gram109_run32_eq : (box36647_13_gram109_run24.bind (run row36647Orientation.signs 8 0x40755074708380737492809298428742904182a9986492649254725491548273749264524052874240519541502182a982a621a6a2654265a165a9649864)) = box36647_13_gram109_run32 := by decide +kernel

private def box36647_13_gram109_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram109_run32.bind (run row36647Orientation.signs 8 0x40755074708380737492809298428742904182a99864926492547254915482737492645240528742405195415021))).map Grid.toRows)
private def box36647_13_gram109_run40 : Option (Grid 11) := box36647_13_gram109_run40Rows.map Grid.ofRows
private theorem box36647_13_gram109_run40_eq : (box36647_13_gram109_run32.bind (run row36647Orientation.signs 8 0x40755074708380737492809298428742904182a99864926492547254915482737492645240528742405195415021)) = box36647_13_gram109_run40 := by decide +kernel

private def box36647_13_gram109_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram109_run40.bind (run row36647Orientation.signs 8 0x40755074708380737492809298428742904182a998649264925472549154))).map Grid.toRows)
private def box36647_13_gram109_run48 : Option (Grid 11) := box36647_13_gram109_run48Rows.map Grid.ofRows
private theorem box36647_13_gram109_run48_eq : (box36647_13_gram109_run40.bind (run row36647Orientation.signs 8 0x40755074708380737492809298428742904182a998649264925472549154)) = box36647_13_gram109_run48 := by decide +kernel

private def box36647_13_gram109_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_13_gram109_run48.bind (run row36647Orientation.signs 7 0x4075507470838073749280929842))).map Grid.toRows)
private def box36647_13_gram109_run56 : Option (Grid 11) := box36647_13_gram109_run56Rows.map Grid.ofRows
private theorem box36647_13_gram109_run56_eq : (box36647_13_gram109_run48.bind (run row36647Orientation.signs 7 0x4075507470838073749280929842)) = box36647_13_gram109_run56 := by decide +kernel

private theorem box36647_13_gram109_run : box36647_13_gram105_right.bind (run row36647Orientation.signs 63 0x40755074708380737492809298428742904182a9986492649254725491548273749264524052874240519541502182a982a621a6a2654265a165a9649864956491649254725461547492a4526452615265429541426586a486949164925472549154a45264526152654295417495a2654265956491646452615265424251) = box36647_13_gram109_run56 :=
  run_from_eq row36647Orientation.signs 8 55 0x40755074708380737492809298428742904182a9986492649254725491548273749264524052874240519541502182a982a621a6a2654265a165a9649864956491649254725461547492a4526452615265429541426586a486949164925472549154a45264526152654295417495a2654265956491646452615265424251 box36647_13_gram109_run0_eq (run_from_eq row36647Orientation.signs 8 47 0x40755074708380737492809298428742904182a9986492649254725491548273749264524052874240519541502182a982a621a6a2654265a165a9649864956491649254725461547492a4526452615265429541426586a486949164925472549154a45264526152654295417495 box36647_13_gram109_run8_eq (run_from_eq row36647Orientation.signs 8 39 0x40755074708380737492809298428742904182a9986492649254725491548273749264524052874240519541502182a982a621a6a2654265a165a9649864956491649254725461547492a4526452615265429541426586a4869491649254 box36647_13_gram109_run16_eq (run_from_eq row36647Orientation.signs 8 31 0x40755074708380737492809298428742904182a9986492649254725491548273749264524052874240519541502182a982a621a6a2654265a165a9649864956491649254725461547492a4526452 box36647_13_gram109_run24_eq (run_from_eq row36647Orientation.signs 8 23 0x40755074708380737492809298428742904182a9986492649254725491548273749264524052874240519541502182a982a621a6a2654265a165a9649864 box36647_13_gram109_run32_eq (run_from_eq row36647Orientation.signs 8 15 0x40755074708380737492809298428742904182a99864926492547254915482737492645240528742405195415021 box36647_13_gram109_run40_eq (run_from_eq row36647Orientation.signs 8 7 0x40755074708380737492809298428742904182a998649264925472549154 box36647_13_gram109_run48_eq (box36647_13_gram109_run56_eq)))))))

def box36647_13_gram109 : Tree 11 := .close 63 0x40755074708380737492809298428742904182a9986492649254725491548273749264524052874240519541502182a982a621a6a2654265a165a9649864956491649254725461547492a4526452615265429541426586a486949164925472549154a45264526152654295417495a2654265956491646452615265424251
private theorem box36647_13_gram109_checked : box36647_13_gram109.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram105_right = true :=
  Tree.checkToFrom_close_eq box36647_13_gram109_run (by decide +kernel)

def box36647_13_gram105 : Tree 11 := .split 3 0xa26542656152 4 5 (39324364909651) box36647_13_gram106 box36647_13_gram109
private theorem box36647_13_gram105_checked : box36647_13_gram105.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram95_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram105_run box36647_13_gram105_left_eq box36647_13_gram105_right_eq box36647_13_gram106_checked box36647_13_gram109_checked

def box36647_13_gram95 : Tree 11 := .split 10 0xa45221a6426591546154425142a621a661949564 5 6 (76457783358413) box36647_13_gram96 box36647_13_gram105
theorem box36647_13_gram95_checked : box36647_13_gram95.checkToFrom row36647Orientation.signs (fun _ => false) box36647_13_gram61_right = true :=
  Tree.checkToFrom_split_eq box36647_13_gram95_run box36647_13_gram95_left_eq box36647_13_gram95_right_eq box36647_13_gram96_checked box36647_13_gram105_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
