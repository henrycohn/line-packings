module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box02.Bounds

/-! # Gram checks for row 36647 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_2_gram37_run : box36647_2_gram3_right.bind (run row36647Orientation.signs 0 0x0) = box36647_2_gram3_right :=
  run_from_zero row36647Orientation.signs 0 box36647_2_gram3_right

private def box36647_2_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram3_right 0 0 4 6 (-143861397634744) false).map Grid.toRows)
private def box36647_2_gram37_left : Option (Grid 11) := box36647_2_gram37_leftRows.map Grid.ofRows
private theorem box36647_2_gram37_left_eq : splitChild? row36647Orientation.signs box36647_2_gram3_right 0 0 4 6 (-143861397634744) false = box36647_2_gram37_left := by decide +kernel

private def box36647_2_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram3_right 0 0 4 6 (-143861397634744) true).map Grid.toRows)
private def box36647_2_gram37_right : Option (Grid 11) := box36647_2_gram37_rightRows.map Grid.ofRows
private theorem box36647_2_gram37_right_eq : splitChild? row36647Orientation.signs box36647_2_gram3_right 0 0 4 6 (-143861397634744) true = box36647_2_gram37_right := by decide +kernel

private def box36647_2_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram37_left.bind (run row36647Orientation.signs 1 0xa496))).map Grid.toRows)
private def box36647_2_gram38_run0 : Option (Grid 11) := box36647_2_gram38_run0Rows.map Grid.ofRows
private theorem box36647_2_gram38_run0_eq : (box36647_2_gram37_left.bind (run row36647Orientation.signs 1 0xa496)) = box36647_2_gram38_run0 := by decide +kernel

private theorem box36647_2_gram38_run : box36647_2_gram37_left.bind (run row36647Orientation.signs 1 0xa496) = box36647_2_gram38_run0 :=
  box36647_2_gram38_run0_eq

private def box36647_2_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram38_run0 0 0 5 6 (40569534647557) false).map Grid.toRows)
private def box36647_2_gram38_left : Option (Grid 11) := box36647_2_gram38_leftRows.map Grid.ofRows
private theorem box36647_2_gram38_left_eq : splitChild? row36647Orientation.signs box36647_2_gram38_run0 0 0 5 6 (40569534647557) false = box36647_2_gram38_left := by decide +kernel

private def box36647_2_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram38_run0 0 0 5 6 (40569534647557) true).map Grid.toRows)
private def box36647_2_gram38_right : Option (Grid 11) := box36647_2_gram38_rightRows.map Grid.ofRows
private theorem box36647_2_gram38_right_eq : splitChild? row36647Orientation.signs box36647_2_gram38_run0 0 0 5 6 (40569534647557) true = box36647_2_gram38_right := by decide +kernel

private def box36647_2_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram38_left.bind (run row36647Orientation.signs 8 0x65a2a26565a221a6a2656194915465a261a5a2659564))).map Grid.toRows)
private def box36647_2_gram39_run0 : Option (Grid 11) := box36647_2_gram39_run0Rows.map Grid.ofRows
private theorem box36647_2_gram39_run0_eq : (box36647_2_gram38_left.bind (run row36647Orientation.signs 8 0x65a2a26565a221a6a2656194915465a261a5a2659564)) = box36647_2_gram39_run0 := by decide +kernel

private def box36647_2_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram39_run0.bind (run row36647Orientation.signs 3 0x65a2a26565a2))).map Grid.toRows)
private def box36647_2_gram39_run8 : Option (Grid 11) := box36647_2_gram39_run8Rows.map Grid.ofRows
private theorem box36647_2_gram39_run8_eq : (box36647_2_gram39_run0.bind (run row36647Orientation.signs 3 0x65a2a26565a2)) = box36647_2_gram39_run8 := by decide +kernel

private theorem box36647_2_gram39_run : box36647_2_gram38_left.bind (run row36647Orientation.signs 11 0x65a2a26565a221a6a2656194915465a261a5a2659564) = box36647_2_gram39_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x65a2a26565a221a6a2656194915465a261a5a2659564 box36647_2_gram39_run0_eq (box36647_2_gram39_run8_eq)

private def box36647_2_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram39_run8 0 0 4 5 (66392500394353) false).map Grid.toRows)
private def box36647_2_gram39_left : Option (Grid 11) := box36647_2_gram39_leftRows.map Grid.ofRows
private theorem box36647_2_gram39_left_eq : splitChild? row36647Orientation.signs box36647_2_gram39_run8 0 0 4 5 (66392500394353) false = box36647_2_gram39_left := by decide +kernel

private def box36647_2_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram39_run8 0 0 4 5 (66392500394353) true).map Grid.toRows)
private def box36647_2_gram39_right : Option (Grid 11) := box36647_2_gram39_rightRows.map Grid.ofRows
private theorem box36647_2_gram39_right_eq : splitChild? row36647Orientation.signs box36647_2_gram39_run8 0 0 4 5 (66392500394353) true = box36647_2_gram39_right := by decide +kernel

private def box36647_2_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram39_left.bind (run row36647Orientation.signs 8 0x92767654725474923210927676547254749231203210927676547492a062605250213120321092a674952165a9649564a452426564514251312021a5a1656154))).map Grid.toRows)
private def box36647_2_gram40_run0 : Option (Grid 11) := box36647_2_gram40_run0Rows.map Grid.ofRows
private theorem box36647_2_gram40_run0_eq : (box36647_2_gram39_left.bind (run row36647Orientation.signs 8 0x92767654725474923210927676547254749231203210927676547492a062605250213120321092a674952165a9649564a452426564514251312021a5a1656154)) = box36647_2_gram40_run0 := by decide +kernel

private def box36647_2_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram40_run0.bind (run row36647Orientation.signs 8 0x92767654725474923210927676547254749231203210927676547492a062605250213120321092a674952165a9649564))).map Grid.toRows)
private def box36647_2_gram40_run8 : Option (Grid 11) := box36647_2_gram40_run8Rows.map Grid.ofRows
private theorem box36647_2_gram40_run8_eq : (box36647_2_gram40_run0.bind (run row36647Orientation.signs 8 0x92767654725474923210927676547254749231203210927676547492a062605250213120321092a674952165a9649564)) = box36647_2_gram40_run8 := by decide +kernel

private def box36647_2_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram40_run8.bind (run row36647Orientation.signs 8 0x92767654725474923210927676547254749231203210927676547492a0626052))).map Grid.toRows)
private def box36647_2_gram40_run16 : Option (Grid 11) := box36647_2_gram40_run16Rows.map Grid.ofRows
private theorem box36647_2_gram40_run16_eq : (box36647_2_gram40_run8.bind (run row36647Orientation.signs 8 0x92767654725474923210927676547254749231203210927676547492a0626052)) = box36647_2_gram40_run16 := by decide +kernel

private def box36647_2_gram40_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram40_run16.bind (run row36647Orientation.signs 8 0x92767654725474923210927676547254))).map Grid.toRows)
private def box36647_2_gram40_run24 : Option (Grid 11) := box36647_2_gram40_run24Rows.map Grid.ofRows
private theorem box36647_2_gram40_run24_eq : (box36647_2_gram40_run16.bind (run row36647Orientation.signs 8 0x92767654725474923210927676547254)) = box36647_2_gram40_run24 := by decide +kernel

private theorem box36647_2_gram40_run : box36647_2_gram39_left.bind (run row36647Orientation.signs 32 0x92767654725474923210927676547254749231203210927676547492a062605250213120321092a674952165a9649564a452426564514251312021a5a1656154) = box36647_2_gram40_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x92767654725474923210927676547254749231203210927676547492a062605250213120321092a674952165a9649564a452426564514251312021a5a1656154 box36647_2_gram40_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x92767654725474923210927676547254749231203210927676547492a062605250213120321092a674952165a9649564 box36647_2_gram40_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x92767654725474923210927676547254749231203210927676547492a0626052 box36647_2_gram40_run16_eq (box36647_2_gram40_run24_eq)))

private def box36647_2_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram40_run24 0 0 4 6 (-173690772349879) false).map Grid.toRows)
private def box36647_2_gram40_left : Option (Grid 11) := box36647_2_gram40_leftRows.map Grid.ofRows
private theorem box36647_2_gram40_left_eq : splitChild? row36647Orientation.signs box36647_2_gram40_run24 0 0 4 6 (-173690772349879) false = box36647_2_gram40_left := by decide +kernel

private def box36647_2_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram40_run24 0 0 4 6 (-173690772349879) true).map Grid.toRows)
private def box36647_2_gram40_right : Option (Grid 11) := box36647_2_gram40_rightRows.map Grid.ofRows
private theorem box36647_2_gram40_right_eq : splitChild? row36647Orientation.signs box36647_2_gram40_run24 0 0 4 6 (-173690772349879) true = box36647_2_gram40_right := by decide +kernel

private def box36647_2_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram40_left.bind (run row36647Orientation.signs 8 0x873287208210321080a982a63184986472547083807374924372874286a190a170a1a7519041804181a6a76586a48194a96491647654925472549154715482737492a0626052874260a14051502182a67496a4659265a165216586a48694769495647654725461547492a06260a1))).map Grid.toRows)
private def box36647_2_gram41_run0 : Option (Grid 11) := box36647_2_gram41_run0Rows.map Grid.ofRows
private theorem box36647_2_gram41_run0_eq : (box36647_2_gram40_left.bind (run row36647Orientation.signs 8 0x873287208210321080a982a63184986472547083807374924372874286a190a170a1a7519041804181a6a76586a48194a96491647654925472549154715482737492a0626052874260a14051502182a67496a4659265a165216586a48694769495647654725461547492a06260a1)) = box36647_2_gram41_run0 := by decide +kernel

private def box36647_2_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram41_run0.bind (run row36647Orientation.signs 8 0x873287208210321080a982a63184986472547083807374924372874286a190a170a1a7519041804181a6a76586a48194a96491647654925472549154715482737492a0626052874260a14051502182a67496a4659265a165216586a48694))).map Grid.toRows)
private def box36647_2_gram41_run8 : Option (Grid 11) := box36647_2_gram41_run8Rows.map Grid.ofRows
private theorem box36647_2_gram41_run8_eq : (box36647_2_gram41_run0.bind (run row36647Orientation.signs 8 0x873287208210321080a982a63184986472547083807374924372874286a190a170a1a7519041804181a6a76586a48194a96491647654925472549154715482737492a0626052874260a14051502182a67496a4659265a165216586a48694)) = box36647_2_gram41_run8 := by decide +kernel

private def box36647_2_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram41_run8.bind (run row36647Orientation.signs 8 0x873287208210321080a982a63184986472547083807374924372874286a190a170a1a7519041804181a6a76586a48194a96491647654925472549154715482737492a0626052874260a140515021))).map Grid.toRows)
private def box36647_2_gram41_run16 : Option (Grid 11) := box36647_2_gram41_run16Rows.map Grid.ofRows
private theorem box36647_2_gram41_run16_eq : (box36647_2_gram41_run8.bind (run row36647Orientation.signs 8 0x873287208210321080a982a63184986472547083807374924372874286a190a170a1a7519041804181a6a76586a48194a96491647654925472549154715482737492a0626052874260a140515021)) = box36647_2_gram41_run16 := by decide +kernel

private def box36647_2_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram41_run16.bind (run row36647Orientation.signs 8 0x873287208210321080a982a63184986472547083807374924372874286a190a170a1a7519041804181a6a76586a48194a964916476549254725491547154))).map Grid.toRows)
private def box36647_2_gram41_run24 : Option (Grid 11) := box36647_2_gram41_run24Rows.map Grid.ofRows
private theorem box36647_2_gram41_run24_eq : (box36647_2_gram41_run16.bind (run row36647Orientation.signs 8 0x873287208210321080a982a63184986472547083807374924372874286a190a170a1a7519041804181a6a76586a48194a964916476549254725491547154)) = box36647_2_gram41_run24 := by decide +kernel

private def box36647_2_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram41_run24.bind (run row36647Orientation.signs 8 0x873287208210321080a982a63184986472547083807374924372874286a190a170a1a7519041804181a6a76586a4))).map Grid.toRows)
private def box36647_2_gram41_run32 : Option (Grid 11) := box36647_2_gram41_run32Rows.map Grid.ofRows
private theorem box36647_2_gram41_run32_eq : (box36647_2_gram41_run24.bind (run row36647Orientation.signs 8 0x873287208210321080a982a63184986472547083807374924372874286a190a170a1a7519041804181a6a76586a4)) = box36647_2_gram41_run32 := by decide +kernel

private def box36647_2_gram41_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram41_run32.bind (run row36647Orientation.signs 8 0x873287208210321080a982a63184986472547083807374924372874286a1))).map Grid.toRows)
private def box36647_2_gram41_run40 : Option (Grid 11) := box36647_2_gram41_run40Rows.map Grid.ofRows
private theorem box36647_2_gram41_run40_eq : (box36647_2_gram41_run32.bind (run row36647Orientation.signs 8 0x873287208210321080a982a63184986472547083807374924372874286a1)) = box36647_2_gram41_run40 := by decide +kernel

private def box36647_2_gram41_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram41_run40.bind (run row36647Orientation.signs 7 0x873287208210321080a982a63184))).map Grid.toRows)
private def box36647_2_gram41_run48 : Option (Grid 11) := box36647_2_gram41_run48Rows.map Grid.ofRows
private theorem box36647_2_gram41_run48_eq : (box36647_2_gram41_run40.bind (run row36647Orientation.signs 7 0x873287208210321080a982a63184)) = box36647_2_gram41_run48 := by decide +kernel

private theorem box36647_2_gram41_run : box36647_2_gram40_left.bind (run row36647Orientation.signs 55 0x873287208210321080a982a63184986472547083807374924372874286a190a170a1a7519041804181a6a76586a48194a96491647654925472549154715482737492a0626052874260a14051502182a67496a4659265a165216586a48694769495647654725461547492a06260a1) = box36647_2_gram41_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0x873287208210321080a982a63184986472547083807374924372874286a190a170a1a7519041804181a6a76586a48194a96491647654925472549154715482737492a0626052874260a14051502182a67496a4659265a165216586a48694769495647654725461547492a06260a1 box36647_2_gram41_run0_eq (run_from_eq row36647Orientation.signs 8 39 0x873287208210321080a982a63184986472547083807374924372874286a190a170a1a7519041804181a6a76586a48194a96491647654925472549154715482737492a0626052874260a14051502182a67496a4659265a165216586a48694 box36647_2_gram41_run8_eq (run_from_eq row36647Orientation.signs 8 31 0x873287208210321080a982a63184986472547083807374924372874286a190a170a1a7519041804181a6a76586a48194a96491647654925472549154715482737492a0626052874260a140515021 box36647_2_gram41_run16_eq (run_from_eq row36647Orientation.signs 8 23 0x873287208210321080a982a63184986472547083807374924372874286a190a170a1a7519041804181a6a76586a48194a964916476549254725491547154 box36647_2_gram41_run24_eq (run_from_eq row36647Orientation.signs 8 15 0x873287208210321080a982a63184986472547083807374924372874286a190a170a1a7519041804181a6a76586a4 box36647_2_gram41_run32_eq (run_from_eq row36647Orientation.signs 8 7 0x873287208210321080a982a63184986472547083807374924372874286a1 box36647_2_gram41_run40_eq (box36647_2_gram41_run48_eq))))))

def box36647_2_gram41 : Tree 11 := .close 55 0x873287208210321080a982a63184986472547083807374924372874286a190a170a1a7519041804181a6a76586a48194a96491647654925472549154715482737492a0626052874260a14051502182a67496a4659265a165216586a48694769495647654725461547492a06260a1
private theorem box36647_2_gram41_checked : box36647_2_gram41.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram40_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram41_run (by decide +kernel)

private def box36647_2_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram40_right.bind (run row36647Orientation.signs 8 0x70547083879274928092984282a190a1a96154619251405195419041a021502182a681a64265a165216586a486948194a9649864916491546154a462))).map Grid.toRows)
private def box36647_2_gram42_run0 : Option (Grid 11) := box36647_2_gram42_run0Rows.map Grid.ofRows
private theorem box36647_2_gram42_run0_eq : (box36647_2_gram40_right.bind (run row36647Orientation.signs 8 0x70547083879274928092984282a190a1a96154619251405195419041a021502182a681a64265a165216586a486948194a9649864916491546154a462)) = box36647_2_gram42_run0 := by decide +kernel

private def box36647_2_gram42_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram42_run0.bind (run row36647Orientation.signs 8 0x70547083879274928092984282a190a1a96154619251405195419041a021502182a681a64265a165216586a4))).map Grid.toRows)
private def box36647_2_gram42_run8 : Option (Grid 11) := box36647_2_gram42_run8Rows.map Grid.ofRows
private theorem box36647_2_gram42_run8_eq : (box36647_2_gram42_run0.bind (run row36647Orientation.signs 8 0x70547083879274928092984282a190a1a96154619251405195419041a021502182a681a64265a165216586a4)) = box36647_2_gram42_run8 := by decide +kernel

private def box36647_2_gram42_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram42_run8.bind (run row36647Orientation.signs 8 0x70547083879274928092984282a190a1a96154619251405195419041))).map Grid.toRows)
private def box36647_2_gram42_run16 : Option (Grid 11) := box36647_2_gram42_run16Rows.map Grid.ofRows
private theorem box36647_2_gram42_run16_eq : (box36647_2_gram42_run8.bind (run row36647Orientation.signs 8 0x70547083879274928092984282a190a1a96154619251405195419041)) = box36647_2_gram42_run16 := by decide +kernel

private def box36647_2_gram42_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram42_run16.bind (run row36647Orientation.signs 6 0x705470838792749280929842))).map Grid.toRows)
private def box36647_2_gram42_run24 : Option (Grid 11) := box36647_2_gram42_run24Rows.map Grid.ofRows
private theorem box36647_2_gram42_run24_eq : (box36647_2_gram42_run16.bind (run row36647Orientation.signs 6 0x705470838792749280929842)) = box36647_2_gram42_run24 := by decide +kernel

private theorem box36647_2_gram42_run : box36647_2_gram40_right.bind (run row36647Orientation.signs 30 0x70547083879274928092984282a190a1a96154619251405195419041a021502182a681a64265a165216586a486948194a9649864916491546154a462) = box36647_2_gram42_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x70547083879274928092984282a190a1a96154619251405195419041a021502182a681a64265a165216586a486948194a9649864916491546154a462 box36647_2_gram42_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x70547083879274928092984282a190a1a96154619251405195419041a021502182a681a64265a165216586a4 box36647_2_gram42_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x70547083879274928092984282a190a1a96154619251405195419041 box36647_2_gram42_run16_eq (box36647_2_gram42_run24_eq)))

def box36647_2_gram42 : Tree 11 := .close 30 0x70547083879274928092984282a190a1a96154619251405195419041a021502182a681a64265a165216586a486948194a9649864916491546154a462
private theorem box36647_2_gram42_checked : box36647_2_gram42.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram40_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram42_run (by decide +kernel)

def box36647_2_gram40 : Tree 11 := .split 32 0x92767654725474923210927676547254749231203210927676547492a062605250213120321092a674952165a9649564a452426564514251312021a5a1656154 4 6 (-173690772349879) box36647_2_gram41 box36647_2_gram42
private theorem box36647_2_gram40_checked : box36647_2_gram40.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram39_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram40_run box36647_2_gram40_left_eq box36647_2_gram40_right_eq box36647_2_gram41_checked box36647_2_gram42_checked

private def box36647_2_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram39_right.bind (run row36647Orientation.signs 8 0x40989075407550749564708380739842874270a14051502182a980a971547492a062984290a160a150a1a96182a992a682a64265a16521658694986491546154a06290626052a9616451425160515021a965a1652165956491546154))).map Grid.toRows)
private def box36647_2_gram43_run0 : Option (Grid 11) := box36647_2_gram43_run0Rows.map Grid.ofRows
private theorem box36647_2_gram43_run0_eq : (box36647_2_gram39_right.bind (run row36647Orientation.signs 8 0x40989075407550749564708380739842874270a14051502182a980a971547492a062984290a160a150a1a96182a992a682a64265a16521658694986491546154a06290626052a9616451425160515021a965a1652165956491546154)) = box36647_2_gram43_run0 := by decide +kernel

private def box36647_2_gram43_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram43_run0.bind (run row36647Orientation.signs 8 0x40989075407550749564708380739842874270a14051502182a980a971547492a062984290a160a150a1a96182a992a682a64265a16521658694986491546154a06290626052a96164514251))).map Grid.toRows)
private def box36647_2_gram43_run8 : Option (Grid 11) := box36647_2_gram43_run8Rows.map Grid.ofRows
private theorem box36647_2_gram43_run8_eq : (box36647_2_gram43_run0.bind (run row36647Orientation.signs 8 0x40989075407550749564708380739842874270a14051502182a980a971547492a062984290a160a150a1a96182a992a682a64265a16521658694986491546154a06290626052a96164514251)) = box36647_2_gram43_run8 := by decide +kernel

private def box36647_2_gram43_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram43_run8.bind (run row36647Orientation.signs 8 0x40989075407550749564708380739842874270a14051502182a980a971547492a062984290a160a150a1a96182a992a682a64265a165216586949864))).map Grid.toRows)
private def box36647_2_gram43_run16 : Option (Grid 11) := box36647_2_gram43_run16Rows.map Grid.ofRows
private theorem box36647_2_gram43_run16_eq : (box36647_2_gram43_run8.bind (run row36647Orientation.signs 8 0x40989075407550749564708380739842874270a14051502182a980a971547492a062984290a160a150a1a96182a992a682a64265a165216586949864)) = box36647_2_gram43_run16 := by decide +kernel

private def box36647_2_gram43_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram43_run16.bind (run row36647Orientation.signs 8 0x40989075407550749564708380739842874270a14051502182a980a971547492a062984290a160a150a1a961))).map Grid.toRows)
private def box36647_2_gram43_run24 : Option (Grid 11) := box36647_2_gram43_run24Rows.map Grid.ofRows
private theorem box36647_2_gram43_run24_eq : (box36647_2_gram43_run16.bind (run row36647Orientation.signs 8 0x40989075407550749564708380739842874270a14051502182a980a971547492a062984290a160a150a1a961)) = box36647_2_gram43_run24 := by decide +kernel

private def box36647_2_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram43_run24.bind (run row36647Orientation.signs 8 0x40989075407550749564708380739842874270a14051502182a980a9))).map Grid.toRows)
private def box36647_2_gram43_run32 : Option (Grid 11) := box36647_2_gram43_run32Rows.map Grid.ofRows
private theorem box36647_2_gram43_run32_eq : (box36647_2_gram43_run24.bind (run row36647Orientation.signs 8 0x40989075407550749564708380739842874270a14051502182a980a9)) = box36647_2_gram43_run32 := by decide +kernel

private def box36647_2_gram43_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram43_run32.bind (run row36647Orientation.signs 6 0x409890754075507495647083))).map Grid.toRows)
private def box36647_2_gram43_run40 : Option (Grid 11) := box36647_2_gram43_run40Rows.map Grid.ofRows
private theorem box36647_2_gram43_run40_eq : (box36647_2_gram43_run32.bind (run row36647Orientation.signs 6 0x409890754075507495647083)) = box36647_2_gram43_run40 := by decide +kernel

private theorem box36647_2_gram43_run : box36647_2_gram39_right.bind (run row36647Orientation.signs 46 0x40989075407550749564708380739842874270a14051502182a980a971547492a062984290a160a150a1a96182a992a682a64265a16521658694986491546154a06290626052a9616451425160515021a965a1652165956491546154) = box36647_2_gram43_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x40989075407550749564708380739842874270a14051502182a980a971547492a062984290a160a150a1a96182a992a682a64265a16521658694986491546154a06290626052a9616451425160515021a965a1652165956491546154 box36647_2_gram43_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x40989075407550749564708380739842874270a14051502182a980a971547492a062984290a160a150a1a96182a992a682a64265a16521658694986491546154a06290626052a96164514251 box36647_2_gram43_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x40989075407550749564708380739842874270a14051502182a980a971547492a062984290a160a150a1a96182a992a682a64265a165216586949864 box36647_2_gram43_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x40989075407550749564708380739842874270a14051502182a980a971547492a062984290a160a150a1a961 box36647_2_gram43_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x40989075407550749564708380739842874270a14051502182a980a9 box36647_2_gram43_run32_eq (box36647_2_gram43_run40_eq)))))

def box36647_2_gram43 : Tree 11 := .close 46 0x40989075407550749564708380739842874270a14051502182a980a971547492a062984290a160a150a1a96182a992a682a64265a16521658694986491546154a06290626052a9616451425160515021a965a1652165956491546154
private theorem box36647_2_gram43_checked : box36647_2_gram43.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram39_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram43_run (by decide +kernel)

def box36647_2_gram39 : Tree 11 := .split 11 0x65a2a26565a221a6a2656194915465a261a5a2659564 4 5 (66392500394353) box36647_2_gram40 box36647_2_gram43
private theorem box36647_2_gram39_checked : box36647_2_gram39.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram38_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram39_run box36647_2_gram39_left_eq box36647_2_gram39_right_eq box36647_2_gram40_checked box36647_2_gram43_checked

private theorem box36647_2_gram44_run : box36647_2_gram38_right.bind (run row36647Orientation.signs 0 0x0) = box36647_2_gram38_right :=
  run_from_zero row36647Orientation.signs 0 box36647_2_gram38_right

private def box36647_2_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram38_right 0 0 4 5 (66392500394353) false).map Grid.toRows)
private def box36647_2_gram44_left : Option (Grid 11) := box36647_2_gram44_leftRows.map Grid.ofRows
private theorem box36647_2_gram44_left_eq : splitChild? row36647Orientation.signs box36647_2_gram38_right 0 0 4 5 (66392500394353) false = box36647_2_gram44_left := by decide +kernel

private def box36647_2_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram38_right 0 0 4 5 (66392500394353) true).map Grid.toRows)
private def box36647_2_gram44_right : Option (Grid 11) := box36647_2_gram44_rightRows.map Grid.ofRows
private theorem box36647_2_gram44_right_eq : splitChild? row36647Orientation.signs box36647_2_gram38_right 0 0 4 5 (66392500394353) true = box36647_2_gram44_right := by decide +kernel

private def box36647_2_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram44_left.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_2_gram45_run0 : Option (Grid 11) := box36647_2_gram45_run0Rows.map Grid.ofRows
private theorem box36647_2_gram45_run0_eq : (box36647_2_gram44_left.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_2_gram45_run0 := by decide +kernel

private theorem box36647_2_gram45_run : box36647_2_gram44_left.bind (run row36647Orientation.signs 2 0x91549564) = box36647_2_gram45_run0 :=
  box36647_2_gram45_run0_eq

private def box36647_2_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram45_run0 0 0 4 6 (-169684363381541) false).map Grid.toRows)
private def box36647_2_gram45_left : Option (Grid 11) := box36647_2_gram45_leftRows.map Grid.ofRows
private theorem box36647_2_gram45_left_eq : splitChild? row36647Orientation.signs box36647_2_gram45_run0 0 0 4 6 (-169684363381541) false = box36647_2_gram45_left := by decide +kernel

private def box36647_2_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram45_run0 0 0 4 6 (-169684363381541) true).map Grid.toRows)
private def box36647_2_gram45_right : Option (Grid 11) := box36647_2_gram45_rightRows.map Grid.ofRows
private theorem box36647_2_gram45_right_eq : splitChild? row36647Orientation.signs box36647_2_gram45_run0 0 0 4 6 (-169684363381541) true = box36647_2_gram45_right := by decide +kernel

private def box36647_2_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram45_left.bind (run row36647Orientation.signs 8 0x21a66154a452425142a621a6a49686946194))).map Grid.toRows)
private def box36647_2_gram46_run0 : Option (Grid 11) := box36647_2_gram46_run0Rows.map Grid.ofRows
private theorem box36647_2_gram46_run0_eq : (box36647_2_gram45_left.bind (run row36647Orientation.signs 8 0x21a66154a452425142a621a6a49686946194)) = box36647_2_gram46_run0 := by decide +kernel

private def box36647_2_gram46_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram46_run0.bind (run row36647Orientation.signs 1 0x21a6))).map Grid.toRows)
private def box36647_2_gram46_run8 : Option (Grid 11) := box36647_2_gram46_run8Rows.map Grid.ofRows
private theorem box36647_2_gram46_run8_eq : (box36647_2_gram46_run0.bind (run row36647Orientation.signs 1 0x21a6)) = box36647_2_gram46_run8 := by decide +kernel

private theorem box36647_2_gram46_run : box36647_2_gram45_left.bind (run row36647Orientation.signs 9 0x21a66154a452425142a621a6a49686946194) = box36647_2_gram46_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x21a66154a452425142a621a6a49686946194 box36647_2_gram46_run0_eq (box36647_2_gram46_run8_eq)

private def box36647_2_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram46_run8 0 0 5 6 (66392500394353) false).map Grid.toRows)
private def box36647_2_gram46_left : Option (Grid 11) := box36647_2_gram46_leftRows.map Grid.ofRows
private theorem box36647_2_gram46_left_eq : splitChild? row36647Orientation.signs box36647_2_gram46_run8 0 0 5 6 (66392500394353) false = box36647_2_gram46_left := by decide +kernel

private def box36647_2_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram46_run8 0 0 5 6 (66392500394353) true).map Grid.toRows)
private def box36647_2_gram46_right : Option (Grid 11) := box36647_2_gram46_rightRows.map Grid.ofRows
private theorem box36647_2_gram46_right_eq : splitChild? row36647Orientation.signs box36647_2_gram46_run8 0 0 5 6 (66392500394353) true = box36647_2_gram46_right := by decide +kernel

private def box36647_2_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram46_left.bind (run row36647Orientation.signs 8 0x3210312032103120321092a682a6a96431207495a465a2654265216595646152))).map Grid.toRows)
private def box36647_2_gram47_run0 : Option (Grid 11) := box36647_2_gram47_run0Rows.map Grid.ofRows
private theorem box36647_2_gram47_run0_eq : (box36647_2_gram46_left.bind (run row36647Orientation.signs 8 0x3210312032103120321092a682a6a96431207495a465a2654265216595646152)) = box36647_2_gram47_run0 := by decide +kernel

private def box36647_2_gram47_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram47_run0.bind (run row36647Orientation.signs 8 0x3210312032103120321092a682a6a964))).map Grid.toRows)
private def box36647_2_gram47_run8 : Option (Grid 11) := box36647_2_gram47_run8Rows.map Grid.ofRows
private theorem box36647_2_gram47_run8_eq : (box36647_2_gram47_run0.bind (run row36647Orientation.signs 8 0x3210312032103120321092a682a6a964)) = box36647_2_gram47_run8 := by decide +kernel

private theorem box36647_2_gram47_run : box36647_2_gram46_left.bind (run row36647Orientation.signs 16 0x3210312032103120321092a682a6a96431207495a465a2654265216595646152) = box36647_2_gram47_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x3210312032103120321092a682a6a96431207495a465a2654265216595646152 box36647_2_gram47_run0_eq (box36647_2_gram47_run8_eq)

private def box36647_2_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram47_run8 0 0 4 5 (53481017520955) false).map Grid.toRows)
private def box36647_2_gram47_left : Option (Grid 11) := box36647_2_gram47_leftRows.map Grid.ofRows
private theorem box36647_2_gram47_left_eq : splitChild? row36647Orientation.signs box36647_2_gram47_run8 0 0 4 5 (53481017520955) false = box36647_2_gram47_left := by decide +kernel

private def box36647_2_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram47_run8 0 0 4 5 (53481017520955) true).map Grid.toRows)
private def box36647_2_gram47_right : Option (Grid 11) := box36647_2_gram47_rightRows.map Grid.ofRows
private theorem box36647_2_gram47_right_eq : splitChild? row36647Orientation.signs box36647_2_gram47_run8 0 0 4 5 (53481017520955) true = box36647_2_gram47_right := by decide +kernel

private def box36647_2_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram47_left.bind (run row36647Orientation.signs 8 0x72107254715470547083749240528742804181a686a4925472548273749287424051502182a6a4654265216586a49564725461547492a4524251))).map Grid.toRows)
private def box36647_2_gram48_run0 : Option (Grid 11) := box36647_2_gram48_run0Rows.map Grid.ofRows
private theorem box36647_2_gram48_run0_eq : (box36647_2_gram47_left.bind (run row36647Orientation.signs 8 0x72107254715470547083749240528742804181a686a4925472548273749287424051502182a6a4654265216586a49564725461547492a4524251)) = box36647_2_gram48_run0 := by decide +kernel

private def box36647_2_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram48_run0.bind (run row36647Orientation.signs 8 0x72107254715470547083749240528742804181a686a4925472548273749287424051502182a6a4654265))).map Grid.toRows)
private def box36647_2_gram48_run8 : Option (Grid 11) := box36647_2_gram48_run8Rows.map Grid.ofRows
private theorem box36647_2_gram48_run8_eq : (box36647_2_gram48_run0.bind (run row36647Orientation.signs 8 0x72107254715470547083749240528742804181a686a4925472548273749287424051502182a6a4654265)) = box36647_2_gram48_run8 := by decide +kernel

private def box36647_2_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram48_run8.bind (run row36647Orientation.signs 8 0x72107254715470547083749240528742804181a686a492547254))).map Grid.toRows)
private def box36647_2_gram48_run16 : Option (Grid 11) := box36647_2_gram48_run16Rows.map Grid.ofRows
private theorem box36647_2_gram48_run16_eq : (box36647_2_gram48_run8.bind (run row36647Orientation.signs 8 0x72107254715470547083749240528742804181a686a492547254)) = box36647_2_gram48_run16 := by decide +kernel

private def box36647_2_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram48_run16.bind (run row36647Orientation.signs 5 0x72107254715470547083))).map Grid.toRows)
private def box36647_2_gram48_run24 : Option (Grid 11) := box36647_2_gram48_run24Rows.map Grid.ofRows
private theorem box36647_2_gram48_run24_eq : (box36647_2_gram48_run16.bind (run row36647Orientation.signs 5 0x72107254715470547083)) = box36647_2_gram48_run24 := by decide +kernel

private theorem box36647_2_gram48_run : box36647_2_gram47_left.bind (run row36647Orientation.signs 29 0x72107254715470547083749240528742804181a686a4925472548273749287424051502182a6a4654265216586a49564725461547492a4524251) = box36647_2_gram48_run24 :=
  run_from_eq row36647Orientation.signs 8 21 0x72107254715470547083749240528742804181a686a4925472548273749287424051502182a6a4654265216586a49564725461547492a4524251 box36647_2_gram48_run0_eq (run_from_eq row36647Orientation.signs 8 13 0x72107254715470547083749240528742804181a686a4925472548273749287424051502182a6a4654265 box36647_2_gram48_run8_eq (run_from_eq row36647Orientation.signs 8 5 0x72107254715470547083749240528742804181a686a492547254 box36647_2_gram48_run16_eq (box36647_2_gram48_run24_eq)))

def box36647_2_gram48 : Tree 11 := .close 29 0x72107254715470547083749240528742804181a686a4925472548273749287424051502182a6a4654265216586a49564725461547492a4524251
private theorem box36647_2_gram48_checked : box36647_2_gram48.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram47_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram48_run (by decide +kernel)

private def box36647_2_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram47_right.bind (run row36647Orientation.signs 8 0x704240717451725140515021217071207154705470837492874280419254725482737492405287424051502181a64265216595647254615474924251))).map Grid.toRows)
private def box36647_2_gram49_run0 : Option (Grid 11) := box36647_2_gram49_run0Rows.map Grid.ofRows
private theorem box36647_2_gram49_run0_eq : (box36647_2_gram47_right.bind (run row36647Orientation.signs 8 0x704240717451725140515021217071207154705470837492874280419254725482737492405287424051502181a64265216595647254615474924251)) = box36647_2_gram49_run0 := by decide +kernel

private def box36647_2_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram49_run0.bind (run row36647Orientation.signs 8 0x7042407174517251405150212170712071547054708374928742804192547254827374924052874240515021))).map Grid.toRows)
private def box36647_2_gram49_run8 : Option (Grid 11) := box36647_2_gram49_run8Rows.map Grid.ofRows
private theorem box36647_2_gram49_run8_eq : (box36647_2_gram49_run0.bind (run row36647Orientation.signs 8 0x7042407174517251405150212170712071547054708374928742804192547254827374924052874240515021)) = box36647_2_gram49_run8 := by decide +kernel

private def box36647_2_gram49_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram49_run8.bind (run row36647Orientation.signs 8 0x70424071745172514051502121707120715470547083749287428041))).map Grid.toRows)
private def box36647_2_gram49_run16 : Option (Grid 11) := box36647_2_gram49_run16Rows.map Grid.ofRows
private theorem box36647_2_gram49_run16_eq : (box36647_2_gram49_run8.bind (run row36647Orientation.signs 8 0x70424071745172514051502121707120715470547083749287428041)) = box36647_2_gram49_run16 := by decide +kernel

private def box36647_2_gram49_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram49_run16.bind (run row36647Orientation.signs 6 0x704240717451725140515021))).map Grid.toRows)
private def box36647_2_gram49_run24 : Option (Grid 11) := box36647_2_gram49_run24Rows.map Grid.ofRows
private theorem box36647_2_gram49_run24_eq : (box36647_2_gram49_run16.bind (run row36647Orientation.signs 6 0x704240717451725140515021)) = box36647_2_gram49_run24 := by decide +kernel

private theorem box36647_2_gram49_run : box36647_2_gram47_right.bind (run row36647Orientation.signs 30 0x704240717451725140515021217071207154705470837492874280419254725482737492405287424051502181a64265216595647254615474924251) = box36647_2_gram49_run24 :=
  run_from_eq row36647Orientation.signs 8 22 0x704240717451725140515021217071207154705470837492874280419254725482737492405287424051502181a64265216595647254615474924251 box36647_2_gram49_run0_eq (run_from_eq row36647Orientation.signs 8 14 0x7042407174517251405150212170712071547054708374928742804192547254827374924052874240515021 box36647_2_gram49_run8_eq (run_from_eq row36647Orientation.signs 8 6 0x70424071745172514051502121707120715470547083749287428041 box36647_2_gram49_run16_eq (box36647_2_gram49_run24_eq)))

def box36647_2_gram49 : Tree 11 := .close 30 0x704240717451725140515021217071207154705470837492874280419254725482737492405287424051502181a64265216595647254615474924251
private theorem box36647_2_gram49_checked : box36647_2_gram49.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram47_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram49_run (by decide +kernel)

def box36647_2_gram47 : Tree 11 := .split 16 0x3210312032103120321092a682a6a96431207495a465a2654265216595646152 4 5 (53481017520955) box36647_2_gram48 box36647_2_gram49
private theorem box36647_2_gram47_checked : box36647_2_gram47.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram46_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram47_run box36647_2_gram47_left_eq box36647_2_gram47_right_eq box36647_2_gram48_checked box36647_2_gram49_checked

private theorem box36647_2_gram50_run : box36647_2_gram46_right.bind (run row36647Orientation.signs 0 0x0) = box36647_2_gram46_right :=
  run_from_zero row36647Orientation.signs 0 box36647_2_gram46_right

private def box36647_2_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram46_right 0 0 5 6 (79303983267751) false).map Grid.toRows)
private def box36647_2_gram50_left : Option (Grid 11) := box36647_2_gram50_leftRows.map Grid.ofRows
private theorem box36647_2_gram50_left_eq : splitChild? row36647Orientation.signs box36647_2_gram46_right 0 0 5 6 (79303983267751) false = box36647_2_gram50_left := by decide +kernel

private def box36647_2_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram46_right 0 0 5 6 (79303983267751) true).map Grid.toRows)
private def box36647_2_gram50_right : Option (Grid 11) := box36647_2_gram50_rightRows.map Grid.ofRows
private theorem box36647_2_gram50_right_eq : splitChild? row36647Orientation.signs box36647_2_gram46_right 0 0 5 6 (79303983267751) true = box36647_2_gram50_right := by decide +kernel

private def box36647_2_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram50_left.bind (run row36647Orientation.signs 8 0x7054708380737492874292519541821082a68194918491647254915461547054749264526152546142516541804181a67495a2654265a165956492546154645261525461425140516541502142652165869495646154645261525461425165416154615254616541426561546152))).map Grid.toRows)
private def box36647_2_gram51_run0 : Option (Grid 11) := box36647_2_gram51_run0Rows.map Grid.ofRows
private theorem box36647_2_gram51_run0_eq : (box36647_2_gram50_left.bind (run row36647Orientation.signs 8 0x7054708380737492874292519541821082a68194918491647254915461547054749264526152546142516541804181a67495a2654265a165956492546154645261525461425140516541502142652165869495646154645261525461425165416154615254616541426561546152)) = box36647_2_gram51_run0 := by decide +kernel

private def box36647_2_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram51_run0.bind (run row36647Orientation.signs 8 0x7054708380737492874292519541821082a68194918491647254915461547054749264526152546142516541804181a67495a2654265a1659564925461546452615254614251405165415021426521658694956461546452615254614251))).map Grid.toRows)
private def box36647_2_gram51_run8 : Option (Grid 11) := box36647_2_gram51_run8Rows.map Grid.ofRows
private theorem box36647_2_gram51_run8_eq : (box36647_2_gram51_run0.bind (run row36647Orientation.signs 8 0x7054708380737492874292519541821082a68194918491647254915461547054749264526152546142516541804181a67495a2654265a1659564925461546452615254614251405165415021426521658694956461546452615254614251)) = box36647_2_gram51_run8 := by decide +kernel

private def box36647_2_gram51_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram51_run8.bind (run row36647Orientation.signs 8 0x7054708380737492874292519541821082a68194918491647254915461547054749264526152546142516541804181a67495a2654265a16595649254615464526152546142514051654150214265))).map Grid.toRows)
private def box36647_2_gram51_run16 : Option (Grid 11) := box36647_2_gram51_run16Rows.map Grid.ofRows
private theorem box36647_2_gram51_run16_eq : (box36647_2_gram51_run8.bind (run row36647Orientation.signs 8 0x7054708380737492874292519541821082a68194918491647254915461547054749264526152546142516541804181a67495a2654265a16595649254615464526152546142514051654150214265)) = box36647_2_gram51_run16 := by decide +kernel

private def box36647_2_gram51_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram51_run16.bind (run row36647Orientation.signs 8 0x7054708380737492874292519541821082a68194918491647254915461547054749264526152546142516541804181a67495a2654265a165956492546154))).map Grid.toRows)
private def box36647_2_gram51_run24 : Option (Grid 11) := box36647_2_gram51_run24Rows.map Grid.ofRows
private theorem box36647_2_gram51_run24_eq : (box36647_2_gram51_run16.bind (run row36647Orientation.signs 8 0x7054708380737492874292519541821082a68194918491647254915461547054749264526152546142516541804181a67495a2654265a165956492546154)) = box36647_2_gram51_run24 := by decide +kernel

private def box36647_2_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram51_run24.bind (run row36647Orientation.signs 8 0x7054708380737492874292519541821082a681949184916472549154615470547492645261525461425165418041))).map Grid.toRows)
private def box36647_2_gram51_run32 : Option (Grid 11) := box36647_2_gram51_run32Rows.map Grid.ofRows
private theorem box36647_2_gram51_run32_eq : (box36647_2_gram51_run24.bind (run row36647Orientation.signs 8 0x7054708380737492874292519541821082a681949184916472549154615470547492645261525461425165418041)) = box36647_2_gram51_run32 := by decide +kernel

private def box36647_2_gram51_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram51_run32.bind (run row36647Orientation.signs 8 0x7054708380737492874292519541821082a6819491849164725491546154))).map Grid.toRows)
private def box36647_2_gram51_run40 : Option (Grid 11) := box36647_2_gram51_run40Rows.map Grid.ofRows
private theorem box36647_2_gram51_run40_eq : (box36647_2_gram51_run32.bind (run row36647Orientation.signs 8 0x7054708380737492874292519541821082a6819491849164725491546154)) = box36647_2_gram51_run40 := by decide +kernel

private def box36647_2_gram51_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram51_run40.bind (run row36647Orientation.signs 7 0x7054708380737492874292519541))).map Grid.toRows)
private def box36647_2_gram51_run48 : Option (Grid 11) := box36647_2_gram51_run48Rows.map Grid.ofRows
private theorem box36647_2_gram51_run48_eq : (box36647_2_gram51_run40.bind (run row36647Orientation.signs 7 0x7054708380737492874292519541)) = box36647_2_gram51_run48 := by decide +kernel

private theorem box36647_2_gram51_run : box36647_2_gram50_left.bind (run row36647Orientation.signs 55 0x7054708380737492874292519541821082a68194918491647254915461547054749264526152546142516541804181a67495a2654265a165956492546154645261525461425140516541502142652165869495646154645261525461425165416154615254616541426561546152) = box36647_2_gram51_run48 :=
  run_from_eq row36647Orientation.signs 8 47 0x7054708380737492874292519541821082a68194918491647254915461547054749264526152546142516541804181a67495a2654265a165956492546154645261525461425140516541502142652165869495646154645261525461425165416154615254616541426561546152 box36647_2_gram51_run0_eq (run_from_eq row36647Orientation.signs 8 39 0x7054708380737492874292519541821082a68194918491647254915461547054749264526152546142516541804181a67495a2654265a1659564925461546452615254614251405165415021426521658694956461546452615254614251 box36647_2_gram51_run8_eq (run_from_eq row36647Orientation.signs 8 31 0x7054708380737492874292519541821082a68194918491647254915461547054749264526152546142516541804181a67495a2654265a16595649254615464526152546142514051654150214265 box36647_2_gram51_run16_eq (run_from_eq row36647Orientation.signs 8 23 0x7054708380737492874292519541821082a68194918491647254915461547054749264526152546142516541804181a67495a2654265a165956492546154 box36647_2_gram51_run24_eq (run_from_eq row36647Orientation.signs 8 15 0x7054708380737492874292519541821082a681949184916472549154615470547492645261525461425165418041 box36647_2_gram51_run32_eq (run_from_eq row36647Orientation.signs 8 7 0x7054708380737492874292519541821082a6819491849164725491546154 box36647_2_gram51_run40_eq (box36647_2_gram51_run48_eq))))))

def box36647_2_gram51 : Tree 11 := .close 55 0x7054708380737492874292519541821082a68194918491647254915461547054749264526152546142516541804181a67495a2654265a165956492546154645261525461425140516541502142652165869495646154645261525461425165416154615254616541426561546152
private theorem box36647_2_gram51_checked : box36647_2_gram51.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram50_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram51_run (by decide +kernel)

private def box36647_2_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram50_right.bind (run row36647Orientation.signs 3 0x654161546152))).map Grid.toRows)
private def box36647_2_gram52_run0 : Option (Grid 11) := box36647_2_gram52_run0Rows.map Grid.ofRows
private theorem box36647_2_gram52_run0_eq : (box36647_2_gram50_right.bind (run row36647Orientation.signs 3 0x654161546152)) = box36647_2_gram52_run0 := by decide +kernel

private theorem box36647_2_gram52_run : box36647_2_gram50_right.bind (run row36647Orientation.signs 3 0x654161546152) = box36647_2_gram52_run0 :=
  box36647_2_gram52_run0_eq

def box36647_2_gram52 : Tree 11 := .close 3 0x654161546152
private theorem box36647_2_gram52_checked : box36647_2_gram52.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram50_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram52_run (by decide +kernel)

def box36647_2_gram50 : Tree 11 := .split 0 0x0 5 6 (79303983267751) box36647_2_gram51 box36647_2_gram52
private theorem box36647_2_gram50_checked : box36647_2_gram50.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram46_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram50_run box36647_2_gram50_left_eq box36647_2_gram50_right_eq box36647_2_gram51_checked box36647_2_gram52_checked

def box36647_2_gram46 : Tree 11 := .split 9 0x21a66154a452425142a621a6a49686946194 5 6 (66392500394353) box36647_2_gram47 box36647_2_gram50
private theorem box36647_2_gram46_checked : box36647_2_gram46.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram45_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram46_run box36647_2_gram46_left_eq box36647_2_gram46_right_eq box36647_2_gram47_checked box36647_2_gram50_checked

private def box36647_2_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram45_right.bind (run row36647Orientation.signs 8 0x65424251426554626542425142a621a66194))).map Grid.toRows)
private def box36647_2_gram53_run0 : Option (Grid 11) := box36647_2_gram53_run0Rows.map Grid.ofRows
private theorem box36647_2_gram53_run0_eq : (box36647_2_gram45_right.bind (run row36647Orientation.signs 8 0x65424251426554626542425142a621a66194)) = box36647_2_gram53_run0 := by decide +kernel

private def box36647_2_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram53_run0.bind (run row36647Orientation.signs 1 0x6542))).map Grid.toRows)
private def box36647_2_gram53_run8 : Option (Grid 11) := box36647_2_gram53_run8Rows.map Grid.ofRows
private theorem box36647_2_gram53_run8_eq : (box36647_2_gram53_run0.bind (run row36647Orientation.signs 1 0x6542)) = box36647_2_gram53_run8 := by decide +kernel

private theorem box36647_2_gram53_run : box36647_2_gram45_right.bind (run row36647Orientation.signs 9 0x65424251426554626542425142a621a66194) = box36647_2_gram53_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x65424251426554626542425142a621a66194 box36647_2_gram53_run0_eq (box36647_2_gram53_run8_eq)

def box36647_2_gram53 : Tree 11 := .close 9 0x65424251426554626542425142a621a66194
private theorem box36647_2_gram53_checked : box36647_2_gram53.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram45_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram53_run (by decide +kernel)

def box36647_2_gram45 : Tree 11 := .split 2 0x91549564 4 6 (-169684363381541) box36647_2_gram46 box36647_2_gram53
private theorem box36647_2_gram45_checked : box36647_2_gram45.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram44_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram45_run box36647_2_gram45_left_eq box36647_2_gram45_right_eq box36647_2_gram46_checked box36647_2_gram53_checked

private def box36647_2_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram44_right.bind (run row36647Orientation.signs 5 0x615221a6619491549564))).map Grid.toRows)
private def box36647_2_gram54_run0 : Option (Grid 11) := box36647_2_gram54_run0Rows.map Grid.ofRows
private theorem box36647_2_gram54_run0_eq : (box36647_2_gram44_right.bind (run row36647Orientation.signs 5 0x615221a6619491549564)) = box36647_2_gram54_run0 := by decide +kernel

private theorem box36647_2_gram54_run : box36647_2_gram44_right.bind (run row36647Orientation.signs 5 0x615221a6619491549564) = box36647_2_gram54_run0 :=
  box36647_2_gram54_run0_eq

private def box36647_2_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram54_run0 0 0 4 6 (-169684363381541) false).map Grid.toRows)
private def box36647_2_gram54_left : Option (Grid 11) := box36647_2_gram54_leftRows.map Grid.ofRows
private theorem box36647_2_gram54_left_eq : splitChild? row36647Orientation.signs box36647_2_gram54_run0 0 0 4 6 (-169684363381541) false = box36647_2_gram54_left := by decide +kernel

private def box36647_2_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram54_run0 0 0 4 6 (-169684363381541) true).map Grid.toRows)
private def box36647_2_gram54_right : Option (Grid 11) := box36647_2_gram54_rightRows.map Grid.ofRows
private theorem box36647_2_gram54_right_eq : splitChild? row36647Orientation.signs box36647_2_gram54_run0 0 0 4 6 (-169684363381541) true = box36647_2_gram54_right := by decide +kernel

private def box36647_2_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram54_left.bind (run row36647Orientation.signs 8 0x425121a66194a964915442a6a49686949564))).map Grid.toRows)
private def box36647_2_gram55_run0 : Option (Grid 11) := box36647_2_gram55_run0Rows.map Grid.ofRows
private theorem box36647_2_gram55_run0_eq : (box36647_2_gram54_left.bind (run row36647Orientation.signs 8 0x425121a66194a964915442a6a49686949564)) = box36647_2_gram55_run0 := by decide +kernel

private def box36647_2_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram55_run0.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_2_gram55_run8 : Option (Grid 11) := box36647_2_gram55_run8Rows.map Grid.ofRows
private theorem box36647_2_gram55_run8_eq : (box36647_2_gram55_run0.bind (run row36647Orientation.signs 1 0x4251)) = box36647_2_gram55_run8 := by decide +kernel

private theorem box36647_2_gram55_run : box36647_2_gram54_left.bind (run row36647Orientation.signs 9 0x425121a66194a964915442a6a49686949564) = box36647_2_gram55_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x425121a66194a964915442a6a49686949564 box36647_2_gram55_run0_eq (box36647_2_gram55_run8_eq)

private def box36647_2_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram55_run8 0 0 5 6 (66392500394353) false).map Grid.toRows)
private def box36647_2_gram55_left : Option (Grid 11) := box36647_2_gram55_leftRows.map Grid.ofRows
private theorem box36647_2_gram55_left_eq : splitChild? row36647Orientation.signs box36647_2_gram55_run8 0 0 5 6 (66392500394353) false = box36647_2_gram55_left := by decide +kernel

private def box36647_2_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram55_run8 0 0 5 6 (66392500394353) true).map Grid.toRows)
private def box36647_2_gram55_right : Option (Grid 11) := box36647_2_gram55_rightRows.map Grid.ofRows
private theorem box36647_2_gram55_right_eq : splitChild? row36647Orientation.signs box36647_2_gram55_run8 0 0 5 6 (66392500394353) true = box36647_2_gram55_right := by decide +kernel

private def box36647_2_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram55_left.bind (run row36647Orientation.signs 8 0x321031203210312032103120321092a6a961312082a681a67495a26542652165956461546152))).map Grid.toRows)
private def box36647_2_gram56_run0 : Option (Grid 11) := box36647_2_gram56_run0Rows.map Grid.ofRows
private theorem box36647_2_gram56_run0_eq : (box36647_2_gram55_left.bind (run row36647Orientation.signs 8 0x321031203210312032103120321092a6a961312082a681a67495a26542652165956461546152)) = box36647_2_gram56_run0 := by decide +kernel

private def box36647_2_gram56_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram56_run0.bind (run row36647Orientation.signs 8 0x321031203210312032103120321092a6a961312082a6))).map Grid.toRows)
private def box36647_2_gram56_run8 : Option (Grid 11) := box36647_2_gram56_run8Rows.map Grid.ofRows
private theorem box36647_2_gram56_run8_eq : (box36647_2_gram56_run0.bind (run row36647Orientation.signs 8 0x321031203210312032103120321092a6a961312082a6)) = box36647_2_gram56_run8 := by decide +kernel

private def box36647_2_gram56_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram56_run8.bind (run row36647Orientation.signs 3 0x321031203210))).map Grid.toRows)
private def box36647_2_gram56_run16 : Option (Grid 11) := box36647_2_gram56_run16Rows.map Grid.ofRows
private theorem box36647_2_gram56_run16_eq : (box36647_2_gram56_run8.bind (run row36647Orientation.signs 3 0x321031203210)) = box36647_2_gram56_run16 := by decide +kernel

private theorem box36647_2_gram56_run : box36647_2_gram55_left.bind (run row36647Orientation.signs 19 0x321031203210312032103120321092a6a961312082a681a67495a26542652165956461546152) = box36647_2_gram56_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x321031203210312032103120321092a6a961312082a681a67495a26542652165956461546152 box36647_2_gram56_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x321031203210312032103120321092a6a961312082a6 box36647_2_gram56_run8_eq (box36647_2_gram56_run16_eq))

private def box36647_2_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram56_run16 0 0 4 5 (79303983267751) false).map Grid.toRows)
private def box36647_2_gram56_left : Option (Grid 11) := box36647_2_gram56_leftRows.map Grid.ofRows
private theorem box36647_2_gram56_left_eq : splitChild? row36647Orientation.signs box36647_2_gram56_run16 0 0 4 5 (79303983267751) false = box36647_2_gram56_left := by decide +kernel

private def box36647_2_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram56_run16 0 0 4 5 (79303983267751) true).map Grid.toRows)
private def box36647_2_gram56_right : Option (Grid 11) := box36647_2_gram56_rightRows.map Grid.ofRows
private theorem box36647_2_gram56_right_eq : splitChild? row36647Orientation.signs box36647_2_gram56_run16 0 0 4 5 (79303983267751) true = box36647_2_gram56_right := by decide +kernel

private def box36647_2_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram56_left.bind (run row36647Orientation.signs 8 0x42a882a686a486948273a462a4528742645142518230321082a6a265426586a431847254807374924372a462a452615287426542702181a64265216582547254715461547492546242518541))).map Grid.toRows)
private def box36647_2_gram57_run0 : Option (Grid 11) := box36647_2_gram57_run0Rows.map Grid.ofRows
private theorem box36647_2_gram57_run0_eq : (box36647_2_gram56_left.bind (run row36647Orientation.signs 8 0x42a882a686a486948273a462a4528742645142518230321082a6a265426586a431847254807374924372a462a452615287426542702181a64265216582547254715461547492546242518541)) = box36647_2_gram57_run0 := by decide +kernel

private def box36647_2_gram57_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram57_run0.bind (run row36647Orientation.signs 8 0x42a882a686a486948273a462a4528742645142518230321082a6a265426586a431847254807374924372a462a452615287426542702181a642652165))).map Grid.toRows)
private def box36647_2_gram57_run8 : Option (Grid 11) := box36647_2_gram57_run8Rows.map Grid.ofRows
private theorem box36647_2_gram57_run8_eq : (box36647_2_gram57_run0.bind (run row36647Orientation.signs 8 0x42a882a686a486948273a462a4528742645142518230321082a6a265426586a431847254807374924372a462a452615287426542702181a642652165)) = box36647_2_gram57_run8 := by decide +kernel

private def box36647_2_gram57_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram57_run8.bind (run row36647Orientation.signs 8 0x42a882a686a486948273a462a4528742645142518230321082a6a265426586a431847254807374924372a462))).map Grid.toRows)
private def box36647_2_gram57_run16 : Option (Grid 11) := box36647_2_gram57_run16Rows.map Grid.ofRows
private theorem box36647_2_gram57_run16_eq : (box36647_2_gram57_run8.bind (run row36647Orientation.signs 8 0x42a882a686a486948273a462a4528742645142518230321082a6a265426586a431847254807374924372a462)) = box36647_2_gram57_run16 := by decide +kernel

private def box36647_2_gram57_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram57_run16.bind (run row36647Orientation.signs 8 0x42a882a686a486948273a462a4528742645142518230321082a6a265))).map Grid.toRows)
private def box36647_2_gram57_run24 : Option (Grid 11) := box36647_2_gram57_run24Rows.map Grid.ofRows
private theorem box36647_2_gram57_run24_eq : (box36647_2_gram57_run16.bind (run row36647Orientation.signs 8 0x42a882a686a486948273a462a4528742645142518230321082a6a265)) = box36647_2_gram57_run24 := by decide +kernel

private def box36647_2_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram57_run24.bind (run row36647Orientation.signs 6 0x42a882a686a486948273a462))).map Grid.toRows)
private def box36647_2_gram57_run32 : Option (Grid 11) := box36647_2_gram57_run32Rows.map Grid.ofRows
private theorem box36647_2_gram57_run32_eq : (box36647_2_gram57_run24.bind (run row36647Orientation.signs 6 0x42a882a686a486948273a462)) = box36647_2_gram57_run32 := by decide +kernel

private theorem box36647_2_gram57_run : box36647_2_gram56_left.bind (run row36647Orientation.signs 38 0x42a882a686a486948273a462a4528742645142518230321082a6a265426586a431847254807374924372a462a452615287426542702181a64265216582547254715461547492546242518541) = box36647_2_gram57_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x42a882a686a486948273a462a4528742645142518230321082a6a265426586a431847254807374924372a462a452615287426542702181a64265216582547254715461547492546242518541 box36647_2_gram57_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x42a882a686a486948273a462a4528742645142518230321082a6a265426586a431847254807374924372a462a452615287426542702181a642652165 box36647_2_gram57_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x42a882a686a486948273a462a4528742645142518230321082a6a265426586a431847254807374924372a462 box36647_2_gram57_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x42a882a686a486948273a462a4528742645142518230321082a6a265 box36647_2_gram57_run24_eq (box36647_2_gram57_run32_eq))))

def box36647_2_gram57 : Tree 11 := .close 38 0x42a882a686a486948273a462a4528742645142518230321082a6a265426586a431847254807374924372a462a452615287426542702181a64265216582547254715461547492546242518541
private theorem box36647_2_gram57_checked : box36647_2_gram57.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram56_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram57_run (by decide +kernel)

private def box36647_2_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram56_right.bind (run row36647Orientation.signs 3 0x546265424251))).map Grid.toRows)
private def box36647_2_gram58_run0 : Option (Grid 11) := box36647_2_gram58_run0Rows.map Grid.ofRows
private theorem box36647_2_gram58_run0_eq : (box36647_2_gram56_right.bind (run row36647Orientation.signs 3 0x546265424251)) = box36647_2_gram58_run0 := by decide +kernel

private theorem box36647_2_gram58_run : box36647_2_gram56_right.bind (run row36647Orientation.signs 3 0x546265424251) = box36647_2_gram58_run0 :=
  box36647_2_gram58_run0_eq

def box36647_2_gram58 : Tree 11 := .close 3 0x546265424251
private theorem box36647_2_gram58_checked : box36647_2_gram58.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram56_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram58_run (by decide +kernel)

def box36647_2_gram56 : Tree 11 := .split 19 0x321031203210312032103120321092a6a961312082a681a67495a26542652165956461546152 4 5 (79303983267751) box36647_2_gram57 box36647_2_gram58
private theorem box36647_2_gram56_checked : box36647_2_gram56.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram55_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram56_run box36647_2_gram56_left_eq box36647_2_gram56_right_eq box36647_2_gram57_checked box36647_2_gram58_checked

private def box36647_2_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram55_right.bind (run row36647Orientation.signs 8 0x6542425142a65462a45242a6a45242a6a465a265))).map Grid.toRows)
private def box36647_2_gram59_run0 : Option (Grid 11) := box36647_2_gram59_run0Rows.map Grid.ofRows
private theorem box36647_2_gram59_run0_eq : (box36647_2_gram55_right.bind (run row36647Orientation.signs 8 0x6542425142a65462a45242a6a45242a6a465a265)) = box36647_2_gram59_run0 := by decide +kernel

private def box36647_2_gram59_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram59_run0.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_2_gram59_run8 : Option (Grid 11) := box36647_2_gram59_run8Rows.map Grid.ofRows
private theorem box36647_2_gram59_run8_eq : (box36647_2_gram59_run0.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_2_gram59_run8 := by decide +kernel

private theorem box36647_2_gram59_run : box36647_2_gram55_right.bind (run row36647Orientation.signs 10 0x6542425142a65462a45242a6a45242a6a465a265) = box36647_2_gram59_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x6542425142a65462a45242a6a45242a6a465a265 box36647_2_gram59_run0_eq (box36647_2_gram59_run8_eq)

def box36647_2_gram59 : Tree 11 := .close 10 0x6542425142a65462a45242a6a45242a6a465a265
private theorem box36647_2_gram59_checked : box36647_2_gram59.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram55_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram59_run (by decide +kernel)

def box36647_2_gram55 : Tree 11 := .split 9 0x425121a66194a964915442a6a49686949564 5 6 (66392500394353) box36647_2_gram56 box36647_2_gram59
private theorem box36647_2_gram55_checked : box36647_2_gram55.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram54_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram55_run box36647_2_gram55_left_eq box36647_2_gram55_right_eq box36647_2_gram56_checked box36647_2_gram59_checked

private def box36647_2_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram54_right.bind (run row36647Orientation.signs 8 0x6154546261526542425142a621a66194))).map Grid.toRows)
private def box36647_2_gram60_run0 : Option (Grid 11) := box36647_2_gram60_run0Rows.map Grid.ofRows
private theorem box36647_2_gram60_run0_eq : (box36647_2_gram54_right.bind (run row36647Orientation.signs 8 0x6154546261526542425142a621a66194)) = box36647_2_gram60_run0 := by decide +kernel

private theorem box36647_2_gram60_run : box36647_2_gram54_right.bind (run row36647Orientation.signs 8 0x6154546261526542425142a621a66194) = box36647_2_gram60_run0 :=
  box36647_2_gram60_run0_eq

def box36647_2_gram60 : Tree 11 := .close 8 0x6154546261526542425142a621a66194
private theorem box36647_2_gram60_checked : box36647_2_gram60.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram54_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram60_run (by decide +kernel)

def box36647_2_gram54 : Tree 11 := .split 5 0x615221a6619491549564 4 6 (-169684363381541) box36647_2_gram55 box36647_2_gram60
private theorem box36647_2_gram54_checked : box36647_2_gram54.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram44_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram54_run box36647_2_gram54_left_eq box36647_2_gram54_right_eq box36647_2_gram55_checked box36647_2_gram60_checked

def box36647_2_gram44 : Tree 11 := .split 0 0x0 4 5 (66392500394353) box36647_2_gram45 box36647_2_gram54
private theorem box36647_2_gram44_checked : box36647_2_gram44.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram38_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram44_run box36647_2_gram44_left_eq box36647_2_gram44_right_eq box36647_2_gram45_checked box36647_2_gram54_checked

def box36647_2_gram38 : Tree 11 := .split 1 0xa496 5 6 (40569534647557) box36647_2_gram39 box36647_2_gram44
private theorem box36647_2_gram38_checked : box36647_2_gram38.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram37_left = true :=
  Tree.checkToFrom_split_eq box36647_2_gram38_run box36647_2_gram38_left_eq box36647_2_gram38_right_eq box36647_2_gram39_checked box36647_2_gram44_checked

private def box36647_2_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram37_right.bind (run row36647Orientation.signs 8 0x61a5a265619491546542546142a661a561949564915465a2a4626542425142a621a661a5a265619495649154a4626542425142a621a661a5619495649154a462a4526542425121a661a5a2656194956491546542425121a661a56194956491546542425121a66194956491546542425121a661a56194956491546542425121a66194956491546542425121a661a595646542425121a66194915442a69564))).map Grid.toRows)
private def box36647_2_gram61_run0 : Option (Grid 11) := box36647_2_gram61_run0Rows.map Grid.ofRows
private theorem box36647_2_gram61_run0_eq : (box36647_2_gram37_right.bind (run row36647Orientation.signs 8 0x61a5a265619491546542546142a661a561949564915465a2a4626542425142a621a661a5a265619495649154a4626542425142a621a661a5619495649154a462a4526542425121a661a5a2656194956491546542425121a661a56194956491546542425121a66194956491546542425121a661a56194956491546542425121a66194956491546542425121a661a595646542425121a66194915442a69564)) = box36647_2_gram61_run0 := by decide +kernel

private def box36647_2_gram61_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram61_run0.bind (run row36647Orientation.signs 8 0x61a5a265619491546542546142a661a561949564915465a2a4626542425142a621a661a5a265619495649154a4626542425142a621a661a5619495649154a462a4526542425121a661a5a2656194956491546542425121a661a56194956491546542425121a66194956491546542425121a661a56194956491546542425121a66194956491546542425121a661a5))).map Grid.toRows)
private def box36647_2_gram61_run8 : Option (Grid 11) := box36647_2_gram61_run8Rows.map Grid.ofRows
private theorem box36647_2_gram61_run8_eq : (box36647_2_gram61_run0.bind (run row36647Orientation.signs 8 0x61a5a265619491546542546142a661a561949564915465a2a4626542425142a621a661a5a265619495649154a4626542425142a621a661a5619495649154a462a4526542425121a661a5a2656194956491546542425121a661a56194956491546542425121a66194956491546542425121a661a56194956491546542425121a66194956491546542425121a661a5)) = box36647_2_gram61_run8 := by decide +kernel

private def box36647_2_gram61_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram61_run8.bind (run row36647Orientation.signs 8 0x61a5a265619491546542546142a661a561949564915465a2a4626542425142a621a661a5a265619495649154a4626542425142a621a661a5619495649154a462a4526542425121a661a5a2656194956491546542425121a661a56194956491546542425121a66194956491546542425121a661a561949564915465424251))).map Grid.toRows)
private def box36647_2_gram61_run16 : Option (Grid 11) := box36647_2_gram61_run16Rows.map Grid.ofRows
private theorem box36647_2_gram61_run16_eq : (box36647_2_gram61_run8.bind (run row36647Orientation.signs 8 0x61a5a265619491546542546142a661a561949564915465a2a4626542425142a621a661a5a265619495649154a4626542425142a621a661a5619495649154a462a4526542425121a661a5a2656194956491546542425121a661a56194956491546542425121a66194956491546542425121a661a561949564915465424251)) = box36647_2_gram61_run16 := by decide +kernel

private def box36647_2_gram61_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram61_run16.bind (run row36647Orientation.signs 8 0x61a5a265619491546542546142a661a561949564915465a2a4626542425142a621a661a5a265619495649154a4626542425142a621a661a5619495649154a462a4526542425121a661a5a2656194956491546542425121a661a56194956491546542425121a66194956491546542))).map Grid.toRows)
private def box36647_2_gram61_run24 : Option (Grid 11) := box36647_2_gram61_run24Rows.map Grid.ofRows
private theorem box36647_2_gram61_run24_eq : (box36647_2_gram61_run16.bind (run row36647Orientation.signs 8 0x61a5a265619491546542546142a661a561949564915465a2a4626542425142a621a661a5a265619495649154a4626542425142a621a661a5619495649154a462a4526542425121a661a5a2656194956491546542425121a661a56194956491546542425121a66194956491546542)) = box36647_2_gram61_run24 := by decide +kernel

private def box36647_2_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram61_run24.bind (run row36647Orientation.signs 8 0x61a5a265619491546542546142a661a561949564915465a2a4626542425142a621a661a5a265619495649154a4626542425142a621a661a5619495649154a462a4526542425121a661a5a2656194956491546542425121a661a561949564))).map Grid.toRows)
private def box36647_2_gram61_run32 : Option (Grid 11) := box36647_2_gram61_run32Rows.map Grid.ofRows
private theorem box36647_2_gram61_run32_eq : (box36647_2_gram61_run24.bind (run row36647Orientation.signs 8 0x61a5a265619491546542546142a661a561949564915465a2a4626542425142a621a661a5a265619495649154a4626542425142a621a661a5619495649154a462a4526542425121a661a5a2656194956491546542425121a661a561949564)) = box36647_2_gram61_run32 := by decide +kernel

private def box36647_2_gram61_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram61_run32.bind (run row36647Orientation.signs 8 0x61a5a265619491546542546142a661a561949564915465a2a4626542425142a621a661a5a265619495649154a4626542425142a621a661a5619495649154a462a4526542425121a661a5a2656194))).map Grid.toRows)
private def box36647_2_gram61_run40 : Option (Grid 11) := box36647_2_gram61_run40Rows.map Grid.ofRows
private theorem box36647_2_gram61_run40_eq : (box36647_2_gram61_run32.bind (run row36647Orientation.signs 8 0x61a5a265619491546542546142a661a561949564915465a2a4626542425142a621a661a5a265619495649154a4626542425142a621a661a5619495649154a462a4526542425121a661a5a2656194)) = box36647_2_gram61_run40 := by decide +kernel

private def box36647_2_gram61_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram61_run40.bind (run row36647Orientation.signs 8 0x61a5a265619491546542546142a661a561949564915465a2a4626542425142a621a661a5a265619495649154a4626542425142a621a661a5619495649154))).map Grid.toRows)
private def box36647_2_gram61_run48 : Option (Grid 11) := box36647_2_gram61_run48Rows.map Grid.ofRows
private theorem box36647_2_gram61_run48_eq : (box36647_2_gram61_run40.bind (run row36647Orientation.signs 8 0x61a5a265619491546542546142a661a561949564915465a2a4626542425142a621a661a5a265619495649154a4626542425142a621a661a5619495649154)) = box36647_2_gram61_run48 := by decide +kernel

private def box36647_2_gram61_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram61_run48.bind (run row36647Orientation.signs 8 0x61a5a265619491546542546142a661a561949564915465a2a4626542425142a621a661a5a265619495649154a462))).map Grid.toRows)
private def box36647_2_gram61_run56 : Option (Grid 11) := box36647_2_gram61_run56Rows.map Grid.ofRows
private theorem box36647_2_gram61_run56_eq : (box36647_2_gram61_run48.bind (run row36647Orientation.signs 8 0x61a5a265619491546542546142a661a561949564915465a2a4626542425142a621a661a5a265619495649154a462)) = box36647_2_gram61_run56 := by decide +kernel

private def box36647_2_gram61_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram61_run56.bind (run row36647Orientation.signs 8 0x61a5a265619491546542546142a661a561949564915465a2a46265424251))).map Grid.toRows)
private def box36647_2_gram61_run64 : Option (Grid 11) := box36647_2_gram61_run64Rows.map Grid.ofRows
private theorem box36647_2_gram61_run64_eq : (box36647_2_gram61_run56.bind (run row36647Orientation.signs 8 0x61a5a265619491546542546142a661a561949564915465a2a46265424251)) = box36647_2_gram61_run64 := by decide +kernel

private def box36647_2_gram61_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram61_run64.bind (run row36647Orientation.signs 7 0x61a5a265619491546542546142a6))).map Grid.toRows)
private def box36647_2_gram61_run72 : Option (Grid 11) := box36647_2_gram61_run72Rows.map Grid.ofRows
private theorem box36647_2_gram61_run72_eq : (box36647_2_gram61_run64.bind (run row36647Orientation.signs 7 0x61a5a265619491546542546142a6)) = box36647_2_gram61_run72 := by decide +kernel

private theorem box36647_2_gram61_run : box36647_2_gram37_right.bind (run row36647Orientation.signs 79 0x61a5a265619491546542546142a661a561949564915465a2a4626542425142a621a661a5a265619495649154a4626542425142a621a661a5619495649154a462a4526542425121a661a5a2656194956491546542425121a661a56194956491546542425121a66194956491546542425121a661a56194956491546542425121a66194956491546542425121a661a595646542425121a66194915442a69564) = box36647_2_gram61_run72 :=
  run_from_eq row36647Orientation.signs 8 71 0x61a5a265619491546542546142a661a561949564915465a2a4626542425142a621a661a5a265619495649154a4626542425142a621a661a5619495649154a462a4526542425121a661a5a2656194956491546542425121a661a56194956491546542425121a66194956491546542425121a661a56194956491546542425121a66194956491546542425121a661a595646542425121a66194915442a69564 box36647_2_gram61_run0_eq (run_from_eq row36647Orientation.signs 8 63 0x61a5a265619491546542546142a661a561949564915465a2a4626542425142a621a661a5a265619495649154a4626542425142a621a661a5619495649154a462a4526542425121a661a5a2656194956491546542425121a661a56194956491546542425121a66194956491546542425121a661a56194956491546542425121a66194956491546542425121a661a5 box36647_2_gram61_run8_eq (run_from_eq row36647Orientation.signs 8 55 0x61a5a265619491546542546142a661a561949564915465a2a4626542425142a621a661a5a265619495649154a4626542425142a621a661a5619495649154a462a4526542425121a661a5a2656194956491546542425121a661a56194956491546542425121a66194956491546542425121a661a561949564915465424251 box36647_2_gram61_run16_eq (run_from_eq row36647Orientation.signs 8 47 0x61a5a265619491546542546142a661a561949564915465a2a4626542425142a621a661a5a265619495649154a4626542425142a621a661a5619495649154a462a4526542425121a661a5a2656194956491546542425121a661a56194956491546542425121a66194956491546542 box36647_2_gram61_run24_eq (run_from_eq row36647Orientation.signs 8 39 0x61a5a265619491546542546142a661a561949564915465a2a4626542425142a621a661a5a265619495649154a4626542425142a621a661a5619495649154a462a4526542425121a661a5a2656194956491546542425121a661a561949564 box36647_2_gram61_run32_eq (run_from_eq row36647Orientation.signs 8 31 0x61a5a265619491546542546142a661a561949564915465a2a4626542425142a621a661a5a265619495649154a4626542425142a621a661a5619495649154a462a4526542425121a661a5a2656194 box36647_2_gram61_run40_eq (run_from_eq row36647Orientation.signs 8 23 0x61a5a265619491546542546142a661a561949564915465a2a4626542425142a621a661a5a265619495649154a4626542425142a621a661a5619495649154 box36647_2_gram61_run48_eq (run_from_eq row36647Orientation.signs 8 15 0x61a5a265619491546542546142a661a561949564915465a2a4626542425142a621a661a5a265619495649154a462 box36647_2_gram61_run56_eq (run_from_eq row36647Orientation.signs 8 7 0x61a5a265619491546542546142a661a561949564915465a2a46265424251 box36647_2_gram61_run64_eq (box36647_2_gram61_run72_eq)))))))))

private def box36647_2_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram61_run72 0 0 5 6 (25234210260262) false).map Grid.toRows)
private def box36647_2_gram61_left : Option (Grid 11) := box36647_2_gram61_leftRows.map Grid.ofRows
private theorem box36647_2_gram61_left_eq : splitChild? row36647Orientation.signs box36647_2_gram61_run72 0 0 5 6 (25234210260262) false = box36647_2_gram61_left := by decide +kernel

private def box36647_2_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_2_gram61_run72 0 0 5 6 (25234210260262) true).map Grid.toRows)
private def box36647_2_gram61_right : Option (Grid 11) := box36647_2_gram61_rightRows.map Grid.ofRows
private theorem box36647_2_gram61_right_eq : splitChild? row36647Orientation.signs box36647_2_gram61_run72 0 0 5 6 (25234210260262) true = box36647_2_gram61_right := by decide +kernel

private def box36647_2_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram61_left.bind (run row36647Orientation.signs 1 0xa652))).map Grid.toRows)
private def box36647_2_gram62_run0 : Option (Grid 11) := box36647_2_gram62_run0Rows.map Grid.ofRows
private theorem box36647_2_gram62_run0_eq : (box36647_2_gram61_left.bind (run row36647Orientation.signs 1 0xa652)) = box36647_2_gram62_run0 := by decide +kernel

private theorem box36647_2_gram62_run : box36647_2_gram61_left.bind (run row36647Orientation.signs 1 0xa652) = box36647_2_gram62_run0 :=
  box36647_2_gram62_run0_eq

def box36647_2_gram62 : Tree 11 := .close 1 0xa652
private theorem box36647_2_gram62_checked : box36647_2_gram62.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram61_left = true :=
  Tree.checkToFrom_close_eq box36647_2_gram62_run (by decide +kernel)

private def box36647_2_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_2_gram61_right.bind (run row36647Orientation.signs 2 0xa6526541))).map Grid.toRows)
private def box36647_2_gram63_run0 : Option (Grid 11) := box36647_2_gram63_run0Rows.map Grid.ofRows
private theorem box36647_2_gram63_run0_eq : (box36647_2_gram61_right.bind (run row36647Orientation.signs 2 0xa6526541)) = box36647_2_gram63_run0 := by decide +kernel

private theorem box36647_2_gram63_run : box36647_2_gram61_right.bind (run row36647Orientation.signs 2 0xa6526541) = box36647_2_gram63_run0 :=
  box36647_2_gram63_run0_eq

def box36647_2_gram63 : Tree 11 := .close 2 0xa6526541
private theorem box36647_2_gram63_checked : box36647_2_gram63.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram61_right = true :=
  Tree.checkToFrom_close_eq box36647_2_gram63_run (by decide +kernel)

def box36647_2_gram61 : Tree 11 := .split 79 0x61a5a265619491546542546142a661a561949564915465a2a4626542425142a621a661a5a265619495649154a4626542425142a621a661a5619495649154a462a4526542425121a661a5a2656194956491546542425121a661a56194956491546542425121a66194956491546542425121a661a56194956491546542425121a66194956491546542425121a661a595646542425121a66194915442a69564 5 6 (25234210260262) box36647_2_gram62 box36647_2_gram63
private theorem box36647_2_gram61_checked : box36647_2_gram61.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram37_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram61_run box36647_2_gram61_left_eq box36647_2_gram61_right_eq box36647_2_gram62_checked box36647_2_gram63_checked

def box36647_2_gram37 : Tree 11 := .split 0 0x0 4 6 (-143861397634744) box36647_2_gram38 box36647_2_gram61
theorem box36647_2_gram37_checked : box36647_2_gram37.checkToFrom row36647Orientation.signs (fun _ => false) box36647_2_gram3_right = true :=
  Tree.checkToFrom_split_eq box36647_2_gram37_run box36647_2_gram37_left_eq box36647_2_gram37_right_eq box36647_2_gram38_checked box36647_2_gram61_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
