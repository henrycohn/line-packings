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
private def box36647_15_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram633_left.bind (run row36647Orientation.signs 3 0x42a6a4515041))).map Grid.toRows)
private def box36647_15_gram634_run0 : Option (Grid 11) := box36647_15_gram634_run0Rows.map Grid.ofRows
private theorem box36647_15_gram634_run0_eq : (box36647_15_gram633_left.bind (run row36647Orientation.signs 3 0x42a6a4515041)) = box36647_15_gram634_run0 := by decide +kernel

private theorem box36647_15_gram634_run : box36647_15_gram633_left.bind (run row36647Orientation.signs 3 0x42a6a4515041) = box36647_15_gram634_run0 :=
  box36647_15_gram634_run0_eq

private def box36647_15_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram634_run0 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram634_left : Option (Grid 11) := box36647_15_gram634_leftRows.map Grid.ofRows
private theorem box36647_15_gram634_left_eq : splitChild? row36647Orientation.signs box36647_15_gram634_run0 0 0 4 6 (-188816934543098) false = box36647_15_gram634_left := by decide +kernel

private def box36647_15_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram634_run0 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram634_right : Option (Grid 11) := box36647_15_gram634_rightRows.map Grid.ofRows
private theorem box36647_15_gram634_right_eq : splitChild? row36647Orientation.signs box36647_15_gram634_run0 0 0 4 6 (-188816934543098) true = box36647_15_gram634_right := by decide +kernel

private def box36647_15_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram634_left.bind (run row36647Orientation.signs 8 0x90414051506260529854915485a686949564))).map Grid.toRows)
private def box36647_15_gram635_run0 : Option (Grid 11) := box36647_15_gram635_run0Rows.map Grid.ofRows
private theorem box36647_15_gram635_run0_eq : (box36647_15_gram634_left.bind (run row36647Orientation.signs 8 0x90414051506260529854915485a686949564)) = box36647_15_gram635_run0 := by decide +kernel

private def box36647_15_gram635_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram635_run0.bind (run row36647Orientation.signs 1 0x9041))).map Grid.toRows)
private def box36647_15_gram635_run8 : Option (Grid 11) := box36647_15_gram635_run8Rows.map Grid.ofRows
private theorem box36647_15_gram635_run8_eq : (box36647_15_gram635_run0.bind (run row36647Orientation.signs 1 0x9041)) = box36647_15_gram635_run8 := by decide +kernel

private theorem box36647_15_gram635_run : box36647_15_gram634_left.bind (run row36647Orientation.signs 9 0x90414051506260529854915485a686949564) = box36647_15_gram635_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x90414051506260529854915485a686949564 box36647_15_gram635_run0_eq (box36647_15_gram635_run8_eq)

private def box36647_15_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram635_run8 0 0 5 6 (163614770055331) false).map Grid.toRows)
private def box36647_15_gram635_left : Option (Grid 11) := box36647_15_gram635_leftRows.map Grid.ofRows
private theorem box36647_15_gram635_left_eq : splitChild? row36647Orientation.signs box36647_15_gram635_run8 0 0 5 6 (163614770055331) false = box36647_15_gram635_left := by decide +kernel

private def box36647_15_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram635_run8 0 0 5 6 (163614770055331) true).map Grid.toRows)
private def box36647_15_gram635_right : Option (Grid 11) := box36647_15_gram635_rightRows.map Grid.ofRows
private theorem box36647_15_gram635_right_eq : splitChild? row36647Orientation.signs box36647_15_gram635_run8 0 0 5 6 (163614770055331) true = box36647_15_gram635_right := by decide +kernel

private def box36647_15_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram635_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a686544051327085a68065865470625062605285a686a45061a465a26542656154))).map Grid.toRows)
private def box36647_15_gram636_run0 : Option (Grid 11) := box36647_15_gram636_run0Rows.map Grid.ofRows
private theorem box36647_15_gram636_run0_eq : (box36647_15_gram635_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a686544051327085a68065865470625062605285a686a45061a465a26542656154)) = box36647_15_gram636_run0 := by decide +kernel

private def box36647_15_gram636_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram636_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a686544051327085a68065865470625062))).map Grid.toRows)
private def box36647_15_gram636_run8 : Option (Grid 11) := box36647_15_gram636_run8Rows.map Grid.ofRows
private theorem box36647_15_gram636_run8_eq : (box36647_15_gram636_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a686544051327085a68065865470625062)) = box36647_15_gram636_run8 := by decide +kernel

private def box36647_15_gram636_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram636_run8.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6))).map Grid.toRows)
private def box36647_15_gram636_run16 : Option (Grid 11) := box36647_15_gram636_run16Rows.map Grid.ofRows
private theorem box36647_15_gram636_run16_eq : (box36647_15_gram636_run8.bind (run row36647Orientation.signs 7 0x85a6865485a6865485a6865485a6)) = box36647_15_gram636_run16 := by decide +kernel

private theorem box36647_15_gram636_run : box36647_15_gram635_left.bind (run row36647Orientation.signs 23 0x85a6865485a6865485a6865485a686544051327085a68065865470625062605285a686a45061a465a26542656154) = box36647_15_gram636_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x85a6865485a6865485a6865485a686544051327085a68065865470625062605285a686a45061a465a26542656154 box36647_15_gram636_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x85a6865485a6865485a6865485a686544051327085a68065865470625062 box36647_15_gram636_run8_eq (box36647_15_gram636_run16_eq))

private def box36647_15_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram636_run16 0 0 4 5 (10776648116988) false).map Grid.toRows)
private def box36647_15_gram636_left : Option (Grid 11) := box36647_15_gram636_leftRows.map Grid.ofRows
private theorem box36647_15_gram636_left_eq : splitChild? row36647Orientation.signs box36647_15_gram636_run16 0 0 4 5 (10776648116988) false = box36647_15_gram636_left := by decide +kernel

private def box36647_15_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram636_run16 0 0 4 5 (10776648116988) true).map Grid.toRows)
private def box36647_15_gram636_right : Option (Grid 11) := box36647_15_gram636_rightRows.map Grid.ofRows
private theorem box36647_15_gram636_right_eq : splitChild? row36647Orientation.signs box36647_15_gram636_run16 0 0 4 5 (10776648116988) true = box36647_15_gram636_right := by decide +kernel

private def box36647_15_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram636_left.bind (run row36647Orientation.signs 8 0x52a6a28686a586528542821082a985a6a98642658654815421548054))).map Grid.toRows)
private def box36647_15_gram637_run0 : Option (Grid 11) := box36647_15_gram637_run0Rows.map Grid.ofRows
private theorem box36647_15_gram637_run0_eq : (box36647_15_gram636_left.bind (run row36647Orientation.signs 8 0x52a6a28686a586528542821082a985a6a98642658654815421548054)) = box36647_15_gram637_run0 := by decide +kernel

private def box36647_15_gram637_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram637_run0.bind (run row36647Orientation.signs 6 0x52a6a28686a5865285428210))).map Grid.toRows)
private def box36647_15_gram637_run8 : Option (Grid 11) := box36647_15_gram637_run8Rows.map Grid.ofRows
private theorem box36647_15_gram637_run8_eq : (box36647_15_gram637_run0.bind (run row36647Orientation.signs 6 0x52a6a28686a5865285428210)) = box36647_15_gram637_run8 := by decide +kernel

private theorem box36647_15_gram637_run : box36647_15_gram636_left.bind (run row36647Orientation.signs 14 0x52a6a28686a586528542821082a985a6a98642658654815421548054) = box36647_15_gram637_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x52a6a28686a586528542821082a985a6a98642658654815421548054 box36647_15_gram637_run0_eq (box36647_15_gram637_run8_eq)

def box36647_15_gram637 : Tree 11 := .close 14 0x52a6a28686a586528542821082a985a6a98642658654815421548054
private theorem box36647_15_gram637_checked : box36647_15_gram637.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram636_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram637_run (by decide +kernel)

private def box36647_15_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram636_right.bind (run row36647Orientation.signs 8 0x43213280218032703160821082a980a943a8a0984296216561946384a964985492549154a482a062a4526052954270614251502121a0a098a083a342438290413270821082a9439885a681a621a6a9866194985486549254915480549382a0625062605270615061821082a985a681a621a6a986426571656194956498548654635492549154815461548054))).map Grid.toRows)
private def box36647_15_gram638_run0 : Option (Grid 11) := box36647_15_gram638_run0Rows.map Grid.ofRows
private theorem box36647_15_gram638_run0_eq : (box36647_15_gram636_right.bind (run row36647Orientation.signs 8 0x43213280218032703160821082a980a943a8a0984296216561946384a964985492549154a482a062a4526052954270614251502121a0a098a083a342438290413270821082a9439885a681a621a6a9866194985486549254915480549382a0625062605270615061821082a985a681a621a6a986426571656194956498548654635492549154815461548054)) = box36647_15_gram638_run0 := by decide +kernel

private def box36647_15_gram638_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram638_run0.bind (run row36647Orientation.signs 8 0x43213280218032703160821082a980a943a8a0984296216561946384a964985492549154a482a062a4526052954270614251502121a0a098a083a342438290413270821082a9439885a681a621a6a9866194985486549254915480549382a0625062605270615061821082a985a681a621a6a9864265716561949564))).map Grid.toRows)
private def box36647_15_gram638_run8 : Option (Grid 11) := box36647_15_gram638_run8Rows.map Grid.ofRows
private theorem box36647_15_gram638_run8_eq : (box36647_15_gram638_run0.bind (run row36647Orientation.signs 8 0x43213280218032703160821082a980a943a8a0984296216561946384a964985492549154a482a062a4526052954270614251502121a0a098a083a342438290413270821082a9439885a681a621a6a9866194985486549254915480549382a0625062605270615061821082a985a681a621a6a9864265716561949564)) = box36647_15_gram638_run8 := by decide +kernel

private def box36647_15_gram638_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram638_run8.bind (run row36647Orientation.signs 8 0x43213280218032703160821082a980a943a8a0984296216561946384a964985492549154a482a062a4526052954270614251502121a0a098a083a342438290413270821082a9439885a681a621a6a9866194985486549254915480549382a0625062605270615061821082a9))).map Grid.toRows)
private def box36647_15_gram638_run16 : Option (Grid 11) := box36647_15_gram638_run16Rows.map Grid.ofRows
private theorem box36647_15_gram638_run16_eq : (box36647_15_gram638_run8.bind (run row36647Orientation.signs 8 0x43213280218032703160821082a980a943a8a0984296216561946384a964985492549154a482a062a4526052954270614251502121a0a098a083a342438290413270821082a9439885a681a621a6a9866194985486549254915480549382a0625062605270615061821082a9)) = box36647_15_gram638_run16 := by decide +kernel

private def box36647_15_gram638_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram638_run16.bind (run row36647Orientation.signs 8 0x43213280218032703160821082a980a943a8a0984296216561946384a964985492549154a482a062a4526052954270614251502121a0a098a083a342438290413270821082a9439885a681a621a6a986619498548654925491548054))).map Grid.toRows)
private def box36647_15_gram638_run24 : Option (Grid 11) := box36647_15_gram638_run24Rows.map Grid.ofRows
private theorem box36647_15_gram638_run24_eq : (box36647_15_gram638_run16.bind (run row36647Orientation.signs 8 0x43213280218032703160821082a980a943a8a0984296216561946384a964985492549154a482a062a4526052954270614251502121a0a098a083a342438290413270821082a9439885a681a621a6a986619498548654925491548054)) = box36647_15_gram638_run24 := by decide +kernel

private def box36647_15_gram638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram638_run24.bind (run row36647Orientation.signs 8 0x43213280218032703160821082a980a943a8a0984296216561946384a964985492549154a482a062a4526052954270614251502121a0a098a083a342438290413270821082a9439885a681a6))).map Grid.toRows)
private def box36647_15_gram638_run32 : Option (Grid 11) := box36647_15_gram638_run32Rows.map Grid.ofRows
private theorem box36647_15_gram638_run32_eq : (box36647_15_gram638_run24.bind (run row36647Orientation.signs 8 0x43213280218032703160821082a980a943a8a0984296216561946384a964985492549154a482a062a4526052954270614251502121a0a098a083a342438290413270821082a9439885a681a6)) = box36647_15_gram638_run32 := by decide +kernel

private def box36647_15_gram638_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram638_run32.bind (run row36647Orientation.signs 8 0x43213280218032703160821082a980a943a8a0984296216561946384a964985492549154a482a062a4526052954270614251502121a0a098a083a342))).map Grid.toRows)
private def box36647_15_gram638_run40 : Option (Grid 11) := box36647_15_gram638_run40Rows.map Grid.ofRows
private theorem box36647_15_gram638_run40_eq : (box36647_15_gram638_run32.bind (run row36647Orientation.signs 8 0x43213280218032703160821082a980a943a8a0984296216561946384a964985492549154a482a062a4526052954270614251502121a0a098a083a342)) = box36647_15_gram638_run40 := by decide +kernel

private def box36647_15_gram638_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram638_run40.bind (run row36647Orientation.signs 8 0x43213280218032703160821082a980a943a8a0984296216561946384a964985492549154a482a062a4526052))).map Grid.toRows)
private def box36647_15_gram638_run48 : Option (Grid 11) := box36647_15_gram638_run48Rows.map Grid.ofRows
private theorem box36647_15_gram638_run48_eq : (box36647_15_gram638_run40.bind (run row36647Orientation.signs 8 0x43213280218032703160821082a980a943a8a0984296216561946384a964985492549154a482a062a4526052)) = box36647_15_gram638_run48 := by decide +kernel

private def box36647_15_gram638_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram638_run48.bind (run row36647Orientation.signs 8 0x43213280218032703160821082a980a943a8a0984296216561946384))).map Grid.toRows)
private def box36647_15_gram638_run56 : Option (Grid 11) := box36647_15_gram638_run56Rows.map Grid.ofRows
private theorem box36647_15_gram638_run56_eq : (box36647_15_gram638_run48.bind (run row36647Orientation.signs 8 0x43213280218032703160821082a980a943a8a0984296216561946384)) = box36647_15_gram638_run56 := by decide +kernel

private def box36647_15_gram638_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram638_run56.bind (run row36647Orientation.signs 6 0x432132802180327031608210))).map Grid.toRows)
private def box36647_15_gram638_run64 : Option (Grid 11) := box36647_15_gram638_run64Rows.map Grid.ofRows
private theorem box36647_15_gram638_run64_eq : (box36647_15_gram638_run56.bind (run row36647Orientation.signs 6 0x432132802180327031608210)) = box36647_15_gram638_run64 := by decide +kernel

private theorem box36647_15_gram638_run : box36647_15_gram636_right.bind (run row36647Orientation.signs 70 0x43213280218032703160821082a980a943a8a0984296216561946384a964985492549154a482a062a4526052954270614251502121a0a098a083a342438290413270821082a9439885a681a621a6a9866194985486549254915480549382a0625062605270615061821082a985a681a621a6a986426571656194956498548654635492549154815461548054) = box36647_15_gram638_run64 :=
  run_from_eq row36647Orientation.signs 8 62 0x43213280218032703160821082a980a943a8a0984296216561946384a964985492549154a482a062a4526052954270614251502121a0a098a083a342438290413270821082a9439885a681a621a6a9866194985486549254915480549382a0625062605270615061821082a985a681a621a6a986426571656194956498548654635492549154815461548054 box36647_15_gram638_run0_eq (run_from_eq row36647Orientation.signs 8 54 0x43213280218032703160821082a980a943a8a0984296216561946384a964985492549154a482a062a4526052954270614251502121a0a098a083a342438290413270821082a9439885a681a621a6a9866194985486549254915480549382a0625062605270615061821082a985a681a621a6a9864265716561949564 box36647_15_gram638_run8_eq (run_from_eq row36647Orientation.signs 8 46 0x43213280218032703160821082a980a943a8a0984296216561946384a964985492549154a482a062a4526052954270614251502121a0a098a083a342438290413270821082a9439885a681a621a6a9866194985486549254915480549382a0625062605270615061821082a9 box36647_15_gram638_run16_eq (run_from_eq row36647Orientation.signs 8 38 0x43213280218032703160821082a980a943a8a0984296216561946384a964985492549154a482a062a4526052954270614251502121a0a098a083a342438290413270821082a9439885a681a621a6a986619498548654925491548054 box36647_15_gram638_run24_eq (run_from_eq row36647Orientation.signs 8 30 0x43213280218032703160821082a980a943a8a0984296216561946384a964985492549154a482a062a4526052954270614251502121a0a098a083a342438290413270821082a9439885a681a6 box36647_15_gram638_run32_eq (run_from_eq row36647Orientation.signs 8 22 0x43213280218032703160821082a980a943a8a0984296216561946384a964985492549154a482a062a4526052954270614251502121a0a098a083a342 box36647_15_gram638_run40_eq (run_from_eq row36647Orientation.signs 8 14 0x43213280218032703160821082a980a943a8a0984296216561946384a964985492549154a482a062a4526052 box36647_15_gram638_run48_eq (run_from_eq row36647Orientation.signs 8 6 0x43213280218032703160821082a980a943a8a0984296216561946384 box36647_15_gram638_run56_eq (box36647_15_gram638_run64_eq))))))))

def box36647_15_gram638 : Tree 11 := .close 70 0x43213280218032703160821082a980a943a8a0984296216561946384a964985492549154a482a062a4526052954270614251502121a0a098a083a342438290413270821082a9439885a681a621a6a9866194985486549254915480549382a0625062605270615061821082a985a681a621a6a986426571656194956498548654635492549154815461548054
private theorem box36647_15_gram638_checked : box36647_15_gram638.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram636_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram638_run (by decide +kernel)

def box36647_15_gram636 : Tree 11 := .split 23 0x85a6865485a6865485a6865485a686544051327085a68065865470625062605285a686a45061a465a26542656154 4 5 (10776648116988) box36647_15_gram637 box36647_15_gram638
private theorem box36647_15_gram636_checked : box36647_15_gram636.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram635_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram636_run box36647_15_gram636_left_eq box36647_15_gram636_right_eq box36647_15_gram637_checked box36647_15_gram638_checked

private def box36647_15_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram635_right.bind (run row36647Orientation.signs 8 0x405185a642969254867250626052506182a97496429676a56194a964985492549154a7528095a765a4657465a265426595645062))).map Grid.toRows)
private def box36647_15_gram639_run0 : Option (Grid 11) := box36647_15_gram639_run0Rows.map Grid.ofRows
private theorem box36647_15_gram639_run0_eq : (box36647_15_gram635_right.bind (run row36647Orientation.signs 8 0x405185a642969254867250626052506182a97496429676a56194a964985492549154a7528095a765a4657465a265426595645062)) = box36647_15_gram639_run0 := by decide +kernel

private def box36647_15_gram639_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram639_run0.bind (run row36647Orientation.signs 8 0x405185a642969254867250626052506182a97496429676a56194a964985492549154a752))).map Grid.toRows)
private def box36647_15_gram639_run8 : Option (Grid 11) := box36647_15_gram639_run8Rows.map Grid.ofRows
private theorem box36647_15_gram639_run8_eq : (box36647_15_gram639_run0.bind (run row36647Orientation.signs 8 0x405185a642969254867250626052506182a97496429676a56194a964985492549154a752)) = box36647_15_gram639_run8 := by decide +kernel

private def box36647_15_gram639_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram639_run8.bind (run row36647Orientation.signs 8 0x405185a642969254867250626052506182a97496))).map Grid.toRows)
private def box36647_15_gram639_run16 : Option (Grid 11) := box36647_15_gram639_run16Rows.map Grid.ofRows
private theorem box36647_15_gram639_run16_eq : (box36647_15_gram639_run8.bind (run row36647Orientation.signs 8 0x405185a642969254867250626052506182a97496)) = box36647_15_gram639_run16 := by decide +kernel

private def box36647_15_gram639_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram639_run16.bind (run row36647Orientation.signs 2 0x405185a6))).map Grid.toRows)
private def box36647_15_gram639_run24 : Option (Grid 11) := box36647_15_gram639_run24Rows.map Grid.ofRows
private theorem box36647_15_gram639_run24_eq : (box36647_15_gram639_run16.bind (run row36647Orientation.signs 2 0x405185a6)) = box36647_15_gram639_run24 := by decide +kernel

private theorem box36647_15_gram639_run : box36647_15_gram635_right.bind (run row36647Orientation.signs 26 0x405185a642969254867250626052506182a97496429676a56194a964985492549154a7528095a765a4657465a265426595645062) = box36647_15_gram639_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x405185a642969254867250626052506182a97496429676a56194a964985492549154a7528095a765a4657465a265426595645062 box36647_15_gram639_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x405185a642969254867250626052506182a97496429676a56194a964985492549154a752 box36647_15_gram639_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x405185a642969254867250626052506182a97496 box36647_15_gram639_run16_eq (box36647_15_gram639_run24_eq)))

private def box36647_15_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram639_run24 0 0 4 5 (10776648116988) false).map Grid.toRows)
private def box36647_15_gram639_left : Option (Grid 11) := box36647_15_gram639_leftRows.map Grid.ofRows
private theorem box36647_15_gram639_left_eq : splitChild? row36647Orientation.signs box36647_15_gram639_run24 0 0 4 5 (10776648116988) false = box36647_15_gram639_left := by decide +kernel

private def box36647_15_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram639_run24 0 0 4 5 (10776648116988) true).map Grid.toRows)
private def box36647_15_gram639_right : Option (Grid 11) := box36647_15_gram639_rightRows.map Grid.ofRows
private theorem box36647_15_gram639_right_eq : splitChild? row36647Orientation.signs box36647_15_gram639_run24 0 0 4 5 (10776648116988) true = box36647_15_gram639_right := by decide +kernel

private def box36647_15_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram639_left.bind (run row36647Orientation.signs 8 0x72a0a720a09880959854a072a062a0617061904176549154715474514051))).map Grid.toRows)
private def box36647_15_gram640_run0 : Option (Grid 11) := box36647_15_gram640_run0Rows.map Grid.ofRows
private theorem box36647_15_gram640_run0_eq : (box36647_15_gram639_left.bind (run row36647Orientation.signs 8 0x72a0a720a09880959854a072a062a0617061904176549154715474514051)) = box36647_15_gram640_run0 := by decide +kernel

private def box36647_15_gram640_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram640_run0.bind (run row36647Orientation.signs 7 0x72a0a720a09880959854a072a062))).map Grid.toRows)
private def box36647_15_gram640_run8 : Option (Grid 11) := box36647_15_gram640_run8Rows.map Grid.ofRows
private theorem box36647_15_gram640_run8_eq : (box36647_15_gram640_run0.bind (run row36647Orientation.signs 7 0x72a0a720a09880959854a072a062)) = box36647_15_gram640_run8 := by decide +kernel

private theorem box36647_15_gram640_run : box36647_15_gram639_left.bind (run row36647Orientation.signs 15 0x72a0a720a09880959854a072a062a0617061904176549154715474514051) = box36647_15_gram640_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x72a0a720a09880959854a072a062a0617061904176549154715474514051 box36647_15_gram640_run0_eq (box36647_15_gram640_run8_eq)

def box36647_15_gram640 : Tree 11 := .close 15 0x72a0a720a09880959854a072a062a0617061904176549154715474514051
private theorem box36647_15_gram640_checked : box36647_15_gram640.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram639_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram640_run (by decide +kernel)

private def box36647_15_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram639_right.bind (run row36647Orientation.signs 8 0x6098908698a586a58095908595a485a4a954a4826052854250619041821081a642962176619476549254915471548672807287427061821082a981a67496429692762176a46574654265716561949564985476549254915481548054))).map Grid.toRows)
private def box36647_15_gram641_run0 : Option (Grid 11) := box36647_15_gram641_run0Rows.map Grid.ofRows
private theorem box36647_15_gram641_run0_eq : (box36647_15_gram639_right.bind (run row36647Orientation.signs 8 0x6098908698a586a58095908595a485a4a954a4826052854250619041821081a642962176619476549254915471548672807287427061821082a981a67496429692762176a46574654265716561949564985476549254915481548054)) = box36647_15_gram641_run0 := by decide +kernel

private def box36647_15_gram641_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram641_run0.bind (run row36647Orientation.signs 8 0x6098908698a586a58095908595a485a4a954a4826052854250619041821081a642962176619476549254915471548672807287427061821082a981a67496429692762176a465746542657165))).map Grid.toRows)
private def box36647_15_gram641_run8 : Option (Grid 11) := box36647_15_gram641_run8Rows.map Grid.ofRows
private theorem box36647_15_gram641_run8_eq : (box36647_15_gram641_run0.bind (run row36647Orientation.signs 8 0x6098908698a586a58095908595a485a4a954a4826052854250619041821081a642962176619476549254915471548672807287427061821082a981a67496429692762176a465746542657165)) = box36647_15_gram641_run8 := by decide +kernel

private def box36647_15_gram641_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram641_run8.bind (run row36647Orientation.signs 8 0x6098908698a586a58095908595a485a4a954a4826052854250619041821081a642962176619476549254915471548672807287427061821082a981a6))).map Grid.toRows)
private def box36647_15_gram641_run16 : Option (Grid 11) := box36647_15_gram641_run16Rows.map Grid.ofRows
private theorem box36647_15_gram641_run16_eq : (box36647_15_gram641_run8.bind (run row36647Orientation.signs 8 0x6098908698a586a58095908595a485a4a954a4826052854250619041821081a642962176619476549254915471548672807287427061821082a981a6)) = box36647_15_gram641_run16 := by decide +kernel

private def box36647_15_gram641_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram641_run16.bind (run row36647Orientation.signs 8 0x6098908698a586a58095908595a485a4a954a4826052854250619041821081a6429621766194765492549154))).map Grid.toRows)
private def box36647_15_gram641_run24 : Option (Grid 11) := box36647_15_gram641_run24Rows.map Grid.ofRows
private theorem box36647_15_gram641_run24_eq : (box36647_15_gram641_run16.bind (run row36647Orientation.signs 8 0x6098908698a586a58095908595a485a4a954a4826052854250619041821081a6429621766194765492549154)) = box36647_15_gram641_run24 := by decide +kernel

private def box36647_15_gram641_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram641_run24.bind (run row36647Orientation.signs 8 0x6098908698a586a58095908595a485a4a954a4826052854250619041))).map Grid.toRows)
private def box36647_15_gram641_run32 : Option (Grid 11) := box36647_15_gram641_run32Rows.map Grid.ofRows
private theorem box36647_15_gram641_run32_eq : (box36647_15_gram641_run24.bind (run row36647Orientation.signs 8 0x6098908698a586a58095908595a485a4a954a4826052854250619041)) = box36647_15_gram641_run32 := by decide +kernel

private def box36647_15_gram641_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram641_run32.bind (run row36647Orientation.signs 6 0x6098908698a586a580959085))).map Grid.toRows)
private def box36647_15_gram641_run40 : Option (Grid 11) := box36647_15_gram641_run40Rows.map Grid.ofRows
private theorem box36647_15_gram641_run40_eq : (box36647_15_gram641_run32.bind (run row36647Orientation.signs 6 0x6098908698a586a580959085)) = box36647_15_gram641_run40 := by decide +kernel

private theorem box36647_15_gram641_run : box36647_15_gram639_right.bind (run row36647Orientation.signs 46 0x6098908698a586a58095908595a485a4a954a4826052854250619041821081a642962176619476549254915471548672807287427061821082a981a67496429692762176a46574654265716561949564985476549254915481548054) = box36647_15_gram641_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0x6098908698a586a58095908595a485a4a954a4826052854250619041821081a642962176619476549254915471548672807287427061821082a981a67496429692762176a46574654265716561949564985476549254915481548054 box36647_15_gram641_run0_eq (run_from_eq row36647Orientation.signs 8 30 0x6098908698a586a58095908595a485a4a954a4826052854250619041821081a642962176619476549254915471548672807287427061821082a981a67496429692762176a465746542657165 box36647_15_gram641_run8_eq (run_from_eq row36647Orientation.signs 8 22 0x6098908698a586a58095908595a485a4a954a4826052854250619041821081a642962176619476549254915471548672807287427061821082a981a6 box36647_15_gram641_run16_eq (run_from_eq row36647Orientation.signs 8 14 0x6098908698a586a58095908595a485a4a954a4826052854250619041821081a6429621766194765492549154 box36647_15_gram641_run24_eq (run_from_eq row36647Orientation.signs 8 6 0x6098908698a586a58095908595a485a4a954a4826052854250619041 box36647_15_gram641_run32_eq (box36647_15_gram641_run40_eq)))))

def box36647_15_gram641 : Tree 11 := .close 46 0x6098908698a586a58095908595a485a4a954a4826052854250619041821081a642962176619476549254915471548672807287427061821082a981a67496429692762176a46574654265716561949564985476549254915481548054
private theorem box36647_15_gram641_checked : box36647_15_gram641.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram639_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram641_run (by decide +kernel)

def box36647_15_gram639 : Tree 11 := .split 26 0x405185a642969254867250626052506182a97496429676a56194a964985492549154a7528095a765a4657465a265426595645062 4 5 (10776648116988) box36647_15_gram640 box36647_15_gram641
private theorem box36647_15_gram639_checked : box36647_15_gram639.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram635_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram639_run box36647_15_gram639_left_eq box36647_15_gram639_right_eq box36647_15_gram640_checked box36647_15_gram641_checked

def box36647_15_gram635 : Tree 11 := .split 9 0x90414051506260529854915485a686949564 5 6 (163614770055331) box36647_15_gram636 box36647_15_gram639
private theorem box36647_15_gram635_checked : box36647_15_gram635.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram634_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram635_run box36647_15_gram635_left_eq box36647_15_gram635_right_eq box36647_15_gram636_checked box36647_15_gram639_checked

private theorem box36647_15_gram642_run : box36647_15_gram634_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram634_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram634_right

private def box36647_15_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram634_right 0 0 5 6 (163614770055331) false).map Grid.toRows)
private def box36647_15_gram642_left : Option (Grid 11) := box36647_15_gram642_leftRows.map Grid.ofRows
private theorem box36647_15_gram642_left_eq : splitChild? row36647Orientation.signs box36647_15_gram634_right 0 0 5 6 (163614770055331) false = box36647_15_gram642_left := by decide +kernel

private def box36647_15_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram634_right 0 0 5 6 (163614770055331) true).map Grid.toRows)
private def box36647_15_gram642_right : Option (Grid 11) := box36647_15_gram642_rightRows.map Grid.ofRows
private theorem box36647_15_gram642_right_eq : splitChild? row36647Orientation.signs box36647_15_gram634_right 0 0 5 6 (163614770055331) true = box36647_15_gram642_right := by decide +kernel

private def box36647_15_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram642_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a686a443a8a465a265426595645062))).map Grid.toRows)
private def box36647_15_gram643_run0 : Option (Grid 11) := box36647_15_gram643_run0Rows.map Grid.ofRows
private theorem box36647_15_gram643_run0_eq : (box36647_15_gram642_left.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a686a443a8a465a265426595645062)) = box36647_15_gram643_run0 := by decide +kernel

private def box36647_15_gram643_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram643_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654))).map Grid.toRows)
private def box36647_15_gram643_run8 : Option (Grid 11) := box36647_15_gram643_run8Rows.map Grid.ofRows
private theorem box36647_15_gram643_run8_eq : (box36647_15_gram643_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654)) = box36647_15_gram643_run8 := by decide +kernel

private def box36647_15_gram643_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram643_run8.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_15_gram643_run16 : Option (Grid 11) := box36647_15_gram643_run16Rows.map Grid.ofRows
private theorem box36647_15_gram643_run16_eq : (box36647_15_gram643_run8.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_15_gram643_run16 := by decide +kernel

private theorem box36647_15_gram643_run : box36647_15_gram642_left.bind (run row36647Orientation.signs 18 0x85a6865485a6865485a6865485a6865485a6865485a686a443a8a465a265426595645062) = box36647_15_gram643_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x85a6865485a6865485a6865485a6865485a6865485a686a443a8a465a265426595645062 box36647_15_gram643_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x85a6865485a6865485a6865485a6865485a68654 box36647_15_gram643_run8_eq (box36647_15_gram643_run16_eq))

private def box36647_15_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram643_run16 0 0 4 5 (10776648116988) false).map Grid.toRows)
private def box36647_15_gram643_left : Option (Grid 11) := box36647_15_gram643_leftRows.map Grid.ofRows
private theorem box36647_15_gram643_left_eq : splitChild? row36647Orientation.signs box36647_15_gram643_run16 0 0 4 5 (10776648116988) false = box36647_15_gram643_left := by decide +kernel

private def box36647_15_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram643_run16 0 0 4 5 (10776648116988) true).map Grid.toRows)
private def box36647_15_gram643_right : Option (Grid 11) := box36647_15_gram643_rightRows.map Grid.ofRows
private theorem box36647_15_gram643_right_eq : splitChild? row36647Orientation.signs box36647_15_gram643_run16 0 0 4 5 (10776648116988) true = box36647_15_gram643_right := by decide +kernel

private def box36647_15_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram643_left.bind (run row36647Orientation.signs 8 0xa28686a582a586528542821042658065865481542154506260525041))).map Grid.toRows)
private def box36647_15_gram644_run0 : Option (Grid 11) := box36647_15_gram644_run0Rows.map Grid.ofRows
private theorem box36647_15_gram644_run0_eq : (box36647_15_gram643_left.bind (run row36647Orientation.signs 8 0xa28686a582a586528542821042658065865481542154506260525041)) = box36647_15_gram644_run0 := by decide +kernel

private def box36647_15_gram644_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram644_run0.bind (run row36647Orientation.signs 6 0xa28686a582a5865285428210))).map Grid.toRows)
private def box36647_15_gram644_run8 : Option (Grid 11) := box36647_15_gram644_run8Rows.map Grid.ofRows
private theorem box36647_15_gram644_run8_eq : (box36647_15_gram644_run0.bind (run row36647Orientation.signs 6 0xa28686a582a5865285428210)) = box36647_15_gram644_run8 := by decide +kernel

private theorem box36647_15_gram644_run : box36647_15_gram643_left.bind (run row36647Orientation.signs 14 0xa28686a582a586528542821042658065865481542154506260525041) = box36647_15_gram644_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0xa28686a582a586528542821042658065865481542154506260525041 box36647_15_gram644_run0_eq (box36647_15_gram644_run8_eq)

def box36647_15_gram644 : Tree 11 := .close 14 0xa28686a582a586528542821042658065865481542154506260525041
private theorem box36647_15_gram644_checked : box36647_15_gram644.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram643_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram644_run (by decide +kernel)

private def box36647_15_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram643_right.bind (run row36647Orientation.signs 8 0x84a2a48282303254534143a8a342438232708210426521658065619482549154815421547062506260525041))).map Grid.toRows)
private def box36647_15_gram645_run0 : Option (Grid 11) := box36647_15_gram645_run0Rows.map Grid.ofRows
private theorem box36647_15_gram645_run0_eq : (box36647_15_gram643_right.bind (run row36647Orientation.signs 8 0x84a2a48282303254534143a8a342438232708210426521658065619482549154815421547062506260525041)) = box36647_15_gram645_run0 := by decide +kernel

private def box36647_15_gram645_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram645_run0.bind (run row36647Orientation.signs 8 0x84a2a48282303254534143a8a3424382327082104265216580656194))).map Grid.toRows)
private def box36647_15_gram645_run8 : Option (Grid 11) := box36647_15_gram645_run8Rows.map Grid.ofRows
private theorem box36647_15_gram645_run8_eq : (box36647_15_gram645_run0.bind (run row36647Orientation.signs 8 0x84a2a48282303254534143a8a3424382327082104265216580656194)) = box36647_15_gram645_run8 := by decide +kernel

private def box36647_15_gram645_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram645_run8.bind (run row36647Orientation.signs 6 0x84a2a48282303254534143a8))).map Grid.toRows)
private def box36647_15_gram645_run16 : Option (Grid 11) := box36647_15_gram645_run16Rows.map Grid.ofRows
private theorem box36647_15_gram645_run16_eq : (box36647_15_gram645_run8.bind (run row36647Orientation.signs 6 0x84a2a48282303254534143a8)) = box36647_15_gram645_run16 := by decide +kernel

private theorem box36647_15_gram645_run : box36647_15_gram643_right.bind (run row36647Orientation.signs 22 0x84a2a48282303254534143a8a342438232708210426521658065619482549154815421547062506260525041) = box36647_15_gram645_run16 :=
  run_from_eq row36647Orientation.signs 8 14 0x84a2a48282303254534143a8a342438232708210426521658065619482549154815421547062506260525041 box36647_15_gram645_run0_eq (run_from_eq row36647Orientation.signs 8 6 0x84a2a48282303254534143a8a3424382327082104265216580656194 box36647_15_gram645_run8_eq (box36647_15_gram645_run16_eq))

def box36647_15_gram645 : Tree 11 := .close 22 0x84a2a48282303254534143a8a342438232708210426521658065619482549154815421547062506260525041
private theorem box36647_15_gram645_checked : box36647_15_gram645.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram643_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram645_run (by decide +kernel)

def box36647_15_gram643 : Tree 11 := .split 18 0x85a6865485a6865485a6865485a6865485a6865485a686a443a8a465a265426595645062 4 5 (10776648116988) box36647_15_gram644 box36647_15_gram645
private theorem box36647_15_gram643_checked : box36647_15_gram643.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram642_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram643_run box36647_15_gram643_left_eq box36647_15_gram643_right_eq box36647_15_gram644_checked box36647_15_gram645_checked

private def box36647_15_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram642_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865480959854904185a986a4a96498549154405185a6a465a2654265956450626052))).map Grid.toRows)
private def box36647_15_gram646_run0 : Option (Grid 11) := box36647_15_gram646_run0Rows.map Grid.ofRows
private theorem box36647_15_gram646_run0_eq : (box36647_15_gram642_right.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865480959854904185a986a4a96498549154405185a6a465a2654265956450626052)) = box36647_15_gram646_run0 := by decide +kernel

private def box36647_15_gram646_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram646_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865480959854904185a986a4a96498549154))).map Grid.toRows)
private def box36647_15_gram646_run8 : Option (Grid 11) := box36647_15_gram646_run8Rows.map Grid.ofRows
private theorem box36647_15_gram646_run8_eq : (box36647_15_gram646_run0.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865480959854904185a986a4a96498549154)) = box36647_15_gram646_run8 := by decide +kernel

private def box36647_15_gram646_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram646_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a68654))).map Grid.toRows)
private def box36647_15_gram646_run16 : Option (Grid 11) := box36647_15_gram646_run16Rows.map Grid.ofRows
private theorem box36647_15_gram646_run16_eq : (box36647_15_gram646_run8.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a68654)) = box36647_15_gram646_run16 := by decide +kernel

private def box36647_15_gram646_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram646_run16.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654))).map Grid.toRows)
private def box36647_15_gram646_run24 : Option (Grid 11) := box36647_15_gram646_run24Rows.map Grid.ofRows
private theorem box36647_15_gram646_run24_eq : (box36647_15_gram646_run16.bind (run row36647Orientation.signs 8 0x85a6865485a6865485a6865485a6865485a68654)) = box36647_15_gram646_run24 := by decide +kernel

private def box36647_15_gram646_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram646_run24.bind (run row36647Orientation.signs 2 0x85a68654))).map Grid.toRows)
private def box36647_15_gram646_run32 : Option (Grid 11) := box36647_15_gram646_run32Rows.map Grid.ofRows
private theorem box36647_15_gram646_run32_eq : (box36647_15_gram646_run24.bind (run row36647Orientation.signs 2 0x85a68654)) = box36647_15_gram646_run32 := by decide +kernel

private theorem box36647_15_gram646_run : box36647_15_gram642_right.bind (run row36647Orientation.signs 34 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865480959854904185a986a4a96498549154405185a6a465a2654265956450626052) = box36647_15_gram646_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865480959854904185a986a4a96498549154405185a6a465a2654265956450626052 box36647_15_gram646_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865480959854904185a986a4a96498549154 box36647_15_gram646_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a68654 box36647_15_gram646_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x85a6865485a6865485a6865485a6865485a68654 box36647_15_gram646_run24_eq (box36647_15_gram646_run32_eq))))

private def box36647_15_gram646_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram646_run32 0 0 4 5 (10776648116988) false).map Grid.toRows)
private def box36647_15_gram646_left : Option (Grid 11) := box36647_15_gram646_leftRows.map Grid.ofRows
private theorem box36647_15_gram646_left_eq : splitChild? row36647Orientation.signs box36647_15_gram646_run32 0 0 4 5 (10776648116988) false = box36647_15_gram646_left := by decide +kernel

private def box36647_15_gram646_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram646_run32 0 0 4 5 (10776648116988) true).map Grid.toRows)
private def box36647_15_gram646_right : Option (Grid 11) := box36647_15_gram646_rightRows.map Grid.ofRows
private theorem box36647_15_gram646_right_eq : splitChild? row36647Orientation.signs box36647_15_gram646_run32 0 0 4 5 (10776648116988) true = box36647_15_gram646_right := by decide +kernel

private def box36647_15_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram646_left.bind (run row36647Orientation.signs 8 0xa210a0988096a986908686a598546052854290418210509885a686a5985491548154215485429041821082a985a642659564865491548154215480544051))).map Grid.toRows)
private def box36647_15_gram647_run0 : Option (Grid 11) := box36647_15_gram647_run0Rows.map Grid.ofRows
private theorem box36647_15_gram647_run0_eq : (box36647_15_gram646_left.bind (run row36647Orientation.signs 8 0xa210a0988096a986908686a598546052854290418210509885a686a5985491548154215485429041821082a985a642659564865491548154215480544051)) = box36647_15_gram647_run0 := by decide +kernel

private def box36647_15_gram647_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram647_run0.bind (run row36647Orientation.signs 8 0xa210a0988096a986908686a598546052854290418210509885a686a5985491548154215485429041821082a985a6))).map Grid.toRows)
private def box36647_15_gram647_run8 : Option (Grid 11) := box36647_15_gram647_run8Rows.map Grid.ofRows
private theorem box36647_15_gram647_run8_eq : (box36647_15_gram647_run0.bind (run row36647Orientation.signs 8 0xa210a0988096a986908686a598546052854290418210509885a686a5985491548154215485429041821082a985a6)) = box36647_15_gram647_run8 := by decide +kernel

private def box36647_15_gram647_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram647_run8.bind (run row36647Orientation.signs 8 0xa210a0988096a986908686a598546052854290418210509885a686a59854))).map Grid.toRows)
private def box36647_15_gram647_run16 : Option (Grid 11) := box36647_15_gram647_run16Rows.map Grid.ofRows
private theorem box36647_15_gram647_run16_eq : (box36647_15_gram647_run8.bind (run row36647Orientation.signs 8 0xa210a0988096a986908686a598546052854290418210509885a686a59854)) = box36647_15_gram647_run16 := by decide +kernel

private def box36647_15_gram647_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram647_run16.bind (run row36647Orientation.signs 7 0xa210a0988096a986908686a59854))).map Grid.toRows)
private def box36647_15_gram647_run24 : Option (Grid 11) := box36647_15_gram647_run24Rows.map Grid.ofRows
private theorem box36647_15_gram647_run24_eq : (box36647_15_gram647_run16.bind (run row36647Orientation.signs 7 0xa210a0988096a986908686a59854)) = box36647_15_gram647_run24 := by decide +kernel

private theorem box36647_15_gram647_run : box36647_15_gram646_left.bind (run row36647Orientation.signs 31 0xa210a0988096a986908686a598546052854290418210509885a686a5985491548154215485429041821082a985a642659564865491548154215480544051) = box36647_15_gram647_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0xa210a0988096a986908686a598546052854290418210509885a686a5985491548154215485429041821082a985a642659564865491548154215480544051 box36647_15_gram647_run0_eq (run_from_eq row36647Orientation.signs 8 15 0xa210a0988096a986908686a598546052854290418210509885a686a5985491548154215485429041821082a985a6 box36647_15_gram647_run8_eq (run_from_eq row36647Orientation.signs 8 7 0xa210a0988096a986908686a598546052854290418210509885a686a59854 box36647_15_gram647_run16_eq (box36647_15_gram647_run24_eq)))

def box36647_15_gram647 : Tree 11 := .close 31 0xa210a0988096a986908686a598546052854290418210509885a686a5985491548154215485429041821082a985a642659564865491548154215480544051
private theorem box36647_15_gram647_checked : box36647_15_gram647.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram646_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram647_run (by decide +kernel)

private def box36647_15_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram646_right.bind (run row36647Orientation.signs 7 0x21a6619491548154506260525041))).map Grid.toRows)
private def box36647_15_gram648_run0 : Option (Grid 11) := box36647_15_gram648_run0Rows.map Grid.ofRows
private theorem box36647_15_gram648_run0_eq : (box36647_15_gram646_right.bind (run row36647Orientation.signs 7 0x21a6619491548154506260525041)) = box36647_15_gram648_run0 := by decide +kernel

private theorem box36647_15_gram648_run : box36647_15_gram646_right.bind (run row36647Orientation.signs 7 0x21a6619491548154506260525041) = box36647_15_gram648_run0 :=
  box36647_15_gram648_run0_eq

private def box36647_15_gram648_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram648_run0 0 0 4 6 (-182677614321508) false).map Grid.toRows)
private def box36647_15_gram648_left : Option (Grid 11) := box36647_15_gram648_leftRows.map Grid.ofRows
private theorem box36647_15_gram648_left_eq : splitChild? row36647Orientation.signs box36647_15_gram648_run0 0 0 4 6 (-182677614321508) false = box36647_15_gram648_left := by decide +kernel

private def box36647_15_gram648_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram648_run0 0 0 4 6 (-182677614321508) true).map Grid.toRows)
private def box36647_15_gram648_right : Option (Grid 11) := box36647_15_gram648_rightRows.map Grid.ofRows
private theorem box36647_15_gram648_right_eq : splitChild? row36647Orientation.signs box36647_15_gram648_run0 0 0 4 6 (-182677614321508) true = box36647_15_gram648_right := by decide +kernel

private def box36647_15_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram648_left.bind (run row36647Orientation.signs 8 0xa482821082a9809521659854905185a981a6a46542658694a96495646154))).map Grid.toRows)
private def box36647_15_gram649_run0 : Option (Grid 11) := box36647_15_gram649_run0Rows.map Grid.ofRows
private theorem box36647_15_gram649_run0_eq : (box36647_15_gram648_left.bind (run row36647Orientation.signs 8 0xa482821082a9809521659854905185a981a6a46542658694a96495646154)) = box36647_15_gram649_run0 := by decide +kernel

private def box36647_15_gram649_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram649_run0.bind (run row36647Orientation.signs 7 0xa482821082a98095216598549051))).map Grid.toRows)
private def box36647_15_gram649_run8 : Option (Grid 11) := box36647_15_gram649_run8Rows.map Grid.ofRows
private theorem box36647_15_gram649_run8_eq : (box36647_15_gram649_run0.bind (run row36647Orientation.signs 7 0xa482821082a98095216598549051)) = box36647_15_gram649_run8 := by decide +kernel

private theorem box36647_15_gram649_run : box36647_15_gram648_left.bind (run row36647Orientation.signs 15 0xa482821082a9809521659854905185a981a6a46542658694a96495646154) = box36647_15_gram649_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0xa482821082a9809521659854905185a981a6a46542658694a96495646154 box36647_15_gram649_run0_eq (box36647_15_gram649_run8_eq)

def box36647_15_gram649 : Tree 11 := .close 15 0xa482821082a9809521659854905185a981a6a46542658694a96495646154
private theorem box36647_15_gram649_checked : box36647_15_gram649.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram648_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram649_run (by decide +kernel)

private def box36647_15_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram648_right.bind (run row36647Orientation.signs 8 0xa482821082a981958095a964985492549154815450626052854250619051821085a982a981a6a465426521656194a964956461548054))).map Grid.toRows)
private def box36647_15_gram650_run0 : Option (Grid 11) := box36647_15_gram650_run0Rows.map Grid.ofRows
private theorem box36647_15_gram650_run0_eq : (box36647_15_gram648_right.bind (run row36647Orientation.signs 8 0xa482821082a981958095a964985492549154815450626052854250619051821085a982a981a6a465426521656194a964956461548054)) = box36647_15_gram650_run0 := by decide +kernel

private def box36647_15_gram650_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram650_run0.bind (run row36647Orientation.signs 8 0xa482821082a981958095a964985492549154815450626052854250619051821085a982a981a6))).map Grid.toRows)
private def box36647_15_gram650_run8 : Option (Grid 11) := box36647_15_gram650_run8Rows.map Grid.ofRows
private theorem box36647_15_gram650_run8_eq : (box36647_15_gram650_run0.bind (run row36647Orientation.signs 8 0xa482821082a981958095a964985492549154815450626052854250619051821085a982a981a6)) = box36647_15_gram650_run8 := by decide +kernel

private def box36647_15_gram650_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram650_run8.bind (run row36647Orientation.signs 8 0xa482821082a981958095a96498549254915481545062))).map Grid.toRows)
private def box36647_15_gram650_run16 : Option (Grid 11) := box36647_15_gram650_run16Rows.map Grid.ofRows
private theorem box36647_15_gram650_run16_eq : (box36647_15_gram650_run8.bind (run row36647Orientation.signs 8 0xa482821082a981958095a96498549254915481545062)) = box36647_15_gram650_run16 := by decide +kernel

private def box36647_15_gram650_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram650_run16.bind (run row36647Orientation.signs 3 0xa482821082a9))).map Grid.toRows)
private def box36647_15_gram650_run24 : Option (Grid 11) := box36647_15_gram650_run24Rows.map Grid.ofRows
private theorem box36647_15_gram650_run24_eq : (box36647_15_gram650_run16.bind (run row36647Orientation.signs 3 0xa482821082a9)) = box36647_15_gram650_run24 := by decide +kernel

private theorem box36647_15_gram650_run : box36647_15_gram648_right.bind (run row36647Orientation.signs 27 0xa482821082a981958095a964985492549154815450626052854250619051821085a982a981a6a465426521656194a964956461548054) = box36647_15_gram650_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0xa482821082a981958095a964985492549154815450626052854250619051821085a982a981a6a465426521656194a964956461548054 box36647_15_gram650_run0_eq (run_from_eq row36647Orientation.signs 8 11 0xa482821082a981958095a964985492549154815450626052854250619051821085a982a981a6 box36647_15_gram650_run8_eq (run_from_eq row36647Orientation.signs 8 3 0xa482821082a981958095a96498549254915481545062 box36647_15_gram650_run16_eq (box36647_15_gram650_run24_eq)))

def box36647_15_gram650 : Tree 11 := .close 27 0xa482821082a981958095a964985492549154815450626052854250619051821085a982a981a6a465426521656194a964956461548054
private theorem box36647_15_gram650_checked : box36647_15_gram650.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram648_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram650_run (by decide +kernel)

def box36647_15_gram648 : Tree 11 := .split 7 0x21a6619491548154506260525041 4 6 (-182677614321508) box36647_15_gram649 box36647_15_gram650
private theorem box36647_15_gram648_checked : box36647_15_gram648.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram646_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram648_run box36647_15_gram648_left_eq box36647_15_gram648_right_eq box36647_15_gram649_checked box36647_15_gram650_checked

def box36647_15_gram646 : Tree 11 := .split 34 0x85a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865485a6865480959854904185a986a4a96498549154405185a6a465a2654265956450626052 4 5 (10776648116988) box36647_15_gram647 box36647_15_gram648
private theorem box36647_15_gram646_checked : box36647_15_gram646.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram642_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram646_run box36647_15_gram646_left_eq box36647_15_gram646_right_eq box36647_15_gram647_checked box36647_15_gram648_checked

def box36647_15_gram642 : Tree 11 := .split 0 0x0 5 6 (163614770055331) box36647_15_gram643 box36647_15_gram646
private theorem box36647_15_gram642_checked : box36647_15_gram642.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram634_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram642_run box36647_15_gram642_left_eq box36647_15_gram642_right_eq box36647_15_gram643_checked box36647_15_gram646_checked

def box36647_15_gram634 : Tree 11 := .split 3 0x42a6a4515041 4 6 (-188816934543098) box36647_15_gram635 box36647_15_gram642
theorem box36647_15_gram634_checked : box36647_15_gram634.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram633_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram634_run box36647_15_gram634_left_eq box36647_15_gram634_right_eq box36647_15_gram635_checked box36647_15_gram642_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
