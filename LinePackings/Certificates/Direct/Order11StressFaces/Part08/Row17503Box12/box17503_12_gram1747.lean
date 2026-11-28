module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box12.Bounds

/-! # Gram checks for row 17503 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_12_gram1747_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1746_left.bind (run row17503Orientation.signs 8 0x9381918484a1904184a040a1a0818031))).map Grid.toRows)
private def box17503_12_gram1747_run0 : Option (Grid 11) := box17503_12_gram1747_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1747_run0_eq : (box17503_12_gram1746_left.bind (run row17503Orientation.signs 8 0x9381918484a1904184a040a1a0818031)) = box17503_12_gram1747_run0 := by decide +kernel

private theorem box17503_12_gram1747_run : box17503_12_gram1746_left.bind (run row17503Orientation.signs 8 0x9381918484a1904184a040a1a0818031) = box17503_12_gram1747_run0 :=
  box17503_12_gram1747_run0_eq

private def box17503_12_gram1747_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1747_run0 0 0 8 10 (-13398837472053) false).map Grid.toRows)
private def box17503_12_gram1747_left : Option (Grid 11) := box17503_12_gram1747_leftRows.map Grid.ofRows
private theorem box17503_12_gram1747_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1747_run0 0 0 8 10 (-13398837472053) false = box17503_12_gram1747_left := by decide +kernel

private def box17503_12_gram1747_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1747_run0 0 0 8 10 (-13398837472053) true).map Grid.toRows)
private def box17503_12_gram1747_right : Option (Grid 11) := box17503_12_gram1747_rightRows.map Grid.ofRows
private theorem box17503_12_gram1747_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1747_run0 0 0 8 10 (-13398837472053) true = box17503_12_gram1747_right := by decide +kernel

private def box17503_12_gram1748_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1747_left.bind (run row17503Orientation.signs 3 0xa28587a3a381))).map Grid.toRows)
private def box17503_12_gram1748_run0 : Option (Grid 11) := box17503_12_gram1748_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1748_run0_eq : (box17503_12_gram1747_left.bind (run row17503Orientation.signs 3 0xa28587a3a381)) = box17503_12_gram1748_run0 := by decide +kernel

private theorem box17503_12_gram1748_run : box17503_12_gram1747_left.bind (run row17503Orientation.signs 3 0xa28587a3a381) = box17503_12_gram1748_run0 :=
  box17503_12_gram1748_run0_eq

private def box17503_12_gram1748_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1748_run0 0 0 1 10 (112815980040712) false).map Grid.toRows)
private def box17503_12_gram1748_left : Option (Grid 11) := box17503_12_gram1748_leftRows.map Grid.ofRows
private theorem box17503_12_gram1748_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1748_run0 0 0 1 10 (112815980040712) false = box17503_12_gram1748_left := by decide +kernel

private def box17503_12_gram1748_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1748_run0 0 0 1 10 (112815980040712) true).map Grid.toRows)
private def box17503_12_gram1748_right : Option (Grid 11) := box17503_12_gram1748_rightRows.map Grid.ofRows
private theorem box17503_12_gram1748_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1748_run0 0 0 1 10 (112815980040712) true = box17503_12_gram1748_right := by decide +kernel

private def box17503_12_gram1749_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1748_left.bind (run row17503Orientation.signs 8 0x90529231958032707230213095a893a890a850a8a087927672859184a97474a197818031703184a03270723075a874a871a881a7a387a0879184918371837083817387a184a140a1a081))).map Grid.toRows)
private def box17503_12_gram1749_run0 : Option (Grid 11) := box17503_12_gram1749_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1749_run0_eq : (box17503_12_gram1748_left.bind (run row17503Orientation.signs 8 0x90529231958032707230213095a893a890a850a8a087927672859184a97474a197818031703184a03270723075a874a871a881a7a387a0879184918371837083817387a184a140a1a081)) = box17503_12_gram1749_run0 := by decide +kernel

private def box17503_12_gram1749_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1749_run0.bind (run row17503Orientation.signs 8 0x90529231958032707230213095a893a890a850a8a087927672859184a97474a197818031703184a03270723075a874a871a881a7a387a0879184))).map Grid.toRows)
private def box17503_12_gram1749_run8 : Option (Grid 11) := box17503_12_gram1749_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1749_run8_eq : (box17503_12_gram1749_run0.bind (run row17503Orientation.signs 8 0x90529231958032707230213095a893a890a850a8a087927672859184a97474a197818031703184a03270723075a874a871a881a7a387a0879184)) = box17503_12_gram1749_run8 := by decide +kernel

private def box17503_12_gram1749_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1749_run8.bind (run row17503Orientation.signs 8 0x90529231958032707230213095a893a890a850a8a087927672859184a97474a197818031703184a03270))).map Grid.toRows)
private def box17503_12_gram1749_run16 : Option (Grid 11) := box17503_12_gram1749_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1749_run16_eq : (box17503_12_gram1749_run8.bind (run row17503Orientation.signs 8 0x90529231958032707230213095a893a890a850a8a087927672859184a97474a197818031703184a03270)) = box17503_12_gram1749_run16 := by decide +kernel

private def box17503_12_gram1749_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1749_run16.bind (run row17503Orientation.signs 8 0x90529231958032707230213095a893a890a850a8a08792767285))).map Grid.toRows)
private def box17503_12_gram1749_run24 : Option (Grid 11) := box17503_12_gram1749_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1749_run24_eq : (box17503_12_gram1749_run16.bind (run row17503Orientation.signs 8 0x90529231958032707230213095a893a890a850a8a08792767285)) = box17503_12_gram1749_run24 := by decide +kernel

private def box17503_12_gram1749_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1749_run24.bind (run row17503Orientation.signs 5 0x90529231958032707230))).map Grid.toRows)
private def box17503_12_gram1749_run32 : Option (Grid 11) := box17503_12_gram1749_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1749_run32_eq : (box17503_12_gram1749_run24.bind (run row17503Orientation.signs 5 0x90529231958032707230)) = box17503_12_gram1749_run32 := by decide +kernel

private theorem box17503_12_gram1749_run : box17503_12_gram1748_left.bind (run row17503Orientation.signs 37 0x90529231958032707230213095a893a890a850a8a087927672859184a97474a197818031703184a03270723075a874a871a881a7a387a0879184918371837083817387a184a140a1a081) = box17503_12_gram1749_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x90529231958032707230213095a893a890a850a8a087927672859184a97474a197818031703184a03270723075a874a871a881a7a387a0879184918371837083817387a184a140a1a081 box17503_12_gram1749_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x90529231958032707230213095a893a890a850a8a087927672859184a97474a197818031703184a03270723075a874a871a881a7a387a0879184 box17503_12_gram1749_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x90529231958032707230213095a893a890a850a8a087927672859184a97474a197818031703184a03270 box17503_12_gram1749_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x90529231958032707230213095a893a890a850a8a08792767285 box17503_12_gram1749_run24_eq (box17503_12_gram1749_run32_eq))))

def box17503_12_gram1749 : Tree 11 := .close 37 0x90529231958032707230213095a893a890a850a8a087927672859184a97474a197818031703184a03270723075a874a871a881a7a387a0879184918371837083817387a184a140a1a081
private theorem box17503_12_gram1749_checked : box17503_12_gram1749.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1748_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1749_run (by decide +kernel)

private def box17503_12_gram1750_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1748_right.bind (run row17503Orientation.signs 8 0x9183938191849183938184a0918340a19381a25151a8a08751a49184708387a184a1))).map Grid.toRows)
private def box17503_12_gram1750_run0 : Option (Grid 11) := box17503_12_gram1750_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1750_run0_eq : (box17503_12_gram1748_right.bind (run row17503Orientation.signs 8 0x9183938191849183938184a0918340a19381a25151a8a08751a49184708387a184a1)) = box17503_12_gram1750_run0 := by decide +kernel

private def box17503_12_gram1750_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1750_run0.bind (run row17503Orientation.signs 8 0x9183938191849183938184a0918340a19381))).map Grid.toRows)
private def box17503_12_gram1750_run8 : Option (Grid 11) := box17503_12_gram1750_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1750_run8_eq : (box17503_12_gram1750_run0.bind (run row17503Orientation.signs 8 0x9183938191849183938184a0918340a19381)) = box17503_12_gram1750_run8 := by decide +kernel

private def box17503_12_gram1750_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1750_run8.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_12_gram1750_run16 : Option (Grid 11) := box17503_12_gram1750_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1750_run16_eq : (box17503_12_gram1750_run8.bind (run row17503Orientation.signs 1 0x9183)) = box17503_12_gram1750_run16 := by decide +kernel

private theorem box17503_12_gram1750_run : box17503_12_gram1748_right.bind (run row17503Orientation.signs 17 0x9183938191849183938184a0918340a19381a25151a8a08751a49184708387a184a1) = box17503_12_gram1750_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x9183938191849183938184a0918340a19381a25151a8a08751a49184708387a184a1 box17503_12_gram1750_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x9183938191849183938184a0918340a19381 box17503_12_gram1750_run8_eq (box17503_12_gram1750_run16_eq))

private def box17503_12_gram1750_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1750_run16 0 0 1 8 (163608991697155) false).map Grid.toRows)
private def box17503_12_gram1750_left : Option (Grid 11) := box17503_12_gram1750_leftRows.map Grid.ofRows
private theorem box17503_12_gram1750_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1750_run16 0 0 1 8 (163608991697155) false = box17503_12_gram1750_left := by decide +kernel

private def box17503_12_gram1750_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1750_run16 0 0 1 8 (163608991697155) true).map Grid.toRows)
private def box17503_12_gram1750_right : Option (Grid 11) := box17503_12_gram1750_rightRows.map Grid.ofRows
private theorem box17503_12_gram1750_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1750_run16 0 0 1 8 (163608991697155) true = box17503_12_gram1750_right := by decide +kernel

private def box17503_12_gram1751_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1750_left.bind (run row17503Orientation.signs 8 0x92769781923132a021a0a3803270a2502150723071a851a870a850a8a08791849183708387a184a19381a0818031))).map Grid.toRows)
private def box17503_12_gram1751_run0 : Option (Grid 11) := box17503_12_gram1751_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1751_run0_eq : (box17503_12_gram1750_left.bind (run row17503Orientation.signs 8 0x92769781923132a021a0a3803270a2502150723071a851a870a850a8a08791849183708387a184a19381a0818031)) = box17503_12_gram1751_run0 := by decide +kernel

private def box17503_12_gram1751_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1751_run0.bind (run row17503Orientation.signs 8 0x92769781923132a021a0a3803270a2502150723071a851a870a850a8a087))).map Grid.toRows)
private def box17503_12_gram1751_run8 : Option (Grid 11) := box17503_12_gram1751_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1751_run8_eq : (box17503_12_gram1751_run0.bind (run row17503Orientation.signs 8 0x92769781923132a021a0a3803270a2502150723071a851a870a850a8a087)) = box17503_12_gram1751_run8 := by decide +kernel

private def box17503_12_gram1751_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1751_run8.bind (run row17503Orientation.signs 7 0x92769781923132a021a0a3803270))).map Grid.toRows)
private def box17503_12_gram1751_run16 : Option (Grid 11) := box17503_12_gram1751_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1751_run16_eq : (box17503_12_gram1751_run8.bind (run row17503Orientation.signs 7 0x92769781923132a021a0a3803270)) = box17503_12_gram1751_run16 := by decide +kernel

private theorem box17503_12_gram1751_run : box17503_12_gram1750_left.bind (run row17503Orientation.signs 23 0x92769781923132a021a0a3803270a2502150723071a851a870a850a8a08791849183708387a184a19381a0818031) = box17503_12_gram1751_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x92769781923132a021a0a3803270a2502150723071a851a870a850a8a08791849183708387a184a19381a0818031 box17503_12_gram1751_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x92769781923132a021a0a3803270a2502150723071a851a870a850a8a087 box17503_12_gram1751_run8_eq (box17503_12_gram1751_run16_eq))

def box17503_12_gram1751 : Tree 11 := .close 23 0x92769781923132a021a0a3803270a2502150723071a851a870a850a8a08791849183708387a184a19381a0818031
private theorem box17503_12_gram1751_checked : box17503_12_gram1751.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1750_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1751_run (by decide +kernel)

private def box17503_12_gram1752_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1750_right.bind (run row17503Orientation.signs 8 0x90766073639297629231972132402130321093a890a8429821977296927697814251a941923121303285918491839381438184a054a082a0723053a871a870a850a8a0879184918384a140a1a3819381a0818031))).map Grid.toRows)
private def box17503_12_gram1752_run0 : Option (Grid 11) := box17503_12_gram1752_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1752_run0_eq : (box17503_12_gram1750_right.bind (run row17503Orientation.signs 8 0x90766073639297629231972132402130321093a890a8429821977296927697814251a941923121303285918491839381438184a054a082a0723053a871a870a850a8a0879184918384a140a1a3819381a0818031)) = box17503_12_gram1752_run0 := by decide +kernel

private def box17503_12_gram1752_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1752_run0.bind (run row17503Orientation.signs 8 0x90766073639297629231972132402130321093a890a8429821977296927697814251a941923121303285918491839381438184a054a082a0723053a871a870a850a8a087))).map Grid.toRows)
private def box17503_12_gram1752_run8 : Option (Grid 11) := box17503_12_gram1752_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1752_run8_eq : (box17503_12_gram1752_run0.bind (run row17503Orientation.signs 8 0x90766073639297629231972132402130321093a890a8429821977296927697814251a941923121303285918491839381438184a054a082a0723053a871a870a850a8a087)) = box17503_12_gram1752_run8 := by decide +kernel

private def box17503_12_gram1752_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1752_run8.bind (run row17503Orientation.signs 8 0x90766073639297629231972132402130321093a890a8429821977296927697814251a941923121303285918491839381438184a0))).map Grid.toRows)
private def box17503_12_gram1752_run16 : Option (Grid 11) := box17503_12_gram1752_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1752_run16_eq : (box17503_12_gram1752_run8.bind (run row17503Orientation.signs 8 0x90766073639297629231972132402130321093a890a8429821977296927697814251a941923121303285918491839381438184a0)) = box17503_12_gram1752_run16 := by decide +kernel

private def box17503_12_gram1752_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1752_run16.bind (run row17503Orientation.signs 8 0x90766073639297629231972132402130321093a890a8429821977296927697814251a941))).map Grid.toRows)
private def box17503_12_gram1752_run24 : Option (Grid 11) := box17503_12_gram1752_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1752_run24_eq : (box17503_12_gram1752_run16.bind (run row17503Orientation.signs 8 0x90766073639297629231972132402130321093a890a8429821977296927697814251a941)) = box17503_12_gram1752_run24 := by decide +kernel

private def box17503_12_gram1752_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1752_run24.bind (run row17503Orientation.signs 8 0x90766073639297629231972132402130321093a8))).map Grid.toRows)
private def box17503_12_gram1752_run32 : Option (Grid 11) := box17503_12_gram1752_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1752_run32_eq : (box17503_12_gram1752_run24.bind (run row17503Orientation.signs 8 0x90766073639297629231972132402130321093a8)) = box17503_12_gram1752_run32 := by decide +kernel

private def box17503_12_gram1752_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1752_run32.bind (run row17503Orientation.signs 2 0x90766073))).map Grid.toRows)
private def box17503_12_gram1752_run40 : Option (Grid 11) := box17503_12_gram1752_run40Rows.map Grid.ofRows
private theorem box17503_12_gram1752_run40_eq : (box17503_12_gram1752_run32.bind (run row17503Orientation.signs 2 0x90766073)) = box17503_12_gram1752_run40 := by decide +kernel

private theorem box17503_12_gram1752_run : box17503_12_gram1750_right.bind (run row17503Orientation.signs 42 0x90766073639297629231972132402130321093a890a8429821977296927697814251a941923121303285918491839381438184a054a082a0723053a871a870a850a8a0879184918384a140a1a3819381a0818031) = box17503_12_gram1752_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x90766073639297629231972132402130321093a890a8429821977296927697814251a941923121303285918491839381438184a054a082a0723053a871a870a850a8a0879184918384a140a1a3819381a0818031 box17503_12_gram1752_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x90766073639297629231972132402130321093a890a8429821977296927697814251a941923121303285918491839381438184a054a082a0723053a871a870a850a8a087 box17503_12_gram1752_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x90766073639297629231972132402130321093a890a8429821977296927697814251a941923121303285918491839381438184a0 box17503_12_gram1752_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x90766073639297629231972132402130321093a890a8429821977296927697814251a941 box17503_12_gram1752_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x90766073639297629231972132402130321093a8 box17503_12_gram1752_run32_eq (box17503_12_gram1752_run40_eq)))))

def box17503_12_gram1752 : Tree 11 := .close 42 0x90766073639297629231972132402130321093a890a8429821977296927697814251a941923121303285918491839381438184a054a082a0723053a871a870a850a8a0879184918384a140a1a3819381a0818031
private theorem box17503_12_gram1752_checked : box17503_12_gram1752.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1750_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1752_run (by decide +kernel)

def box17503_12_gram1750 : Tree 11 := .split 17 0x9183938191849183938184a0918340a19381a25151a8a08751a49184708387a184a1 1 8 (163608991697155) box17503_12_gram1751 box17503_12_gram1752
private theorem box17503_12_gram1750_checked : box17503_12_gram1750.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1748_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1750_run box17503_12_gram1750_left_eq box17503_12_gram1750_right_eq box17503_12_gram1751_checked box17503_12_gram1752_checked

def box17503_12_gram1748 : Tree 11 := .split 3 0xa28587a3a381 1 10 (112815980040712) box17503_12_gram1749 box17503_12_gram1750
private theorem box17503_12_gram1748_checked : box17503_12_gram1748.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1747_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1748_run box17503_12_gram1748_left_eq box17503_12_gram1748_right_eq box17503_12_gram1749_checked box17503_12_gram1750_checked

private def box17503_12_gram1753_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1747_right.bind (run row17503Orientation.signs 6 0x518353a851a887a3a381a081))).map Grid.toRows)
private def box17503_12_gram1753_run0 : Option (Grid 11) := box17503_12_gram1753_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1753_run0_eq : (box17503_12_gram1747_right.bind (run row17503Orientation.signs 6 0x518353a851a887a3a381a081)) = box17503_12_gram1753_run0 := by decide +kernel

private theorem box17503_12_gram1753_run : box17503_12_gram1747_right.bind (run row17503Orientation.signs 6 0x518353a851a887a3a381a081) = box17503_12_gram1753_run0 :=
  box17503_12_gram1753_run0_eq

private def box17503_12_gram1753_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1753_run0 0 0 1 10 (112815980040712) false).map Grid.toRows)
private def box17503_12_gram1753_left : Option (Grid 11) := box17503_12_gram1753_leftRows.map Grid.ofRows
private theorem box17503_12_gram1753_left_eq : splitChild? row17503Orientation.signs box17503_12_gram1753_run0 0 0 1 10 (112815980040712) false = box17503_12_gram1753_left := by decide +kernel

private def box17503_12_gram1753_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_12_gram1753_run0 0 0 1 10 (112815980040712) true).map Grid.toRows)
private def box17503_12_gram1753_right : Option (Grid 11) := box17503_12_gram1753_rightRows.map Grid.ofRows
private theorem box17503_12_gram1753_right_eq : splitChild? row17503Orientation.signs box17503_12_gram1753_run0 0 0 1 10 (112815980040712) true = box17503_12_gram1753_right := by decide +kernel

private def box17503_12_gram1754_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1753_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_12_gram1754_run0 : Option (Grid 11) := box17503_12_gram1754_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1754_run0_eq : (box17503_12_gram1753_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_12_gram1754_run0 := by decide +kernel

private theorem box17503_12_gram1754_run : box17503_12_gram1753_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_12_gram1754_run0 :=
  box17503_12_gram1754_run0_eq

def box17503_12_gram1754 : Tree 11 := .close 2 0x817387a1
private theorem box17503_12_gram1754_checked : box17503_12_gram1754.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1753_left = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1754_run (by decide +kernel)

private def box17503_12_gram1755_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1753_right.bind (run row17503Orientation.signs 8 0x93212130321093a8219772969276978192717251a941923132707230213032a591849183a3717251703184a075a853a871a870a8a387a08787a1938187a5918475a184a140a1a041))).map Grid.toRows)
private def box17503_12_gram1755_run0 : Option (Grid 11) := box17503_12_gram1755_run0Rows.map Grid.ofRows
private theorem box17503_12_gram1755_run0_eq : (box17503_12_gram1753_right.bind (run row17503Orientation.signs 8 0x93212130321093a8219772969276978192717251a941923132707230213032a591849183a3717251703184a075a853a871a870a8a387a08787a1938187a5918475a184a140a1a041)) = box17503_12_gram1755_run0 := by decide +kernel

private def box17503_12_gram1755_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1755_run0.bind (run row17503Orientation.signs 8 0x93212130321093a8219772969276978192717251a941923132707230213032a591849183a3717251703184a075a853a871a870a8a387a087))).map Grid.toRows)
private def box17503_12_gram1755_run8 : Option (Grid 11) := box17503_12_gram1755_run8Rows.map Grid.ofRows
private theorem box17503_12_gram1755_run8_eq : (box17503_12_gram1755_run0.bind (run row17503Orientation.signs 8 0x93212130321093a8219772969276978192717251a941923132707230213032a591849183a3717251703184a075a853a871a870a8a387a087)) = box17503_12_gram1755_run8 := by decide +kernel

private def box17503_12_gram1755_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1755_run8.bind (run row17503Orientation.signs 8 0x93212130321093a8219772969276978192717251a941923132707230213032a591849183a3717251))).map Grid.toRows)
private def box17503_12_gram1755_run16 : Option (Grid 11) := box17503_12_gram1755_run16Rows.map Grid.ofRows
private theorem box17503_12_gram1755_run16_eq : (box17503_12_gram1755_run8.bind (run row17503Orientation.signs 8 0x93212130321093a8219772969276978192717251a941923132707230213032a591849183a3717251)) = box17503_12_gram1755_run16 := by decide +kernel

private def box17503_12_gram1755_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1755_run16.bind (run row17503Orientation.signs 8 0x93212130321093a8219772969276978192717251a9419231))).map Grid.toRows)
private def box17503_12_gram1755_run24 : Option (Grid 11) := box17503_12_gram1755_run24Rows.map Grid.ofRows
private theorem box17503_12_gram1755_run24_eq : (box17503_12_gram1755_run16.bind (run row17503Orientation.signs 8 0x93212130321093a8219772969276978192717251a9419231)) = box17503_12_gram1755_run24 := by decide +kernel

private def box17503_12_gram1755_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_12_gram1755_run24.bind (run row17503Orientation.signs 4 0x93212130321093a8))).map Grid.toRows)
private def box17503_12_gram1755_run32 : Option (Grid 11) := box17503_12_gram1755_run32Rows.map Grid.ofRows
private theorem box17503_12_gram1755_run32_eq : (box17503_12_gram1755_run24.bind (run row17503Orientation.signs 4 0x93212130321093a8)) = box17503_12_gram1755_run32 := by decide +kernel

private theorem box17503_12_gram1755_run : box17503_12_gram1753_right.bind (run row17503Orientation.signs 36 0x93212130321093a8219772969276978192717251a941923132707230213032a591849183a3717251703184a075a853a871a870a8a387a08787a1938187a5918475a184a140a1a041) = box17503_12_gram1755_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x93212130321093a8219772969276978192717251a941923132707230213032a591849183a3717251703184a075a853a871a870a8a387a08787a1938187a5918475a184a140a1a041 box17503_12_gram1755_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x93212130321093a8219772969276978192717251a941923132707230213032a591849183a3717251703184a075a853a871a870a8a387a087 box17503_12_gram1755_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x93212130321093a8219772969276978192717251a941923132707230213032a591849183a3717251 box17503_12_gram1755_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x93212130321093a8219772969276978192717251a9419231 box17503_12_gram1755_run24_eq (box17503_12_gram1755_run32_eq))))

def box17503_12_gram1755 : Tree 11 := .close 36 0x93212130321093a8219772969276978192717251a941923132707230213032a591849183a3717251703184a075a853a871a870a8a387a08787a1938187a5918475a184a140a1a041
private theorem box17503_12_gram1755_checked : box17503_12_gram1755.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1753_right = true :=
  Tree.checkToFrom_close_eq box17503_12_gram1755_run (by decide +kernel)

def box17503_12_gram1753 : Tree 11 := .split 6 0x518353a851a887a3a381a081 1 10 (112815980040712) box17503_12_gram1754 box17503_12_gram1755
private theorem box17503_12_gram1753_checked : box17503_12_gram1753.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1747_right = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1753_run box17503_12_gram1753_left_eq box17503_12_gram1753_right_eq box17503_12_gram1754_checked box17503_12_gram1755_checked

def box17503_12_gram1747 : Tree 11 := .split 8 0x9381918484a1904184a040a1a0818031 8 10 (-13398837472053) box17503_12_gram1748 box17503_12_gram1753
theorem box17503_12_gram1747_checked : box17503_12_gram1747.checkToFrom row17503Orientation.signs (fun _ => false) box17503_12_gram1746_left = true :=
  Tree.checkToFrom_split_eq box17503_12_gram1747_run box17503_12_gram1747_left_eq box17503_12_gram1747_right_eq box17503_12_gram1748_checked box17503_12_gram1753_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
