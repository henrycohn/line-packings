module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box09.Bounds

/-! # Gram checks for row 36647 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_9_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram92_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a2a26565a2a26565a2a26565a261a5a2659564))).map Grid.toRows)
private def box36647_9_gram93_run0 : Option (Grid 11) := box36647_9_gram93_run0Rows.map Grid.ofRows
private theorem box36647_9_gram93_run0_eq : (box36647_9_gram92_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a2a26565a2a26565a2a26565a261a5a2659564)) = box36647_9_gram93_run0 := by decide +kernel

private def box36647_9_gram93_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram93_run0.bind (run row36647Orientation.signs 7 0xa26565a2a26565a2a26565a2a265))).map Grid.toRows)
private def box36647_9_gram93_run8 : Option (Grid 11) := box36647_9_gram93_run8Rows.map Grid.ofRows
private theorem box36647_9_gram93_run8_eq : (box36647_9_gram93_run0.bind (run row36647Orientation.signs 7 0xa26565a2a26565a2a26565a2a265)) = box36647_9_gram93_run8 := by decide +kernel

private theorem box36647_9_gram93_run : box36647_9_gram92_left.bind (run row36647Orientation.signs 15 0xa26565a2a26565a2a26565a2a26565a2a26565a2a26565a261a5a2659564) = box36647_9_gram93_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0xa26565a2a26565a2a26565a2a26565a2a26565a2a26565a261a5a2659564 box36647_9_gram93_run0_eq (box36647_9_gram93_run8_eq)

private def box36647_9_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram93_run8 0 0 4 5 (72774703502950) false).map Grid.toRows)
private def box36647_9_gram93_left : Option (Grid 11) := box36647_9_gram93_leftRows.map Grid.ofRows
private theorem box36647_9_gram93_left_eq : splitChild? row36647Orientation.signs box36647_9_gram93_run8 0 0 4 5 (72774703502950) false = box36647_9_gram93_left := by decide +kernel

private def box36647_9_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram93_run8 0 0 4 5 (72774703502950) true).map Grid.toRows)
private def box36647_9_gram93_right : Option (Grid 11) := box36647_9_gram93_rightRows.map Grid.ofRows
private theorem box36647_9_gram93_right_eq : splitChild? row36647Orientation.signs box36647_9_gram93_run8 0 0 4 5 (72774703502950) true = box36647_9_gram93_right := by decide +kernel

private def box36647_9_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram93_left.bind (run row36647Orientation.signs 8 0x32103120321031203210312032103120321031204265a45242512165615421a66194915465a2))).map Grid.toRows)
private def box36647_9_gram94_run0 : Option (Grid 11) := box36647_9_gram94_run0Rows.map Grid.ofRows
private theorem box36647_9_gram94_run0_eq : (box36647_9_gram93_left.bind (run row36647Orientation.signs 8 0x32103120321031203210312032103120321031204265a45242512165615421a66194915465a2)) = box36647_9_gram94_run0 := by decide +kernel

private def box36647_9_gram94_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram94_run0.bind (run row36647Orientation.signs 8 0x32103120321031203210312032103120321031204265))).map Grid.toRows)
private def box36647_9_gram94_run8 : Option (Grid 11) := box36647_9_gram94_run8Rows.map Grid.ofRows
private theorem box36647_9_gram94_run8_eq : (box36647_9_gram94_run0.bind (run row36647Orientation.signs 8 0x32103120321031203210312032103120321031204265)) = box36647_9_gram94_run8 := by decide +kernel

private def box36647_9_gram94_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram94_run8.bind (run row36647Orientation.signs 3 0x321031203210))).map Grid.toRows)
private def box36647_9_gram94_run16 : Option (Grid 11) := box36647_9_gram94_run16Rows.map Grid.ofRows
private theorem box36647_9_gram94_run16_eq : (box36647_9_gram94_run8.bind (run row36647Orientation.signs 3 0x321031203210)) = box36647_9_gram94_run16 := by decide +kernel

private theorem box36647_9_gram94_run : box36647_9_gram93_left.bind (run row36647Orientation.signs 19 0x32103120321031203210312032103120321031204265a45242512165615421a66194915465a2) = box36647_9_gram94_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x32103120321031203210312032103120321031204265a45242512165615421a66194915465a2 box36647_9_gram94_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x32103120321031203210312032103120321031204265 box36647_9_gram94_run8_eq (box36647_9_gram94_run16_eq))

private def box36647_9_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram94_run16 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram94_left : Option (Grid 11) := box36647_9_gram94_leftRows.map Grid.ofRows
private theorem box36647_9_gram94_left_eq : splitChild? row36647Orientation.signs box36647_9_gram94_run16 0 0 4 6 (-173368048372835) false = box36647_9_gram94_left := by decide +kernel

private def box36647_9_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram94_run16 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram94_right : Option (Grid 11) := box36647_9_gram94_rightRows.map Grid.ofRows
private theorem box36647_9_gram94_right_eq : splitChild? row36647Orientation.signs box36647_9_gram94_run16 0 0 4 6 (-173368048372835) true = box36647_9_gram94_right := by decide +kernel

private def box36647_9_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram94_left.bind (run row36647Orientation.signs 8 0x92a6a964986450217495a46586949564))).map Grid.toRows)
private def box36647_9_gram95_run0 : Option (Grid 11) := box36647_9_gram95_run0Rows.map Grid.ofRows
private theorem box36647_9_gram95_run0_eq : (box36647_9_gram94_left.bind (run row36647Orientation.signs 8 0x92a6a964986450217495a46586949564)) = box36647_9_gram95_run0 := by decide +kernel

private theorem box36647_9_gram95_run : box36647_9_gram94_left.bind (run row36647Orientation.signs 8 0x92a6a964986450217495a46586949564) = box36647_9_gram95_run0 :=
  box36647_9_gram95_run0_eq

private def box36647_9_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram95_run0 0 0 4 5 (60200535394214) false).map Grid.toRows)
private def box36647_9_gram95_left : Option (Grid 11) := box36647_9_gram95_leftRows.map Grid.ofRows
private theorem box36647_9_gram95_left_eq : splitChild? row36647Orientation.signs box36647_9_gram95_run0 0 0 4 5 (60200535394214) false = box36647_9_gram95_left := by decide +kernel

private def box36647_9_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram95_run0 0 0 4 5 (60200535394214) true).map Grid.toRows)
private def box36647_9_gram95_right : Option (Grid 11) := box36647_9_gram95_rightRows.map Grid.ofRows
private theorem box36647_9_gram95_right_eq : splitChild? row36647Orientation.signs box36647_9_gram95_run0 0 0 4 5 (60200535394214) true = box36647_9_gram95_right := by decide +kernel

private def box36647_9_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram95_left.bind (run row36647Orientation.signs 8 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254715470838273807374929072a0629842874270a160a1a751327080a9a765765472547154708382737492a062874290a170a160a1a75182a980a9a76598647654725471547492a06290a160a185a682a681a686a4a9649254725491547492a0626052605190415021a4654265a165216595649254725491546154749242514051))).map Grid.toRows)
private def box36647_9_gram96_run0 : Option (Grid 11) := box36647_9_gram96_run0Rows.map Grid.ofRows
private theorem box36647_9_gram96_run0_eq : (box36647_9_gram95_left.bind (run row36647Orientation.signs 8 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254715470838273807374929072a0629842874270a160a1a751327080a9a765765472547154708382737492a062874290a170a160a1a75182a980a9a76598647654725471547492a06290a160a185a682a681a686a4a9649254725491547492a0626052605190415021a4654265a165216595649254725491546154749242514051)) = box36647_9_gram96_run0 := by decide +kernel

private def box36647_9_gram96_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram96_run0.bind (run row36647Orientation.signs 8 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254715470838273807374929072a0629842874270a160a1a751327080a9a765765472547154708382737492a062874290a170a160a1a75182a980a9a76598647654725471547492a06290a160a185a682a681a686a4a9649254725491547492a0626052605190415021a4654265a1652165))).map Grid.toRows)
private def box36647_9_gram96_run8 : Option (Grid 11) := box36647_9_gram96_run8Rows.map Grid.ofRows
private theorem box36647_9_gram96_run8_eq : (box36647_9_gram96_run0.bind (run row36647Orientation.signs 8 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254715470838273807374929072a0629842874270a160a1a751327080a9a765765472547154708382737492a062874290a170a160a1a75182a980a9a76598647654725471547492a06290a160a185a682a681a686a4a9649254725491547492a0626052605190415021a4654265a1652165)) = box36647_9_gram96_run8 := by decide +kernel

private def box36647_9_gram96_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram96_run8.bind (run row36647Orientation.signs 8 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254715470838273807374929072a0629842874270a160a1a751327080a9a765765472547154708382737492a062874290a170a160a1a75182a980a9a76598647654725471547492a06290a160a185a682a681a686a4a9649254725491547492a062))).map Grid.toRows)
private def box36647_9_gram96_run16 : Option (Grid 11) := box36647_9_gram96_run16Rows.map Grid.ofRows
private theorem box36647_9_gram96_run16_eq : (box36647_9_gram96_run8.bind (run row36647Orientation.signs 8 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254715470838273807374929072a0629842874270a160a1a751327080a9a765765472547154708382737492a062874290a170a160a1a75182a980a9a76598647654725471547492a06290a160a185a682a681a686a4a9649254725491547492a062)) = box36647_9_gram96_run16 := by decide +kernel

private def box36647_9_gram96_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram96_run16.bind (run row36647Orientation.signs 8 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254715470838273807374929072a0629842874270a160a1a751327080a9a765765472547154708382737492a062874290a170a160a1a75182a980a9a76598647654725471547492a06290a160a185a682a6))).map Grid.toRows)
private def box36647_9_gram96_run24 : Option (Grid 11) := box36647_9_gram96_run24Rows.map Grid.ofRows
private theorem box36647_9_gram96_run24_eq : (box36647_9_gram96_run16.bind (run row36647Orientation.signs 8 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254715470838273807374929072a0629842874270a160a1a751327080a9a765765472547154708382737492a062874290a170a160a1a75182a980a9a76598647654725471547492a06290a160a185a682a6)) = box36647_9_gram96_run24 := by decide +kernel

private def box36647_9_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram96_run24.bind (run row36647Orientation.signs 8 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254715470838273807374929072a0629842874270a160a1a751327080a9a765765472547154708382737492a062874290a170a160a1a75182a980a9a76598647654))).map Grid.toRows)
private def box36647_9_gram96_run32 : Option (Grid 11) := box36647_9_gram96_run32Rows.map Grid.ofRows
private theorem box36647_9_gram96_run32_eq : (box36647_9_gram96_run24.bind (run row36647Orientation.signs 8 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254715470838273807374929072a0629842874270a160a1a751327080a9a765765472547154708382737492a062874290a170a160a1a75182a980a9a76598647654)) = box36647_9_gram96_run32 := by decide +kernel

private def box36647_9_gram96_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram96_run32.bind (run row36647Orientation.signs 8 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254715470838273807374929072a0629842874270a160a1a751327080a9a765765472547154708382737492a062874290a1))).map Grid.toRows)
private def box36647_9_gram96_run40 : Option (Grid 11) := box36647_9_gram96_run40Rows.map Grid.ofRows
private theorem box36647_9_gram96_run40_eq : (box36647_9_gram96_run32.bind (run row36647Orientation.signs 8 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254715470838273807374929072a0629842874270a160a1a751327080a9a765765472547154708382737492a062874290a1)) = box36647_9_gram96_run40 := by decide +kernel

private def box36647_9_gram96_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram96_run40.bind (run row36647Orientation.signs 8 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254715470838273807374929072a0629842874270a160a1a751327080a9a7657654))).map Grid.toRows)
private def box36647_9_gram96_run48 : Option (Grid 11) := box36647_9_gram96_run48Rows.map Grid.ofRows
private theorem box36647_9_gram96_run48_eq : (box36647_9_gram96_run40.bind (run row36647Orientation.signs 8 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254715470838273807374929072a0629842874270a160a1a751327080a9a7657654)) = box36647_9_gram96_run48 := by decide +kernel

private def box36647_9_gram96_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram96_run48.bind (run row36647Orientation.signs 8 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254715470838273807374929072a0629842))).map Grid.toRows)
private def box36647_9_gram96_run56 : Option (Grid 11) := box36647_9_gram96_run56Rows.map Grid.ofRows
private theorem box36647_9_gram96_run56_eq : (box36647_9_gram96_run48.bind (run row36647Orientation.signs 8 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254715470838273807374929072a0629842)) = box36647_9_gram96_run56 := by decide +kernel

private def box36647_9_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram96_run56.bind (run row36647Orientation.signs 8 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254))).map Grid.toRows)
private def box36647_9_gram96_run64 : Option (Grid 11) := box36647_9_gram96_run64Rows.map Grid.ofRows
private theorem box36647_9_gram96_run64_eq : (box36647_9_gram96_run56.bind (run row36647Orientation.signs 8 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254)) = box36647_9_gram96_run64 := by decide +kernel

private def box36647_9_gram96_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram96_run64.bind (run row36647Orientation.signs 8 0x50a8a09880739072a062605298428742854250a1))).map Grid.toRows)
private def box36647_9_gram96_run72 : Option (Grid 11) := box36647_9_gram96_run72Rows.map Grid.ofRows
private theorem box36647_9_gram96_run72_eq : (box36647_9_gram96_run64.bind (run row36647Orientation.signs 8 0x50a8a09880739072a062605298428742854250a1)) = box36647_9_gram96_run72 := by decide +kernel

private def box36647_9_gram96_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram96_run72.bind (run row36647Orientation.signs 2 0x50a8a098))).map Grid.toRows)
private def box36647_9_gram96_run80 : Option (Grid 11) := box36647_9_gram96_run80Rows.map Grid.ofRows
private theorem box36647_9_gram96_run80_eq : (box36647_9_gram96_run72.bind (run row36647Orientation.signs 2 0x50a8a098)) = box36647_9_gram96_run80 := by decide +kernel

private theorem box36647_9_gram96_run : box36647_9_gram95_left.bind (run row36647Orientation.signs 82 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254715470838273807374929072a0629842874270a160a1a751327080a9a765765472547154708382737492a062874290a170a160a1a75182a980a9a76598647654725471547492a06290a160a185a682a681a686a4a9649254725491547492a0626052605190415021a4654265a165216595649254725491546154749242514051) = box36647_9_gram96_run80 :=
  run_from_eq row36647Orientation.signs 8 74 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254715470838273807374929072a0629842874270a160a1a751327080a9a765765472547154708382737492a062874290a170a160a1a75182a980a9a76598647654725471547492a06290a160a185a682a681a686a4a9649254725491547492a0626052605190415021a4654265a165216595649254725491546154749242514051 box36647_9_gram96_run0_eq (run_from_eq row36647Orientation.signs 8 66 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254715470838273807374929072a0629842874270a160a1a751327080a9a765765472547154708382737492a062874290a170a160a1a75182a980a9a76598647654725471547492a06290a160a185a682a681a686a4a9649254725491547492a0626052605190415021a4654265a1652165 box36647_9_gram96_run8_eq (run_from_eq row36647Orientation.signs 8 58 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254715470838273807374929072a0629842874270a160a1a751327080a9a765765472547154708382737492a062874290a170a160a1a75182a980a9a76598647654725471547492a06290a160a185a682a681a686a4a9649254725491547492a062 box36647_9_gram96_run16_eq (run_from_eq row36647Orientation.signs 8 50 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254715470838273807374929072a0629842874270a160a1a751327080a9a765765472547154708382737492a062874290a170a160a1a75182a980a9a76598647654725471547492a06290a160a185a682a6 box36647_9_gram96_run24_eq (run_from_eq row36647Orientation.signs 8 42 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254715470838273807374929072a0629842874270a160a1a751327080a9a765765472547154708382737492a062874290a170a160a1a75182a980a9a76598647654 box36647_9_gram96_run32_eq (run_from_eq row36647Orientation.signs 8 34 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254715470838273807374929072a0629842874270a160a1a751327080a9a765765472547154708382737492a062874290a1 box36647_9_gram96_run40_eq (run_from_eq row36647Orientation.signs 8 26 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254715470838273807374929072a0629842874270a160a1a751327080a9a7657654 box36647_9_gram96_run48_eq (run_from_eq row36647Orientation.signs 8 18 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254715470838273807374929072a0629842 box36647_9_gram96_run56_eq (run_from_eq row36647Orientation.signs 8 10 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254 box36647_9_gram96_run64_eq (run_from_eq row36647Orientation.signs 8 2 0x50a8a09880739072a062605298428742854250a1 box36647_9_gram96_run72_eq (box36647_9_gram96_run80_eq))))))))))

def box36647_9_gram96 : Tree 11 := .close 82 0x50a8a09880739072a062605298428742854250a180417041504181a080a940a8a0987254715470838273807374929072a0629842874270a160a1a751327080a9a765765472547154708382737492a062874290a170a160a1a75182a980a9a76598647654725471547492a06290a160a185a682a681a686a4a9649254725491547492a0626052605190415021a4654265a165216595649254725491546154749242514051
private theorem box36647_9_gram96_checked : box36647_9_gram96.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram95_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram96_run (by decide +kernel)

private def box36647_9_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram95_right.bind (run row36647Orientation.signs 8 0x8073874280417041712040a87154708380737492a062874270a160a1a75182a980a9a7657654725471547492a062984290a160a182a681a686a4a964925472549154a062605290415021a4654265a1652165956491546154749242514051))).map Grid.toRows)
private def box36647_9_gram97_run0 : Option (Grid 11) := box36647_9_gram97_run0Rows.map Grid.ofRows
private theorem box36647_9_gram97_run0_eq : (box36647_9_gram95_right.bind (run row36647Orientation.signs 8 0x8073874280417041712040a87154708380737492a062874270a160a1a75182a980a9a7657654725471547492a062984290a160a182a681a686a4a964925472549154a062605290415021a4654265a1652165956491546154749242514051)) = box36647_9_gram97_run0 := by decide +kernel

private def box36647_9_gram97_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram97_run0.bind (run row36647Orientation.signs 8 0x8073874280417041712040a87154708380737492a062874270a160a1a75182a980a9a7657654725471547492a062984290a160a182a681a686a4a964925472549154a062605290415021a4654265))).map Grid.toRows)
private def box36647_9_gram97_run8 : Option (Grid 11) := box36647_9_gram97_run8Rows.map Grid.ofRows
private theorem box36647_9_gram97_run8_eq : (box36647_9_gram97_run0.bind (run row36647Orientation.signs 8 0x8073874280417041712040a87154708380737492a062874270a160a1a75182a980a9a7657654725471547492a062984290a160a182a681a686a4a964925472549154a062605290415021a4654265)) = box36647_9_gram97_run8 := by decide +kernel

private def box36647_9_gram97_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram97_run8.bind (run row36647Orientation.signs 8 0x8073874280417041712040a87154708380737492a062874270a160a1a75182a980a9a7657654725471547492a062984290a160a182a681a686a4a9649254))).map Grid.toRows)
private def box36647_9_gram97_run16 : Option (Grid 11) := box36647_9_gram97_run16Rows.map Grid.ofRows
private theorem box36647_9_gram97_run16_eq : (box36647_9_gram97_run8.bind (run row36647Orientation.signs 8 0x8073874280417041712040a87154708380737492a062874270a160a1a75182a980a9a7657654725471547492a062984290a160a182a681a686a4a9649254)) = box36647_9_gram97_run16 := by decide +kernel

private def box36647_9_gram97_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram97_run16.bind (run row36647Orientation.signs 8 0x8073874280417041712040a87154708380737492a062874270a160a1a75182a980a9a7657654725471547492a062))).map Grid.toRows)
private def box36647_9_gram97_run24 : Option (Grid 11) := box36647_9_gram97_run24Rows.map Grid.ofRows
private theorem box36647_9_gram97_run24_eq : (box36647_9_gram97_run16.bind (run row36647Orientation.signs 8 0x8073874280417041712040a87154708380737492a062874270a160a1a75182a980a9a7657654725471547492a062)) = box36647_9_gram97_run24 := by decide +kernel

private def box36647_9_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram97_run24.bind (run row36647Orientation.signs 8 0x8073874280417041712040a87154708380737492a062874270a160a1a751))).map Grid.toRows)
private def box36647_9_gram97_run32 : Option (Grid 11) := box36647_9_gram97_run32Rows.map Grid.ofRows
private theorem box36647_9_gram97_run32_eq : (box36647_9_gram97_run24.bind (run row36647Orientation.signs 8 0x8073874280417041712040a87154708380737492a062874270a160a1a751)) = box36647_9_gram97_run32 := by decide +kernel

private def box36647_9_gram97_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram97_run32.bind (run row36647Orientation.signs 7 0x8073874280417041712040a87154))).map Grid.toRows)
private def box36647_9_gram97_run40 : Option (Grid 11) := box36647_9_gram97_run40Rows.map Grid.ofRows
private theorem box36647_9_gram97_run40_eq : (box36647_9_gram97_run32.bind (run row36647Orientation.signs 7 0x8073874280417041712040a87154)) = box36647_9_gram97_run40 := by decide +kernel

private theorem box36647_9_gram97_run : box36647_9_gram95_right.bind (run row36647Orientation.signs 47 0x8073874280417041712040a87154708380737492a062874270a160a1a75182a980a9a7657654725471547492a062984290a160a182a681a686a4a964925472549154a062605290415021a4654265a1652165956491546154749242514051) = box36647_9_gram97_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x8073874280417041712040a87154708380737492a062874270a160a1a75182a980a9a7657654725471547492a062984290a160a182a681a686a4a964925472549154a062605290415021a4654265a1652165956491546154749242514051 box36647_9_gram97_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x8073874280417041712040a87154708380737492a062874270a160a1a75182a980a9a7657654725471547492a062984290a160a182a681a686a4a964925472549154a062605290415021a4654265 box36647_9_gram97_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x8073874280417041712040a87154708380737492a062874270a160a1a75182a980a9a7657654725471547492a062984290a160a182a681a686a4a9649254 box36647_9_gram97_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x8073874280417041712040a87154708380737492a062874270a160a1a75182a980a9a7657654725471547492a062 box36647_9_gram97_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x8073874280417041712040a87154708380737492a062874270a160a1a751 box36647_9_gram97_run32_eq (box36647_9_gram97_run40_eq)))))

def box36647_9_gram97 : Tree 11 := .close 47 0x8073874280417041712040a87154708380737492a062874270a160a1a75182a980a9a7657654725471547492a062984290a160a182a681a686a4a964925472549154a062605290415021a4654265a1652165956491546154749242514051
private theorem box36647_9_gram97_checked : box36647_9_gram97.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram95_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram97_run (by decide +kernel)

def box36647_9_gram95 : Tree 11 := .split 8 0x92a6a964986450217495a46586949564 4 5 (60200535394214) box36647_9_gram96 box36647_9_gram97
private theorem box36647_9_gram95_checked : box36647_9_gram95.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram94_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram95_run box36647_9_gram95_left_eq box36647_9_gram95_right_eq box36647_9_gram96_checked box36647_9_gram97_checked

private def box36647_9_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram94_right.bind (run row36647Orientation.signs 8 0x705470838073879274928092984290a1546142514051502182a982a6a165216598a4a96492649164925491546154a06290626052a461546164515021a465426595646154))).map Grid.toRows)
private def box36647_9_gram98_run0 : Option (Grid 11) := box36647_9_gram98_run0Rows.map Grid.ofRows
private theorem box36647_9_gram98_run0_eq : (box36647_9_gram94_right.bind (run row36647Orientation.signs 8 0x705470838073879274928092984290a1546142514051502182a982a6a165216598a4a96492649164925491546154a06290626052a461546164515021a465426595646154)) = box36647_9_gram98_run0 := by decide +kernel

private def box36647_9_gram98_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram98_run0.bind (run row36647Orientation.signs 8 0x705470838073879274928092984290a1546142514051502182a982a6a165216598a4a96492649164925491546154a06290626052))).map Grid.toRows)
private def box36647_9_gram98_run8 : Option (Grid 11) := box36647_9_gram98_run8Rows.map Grid.ofRows
private theorem box36647_9_gram98_run8_eq : (box36647_9_gram98_run0.bind (run row36647Orientation.signs 8 0x705470838073879274928092984290a1546142514051502182a982a6a165216598a4a96492649164925491546154a06290626052)) = box36647_9_gram98_run8 := by decide +kernel

private def box36647_9_gram98_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram98_run8.bind (run row36647Orientation.signs 8 0x705470838073879274928092984290a1546142514051502182a982a6a165216598a4a964))).map Grid.toRows)
private def box36647_9_gram98_run16 : Option (Grid 11) := box36647_9_gram98_run16Rows.map Grid.ofRows
private theorem box36647_9_gram98_run16_eq : (box36647_9_gram98_run8.bind (run row36647Orientation.signs 8 0x705470838073879274928092984290a1546142514051502182a982a6a165216598a4a964)) = box36647_9_gram98_run16 := by decide +kernel

private def box36647_9_gram98_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram98_run16.bind (run row36647Orientation.signs 8 0x705470838073879274928092984290a154614251))).map Grid.toRows)
private def box36647_9_gram98_run24 : Option (Grid 11) := box36647_9_gram98_run24Rows.map Grid.ofRows
private theorem box36647_9_gram98_run24_eq : (box36647_9_gram98_run16.bind (run row36647Orientation.signs 8 0x705470838073879274928092984290a154614251)) = box36647_9_gram98_run24 := by decide +kernel

private def box36647_9_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram98_run24.bind (run row36647Orientation.signs 2 0x70547083))).map Grid.toRows)
private def box36647_9_gram98_run32 : Option (Grid 11) := box36647_9_gram98_run32Rows.map Grid.ofRows
private theorem box36647_9_gram98_run32_eq : (box36647_9_gram98_run24.bind (run row36647Orientation.signs 2 0x70547083)) = box36647_9_gram98_run32 := by decide +kernel

private theorem box36647_9_gram98_run : box36647_9_gram94_right.bind (run row36647Orientation.signs 34 0x705470838073879274928092984290a1546142514051502182a982a6a165216598a4a96492649164925491546154a06290626052a461546164515021a465426595646154) = box36647_9_gram98_run32 :=
  run_from_eq row36647Orientation.signs 8 26 0x705470838073879274928092984290a1546142514051502182a982a6a165216598a4a96492649164925491546154a06290626052a461546164515021a465426595646154 box36647_9_gram98_run0_eq (run_from_eq row36647Orientation.signs 8 18 0x705470838073879274928092984290a1546142514051502182a982a6a165216598a4a96492649164925491546154a06290626052 box36647_9_gram98_run8_eq (run_from_eq row36647Orientation.signs 8 10 0x705470838073879274928092984290a1546142514051502182a982a6a165216598a4a964 box36647_9_gram98_run16_eq (run_from_eq row36647Orientation.signs 8 2 0x705470838073879274928092984290a154614251 box36647_9_gram98_run24_eq (box36647_9_gram98_run32_eq))))

def box36647_9_gram98 : Tree 11 := .close 34 0x705470838073879274928092984290a1546142514051502182a982a6a165216598a4a96492649164925491546154a06290626052a461546164515021a465426595646154
private theorem box36647_9_gram98_checked : box36647_9_gram98.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram94_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram98_run (by decide +kernel)

def box36647_9_gram94 : Tree 11 := .split 19 0x32103120321031203210312032103120321031204265a45242512165615421a66194915465a2 4 6 (-173368048372835) box36647_9_gram95 box36647_9_gram98
private theorem box36647_9_gram94_checked : box36647_9_gram94.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram93_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram94_run box36647_9_gram94_left_eq box36647_9_gram94_right_eq box36647_9_gram95_checked box36647_9_gram98_checked

private def box36647_9_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram93_right.bind (run row36647Orientation.signs 8 0x9062a45260525021426521656451425121a5a165615421a661949154))).map Grid.toRows)
private def box36647_9_gram99_run0 : Option (Grid 11) := box36647_9_gram99_run0Rows.map Grid.ofRows
private theorem box36647_9_gram99_run0_eq : (box36647_9_gram93_right.bind (run row36647Orientation.signs 8 0x9062a45260525021426521656451425121a5a165615421a661949154)) = box36647_9_gram99_run0 := by decide +kernel

private def box36647_9_gram99_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram99_run0.bind (run row36647Orientation.signs 6 0x9062a4526052502142652165))).map Grid.toRows)
private def box36647_9_gram99_run8 : Option (Grid 11) := box36647_9_gram99_run8Rows.map Grid.ofRows
private theorem box36647_9_gram99_run8_eq : (box36647_9_gram99_run0.bind (run row36647Orientation.signs 6 0x9062a4526052502142652165)) = box36647_9_gram99_run8 := by decide +kernel

private theorem box36647_9_gram99_run : box36647_9_gram93_right.bind (run row36647Orientation.signs 14 0x9062a45260525021426521656451425121a5a165615421a661949154) = box36647_9_gram99_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x9062a45260525021426521656451425121a5a165615421a661949154 box36647_9_gram99_run0_eq (box36647_9_gram99_run8_eq)

private def box36647_9_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram99_run8 0 0 4 6 (-181145978419130) false).map Grid.toRows)
private def box36647_9_gram99_left : Option (Grid 11) := box36647_9_gram99_leftRows.map Grid.ofRows
private theorem box36647_9_gram99_left_eq : splitChild? row36647Orientation.signs box36647_9_gram99_run8 0 0 4 6 (-181145978419130) false = box36647_9_gram99_left := by decide +kernel

private def box36647_9_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram99_run8 0 0 4 6 (-181145978419130) true).map Grid.toRows)
private def box36647_9_gram99_right : Option (Grid 11) := box36647_9_gram99_rightRows.map Grid.ofRows
private theorem box36647_9_gram99_right_eq : splitChild? row36647Orientation.signs box36647_9_gram99_run8 0 0 4 6 (-181145978419130) true = box36647_9_gram99_right := by decide +kernel

private def box36647_9_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram99_left.bind (run row36647Orientation.signs 8 0x9864a06292a682a686a4a9649154605250a150217495a465a1652165869495646154a062))).map Grid.toRows)
private def box36647_9_gram100_run0 : Option (Grid 11) := box36647_9_gram100_run0Rows.map Grid.ofRows
private theorem box36647_9_gram100_run0_eq : (box36647_9_gram99_left.bind (run row36647Orientation.signs 8 0x9864a06292a682a686a4a9649154605250a150217495a465a1652165869495646154a062)) = box36647_9_gram100_run0 := by decide +kernel

private def box36647_9_gram100_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram100_run0.bind (run row36647Orientation.signs 8 0x9864a06292a682a686a4a9649154605250a15021))).map Grid.toRows)
private def box36647_9_gram100_run8 : Option (Grid 11) := box36647_9_gram100_run8Rows.map Grid.ofRows
private theorem box36647_9_gram100_run8_eq : (box36647_9_gram100_run0.bind (run row36647Orientation.signs 8 0x9864a06292a682a686a4a9649154605250a15021)) = box36647_9_gram100_run8 := by decide +kernel

private def box36647_9_gram100_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram100_run8.bind (run row36647Orientation.signs 2 0x9864a062))).map Grid.toRows)
private def box36647_9_gram100_run16 : Option (Grid 11) := box36647_9_gram100_run16Rows.map Grid.ofRows
private theorem box36647_9_gram100_run16_eq : (box36647_9_gram100_run8.bind (run row36647Orientation.signs 2 0x9864a062)) = box36647_9_gram100_run16 := by decide +kernel

private theorem box36647_9_gram100_run : box36647_9_gram99_left.bind (run row36647Orientation.signs 18 0x9864a06292a682a686a4a9649154605250a150217495a465a1652165869495646154a062) = box36647_9_gram100_run16 :=
  run_from_eq row36647Orientation.signs 8 10 0x9864a06292a682a686a4a9649154605250a150217495a465a1652165869495646154a062 box36647_9_gram100_run0_eq (run_from_eq row36647Orientation.signs 8 2 0x9864a06292a682a686a4a9649154605250a15021 box36647_9_gram100_run8_eq (box36647_9_gram100_run16_eq))

private def box36647_9_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram100_run16 0 0 4 5 (85348871611685) false).map Grid.toRows)
private def box36647_9_gram100_left : Option (Grid 11) := box36647_9_gram100_leftRows.map Grid.ofRows
private theorem box36647_9_gram100_left_eq : splitChild? row36647Orientation.signs box36647_9_gram100_run16 0 0 4 5 (85348871611685) false = box36647_9_gram100_left := by decide +kernel

private def box36647_9_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram100_run16 0 0 4 5 (85348871611685) true).map Grid.toRows)
private def box36647_9_gram100_right : Option (Grid 11) := box36647_9_gram100_rightRows.map Grid.ofRows
private theorem box36647_9_gram100_right_eq : splitChild? row36647Orientation.signs box36647_9_gram100_run16 0 0 4 5 (85348871611685) true = box36647_9_gram100_right := by decide +kernel

private def box36647_9_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram100_left.bind (run row36647Orientation.signs 8 0xa081a05180415041814080a990a840a881a686a4a9648073a06260529842874290a160a17021502182a980a9a4654265a1652165a9649154715461547492a062a45290a160a142514051))).map Grid.toRows)
private def box36647_9_gram101_run0 : Option (Grid 11) := box36647_9_gram101_run0Rows.map Grid.ofRows
private theorem box36647_9_gram101_run0_eq : (box36647_9_gram100_left.bind (run row36647Orientation.signs 8 0xa081a05180415041814080a990a840a881a686a4a9648073a06260529842874290a160a17021502182a980a9a4654265a1652165a9649154715461547492a062a45290a160a142514051)) = box36647_9_gram101_run0 := by decide +kernel

private def box36647_9_gram101_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram101_run0.bind (run row36647Orientation.signs 8 0xa081a05180415041814080a990a840a881a686a4a9648073a06260529842874290a160a17021502182a980a9a4654265a1652165a96491547154))).map Grid.toRows)
private def box36647_9_gram101_run8 : Option (Grid 11) := box36647_9_gram101_run8Rows.map Grid.ofRows
private theorem box36647_9_gram101_run8_eq : (box36647_9_gram101_run0.bind (run row36647Orientation.signs 8 0xa081a05180415041814080a990a840a881a686a4a9648073a06260529842874290a160a17021502182a980a9a4654265a1652165a96491547154)) = box36647_9_gram101_run8 := by decide +kernel

private def box36647_9_gram101_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram101_run8.bind (run row36647Orientation.signs 8 0xa081a05180415041814080a990a840a881a686a4a9648073a06260529842874290a160a17021502182a9))).map Grid.toRows)
private def box36647_9_gram101_run16 : Option (Grid 11) := box36647_9_gram101_run16Rows.map Grid.ofRows
private theorem box36647_9_gram101_run16_eq : (box36647_9_gram101_run8.bind (run row36647Orientation.signs 8 0xa081a05180415041814080a990a840a881a686a4a9648073a06260529842874290a160a17021502182a9)) = box36647_9_gram101_run16 := by decide +kernel

private def box36647_9_gram101_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram101_run16.bind (run row36647Orientation.signs 8 0xa081a05180415041814080a990a840a881a686a4a9648073a062))).map Grid.toRows)
private def box36647_9_gram101_run24 : Option (Grid 11) := box36647_9_gram101_run24Rows.map Grid.ofRows
private theorem box36647_9_gram101_run24_eq : (box36647_9_gram101_run16.bind (run row36647Orientation.signs 8 0xa081a05180415041814080a990a840a881a686a4a9648073a062)) = box36647_9_gram101_run24 := by decide +kernel

private def box36647_9_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram101_run24.bind (run row36647Orientation.signs 5 0xa081a051804150418140))).map Grid.toRows)
private def box36647_9_gram101_run32 : Option (Grid 11) := box36647_9_gram101_run32Rows.map Grid.ofRows
private theorem box36647_9_gram101_run32_eq : (box36647_9_gram101_run24.bind (run row36647Orientation.signs 5 0xa081a051804150418140)) = box36647_9_gram101_run32 := by decide +kernel

private theorem box36647_9_gram101_run : box36647_9_gram100_left.bind (run row36647Orientation.signs 37 0xa081a05180415041814080a990a840a881a686a4a9648073a06260529842874290a160a17021502182a980a9a4654265a1652165a9649154715461547492a062a45290a160a142514051) = box36647_9_gram101_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0xa081a05180415041814080a990a840a881a686a4a9648073a06260529842874290a160a17021502182a980a9a4654265a1652165a9649154715461547492a062a45290a160a142514051 box36647_9_gram101_run0_eq (run_from_eq row36647Orientation.signs 8 21 0xa081a05180415041814080a990a840a881a686a4a9648073a06260529842874290a160a17021502182a980a9a4654265a1652165a96491547154 box36647_9_gram101_run8_eq (run_from_eq row36647Orientation.signs 8 13 0xa081a05180415041814080a990a840a881a686a4a9648073a06260529842874290a160a17021502182a9 box36647_9_gram101_run16_eq (run_from_eq row36647Orientation.signs 8 5 0xa081a05180415041814080a990a840a881a686a4a9648073a062 box36647_9_gram101_run24_eq (box36647_9_gram101_run32_eq))))

def box36647_9_gram101 : Tree 11 := .close 37 0xa081a05180415041814080a990a840a881a686a4a9648073a06260529842874290a160a17021502182a980a9a4654265a1652165a9649154715461547492a062a45290a160a142514051
private theorem box36647_9_gram101_checked : box36647_9_gram101.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram100_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram101_run (by decide +kernel)

private def box36647_9_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram100_right.bind (run row36647Orientation.signs 8 0x814080a990a840a88073a062605298428742605140517021502182a980a981a6a46542652165715461547492504290a142514051))).map Grid.toRows)
private def box36647_9_gram102_run0 : Option (Grid 11) := box36647_9_gram102_run0Rows.map Grid.ofRows
private theorem box36647_9_gram102_run0_eq : (box36647_9_gram100_right.bind (run row36647Orientation.signs 8 0x814080a990a840a88073a062605298428742605140517021502182a980a981a6a46542652165715461547492504290a142514051)) = box36647_9_gram102_run0 := by decide +kernel

private def box36647_9_gram102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram102_run0.bind (run row36647Orientation.signs 8 0x814080a990a840a88073a062605298428742605140517021502182a980a981a6a4654265))).map Grid.toRows)
private def box36647_9_gram102_run8 : Option (Grid 11) := box36647_9_gram102_run8Rows.map Grid.ofRows
private theorem box36647_9_gram102_run8_eq : (box36647_9_gram102_run0.bind (run row36647Orientation.signs 8 0x814080a990a840a88073a062605298428742605140517021502182a980a981a6a4654265)) = box36647_9_gram102_run8 := by decide +kernel

private def box36647_9_gram102_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram102_run8.bind (run row36647Orientation.signs 8 0x814080a990a840a88073a0626052984287426051))).map Grid.toRows)
private def box36647_9_gram102_run16 : Option (Grid 11) := box36647_9_gram102_run16Rows.map Grid.ofRows
private theorem box36647_9_gram102_run16_eq : (box36647_9_gram102_run8.bind (run row36647Orientation.signs 8 0x814080a990a840a88073a0626052984287426051)) = box36647_9_gram102_run16 := by decide +kernel

private def box36647_9_gram102_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram102_run16.bind (run row36647Orientation.signs 2 0x814080a9))).map Grid.toRows)
private def box36647_9_gram102_run24 : Option (Grid 11) := box36647_9_gram102_run24Rows.map Grid.ofRows
private theorem box36647_9_gram102_run24_eq : (box36647_9_gram102_run16.bind (run row36647Orientation.signs 2 0x814080a9)) = box36647_9_gram102_run24 := by decide +kernel

private theorem box36647_9_gram102_run : box36647_9_gram100_right.bind (run row36647Orientation.signs 26 0x814080a990a840a88073a062605298428742605140517021502182a980a981a6a46542652165715461547492504290a142514051) = box36647_9_gram102_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x814080a990a840a88073a062605298428742605140517021502182a980a981a6a46542652165715461547492504290a142514051 box36647_9_gram102_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x814080a990a840a88073a062605298428742605140517021502182a980a981a6a4654265 box36647_9_gram102_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x814080a990a840a88073a0626052984287426051 box36647_9_gram102_run16_eq (box36647_9_gram102_run24_eq)))

def box36647_9_gram102 : Tree 11 := .close 26 0x814080a990a840a88073a062605298428742605140517021502182a980a981a6a46542652165715461547492504290a142514051
private theorem box36647_9_gram102_checked : box36647_9_gram102.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram100_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram102_run (by decide +kernel)

def box36647_9_gram100 : Tree 11 := .split 18 0x9864a06292a682a686a4a9649154605250a150217495a465a1652165869495646154a062 4 5 (85348871611685) box36647_9_gram101 box36647_9_gram102
private theorem box36647_9_gram100_checked : box36647_9_gram100.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram99_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram100_run box36647_9_gram100_left_eq box36647_9_gram100_right_eq box36647_9_gram101_checked box36647_9_gram102_checked

private def box36647_9_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram99_right.bind (run row36647Orientation.signs 1 0x6541))).map Grid.toRows)
private def box36647_9_gram103_run0 : Option (Grid 11) := box36647_9_gram103_run0Rows.map Grid.ofRows
private theorem box36647_9_gram103_run0_eq : (box36647_9_gram99_right.bind (run row36647Orientation.signs 1 0x6541)) = box36647_9_gram103_run0 := by decide +kernel

private theorem box36647_9_gram103_run : box36647_9_gram99_right.bind (run row36647Orientation.signs 1 0x6541) = box36647_9_gram103_run0 :=
  box36647_9_gram103_run0_eq

def box36647_9_gram103 : Tree 11 := .close 1 0x6541
private theorem box36647_9_gram103_checked : box36647_9_gram103.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram99_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram103_run (by decide +kernel)

def box36647_9_gram99 : Tree 11 := .split 14 0x9062a45260525021426521656451425121a5a165615421a661949154 4 6 (-181145978419130) box36647_9_gram100 box36647_9_gram103
private theorem box36647_9_gram99_checked : box36647_9_gram99.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram93_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram99_run box36647_9_gram99_left_eq box36647_9_gram99_right_eq box36647_9_gram100_checked box36647_9_gram103_checked

def box36647_9_gram93 : Tree 11 := .split 15 0xa26565a2a26565a2a26565a2a26565a2a26565a2a26565a261a5a2659564 4 5 (72774703502950) box36647_9_gram94 box36647_9_gram99
theorem box36647_9_gram93_checked : box36647_9_gram93.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram92_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram93_run box36647_9_gram93_left_eq box36647_9_gram93_right_eq box36647_9_gram94_checked box36647_9_gram99_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
