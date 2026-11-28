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
private theorem box36647_9_gram393_run : box36647_9_gram357_right.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram357_right :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram357_right

private def box36647_9_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram357_right 0 0 4 6 (-173368048372835) false).map Grid.toRows)
private def box36647_9_gram393_left : Option (Grid 11) := box36647_9_gram393_leftRows.map Grid.ofRows
private theorem box36647_9_gram393_left_eq : splitChild? row36647Orientation.signs box36647_9_gram357_right 0 0 4 6 (-173368048372835) false = box36647_9_gram393_left := by decide +kernel

private def box36647_9_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram357_right 0 0 4 6 (-173368048372835) true).map Grid.toRows)
private def box36647_9_gram393_right : Option (Grid 11) := box36647_9_gram393_rightRows.map Grid.ofRows
private theorem box36647_9_gram393_right_eq : splitChild? row36647Orientation.signs box36647_9_gram357_right 0 0 4 6 (-173368048372835) true = box36647_9_gram393_right := by decide +kernel

private def box36647_9_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram393_left.bind (run row36647Orientation.signs 5 0xa96482a6a49686949864))).map Grid.toRows)
private def box36647_9_gram394_run0 : Option (Grid 11) := box36647_9_gram394_run0Rows.map Grid.ofRows
private theorem box36647_9_gram394_run0_eq : (box36647_9_gram393_left.bind (run row36647Orientation.signs 5 0xa96482a6a49686949864)) = box36647_9_gram394_run0 := by decide +kernel

private theorem box36647_9_gram394_run : box36647_9_gram393_left.bind (run row36647Orientation.signs 5 0xa96482a6a49686949864) = box36647_9_gram394_run0 :=
  box36647_9_gram394_run0_eq

private def box36647_9_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram394_run0 0 0 4 5 (35052199176743) false).map Grid.toRows)
private def box36647_9_gram394_left : Option (Grid 11) := box36647_9_gram394_leftRows.map Grid.ofRows
private theorem box36647_9_gram394_left_eq : splitChild? row36647Orientation.signs box36647_9_gram394_run0 0 0 4 5 (35052199176743) false = box36647_9_gram394_left := by decide +kernel

private def box36647_9_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram394_run0 0 0 4 5 (35052199176743) true).map Grid.toRows)
private def box36647_9_gram394_right : Option (Grid 11) := box36647_9_gram394_rightRows.map Grid.ofRows
private theorem box36647_9_gram394_right_eq : splitChild? row36647Orientation.signs box36647_9_gram394_run0 0 0 4 5 (35052199176743) true = box36647_9_gram394_right := by decide +kernel

private def box36647_9_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram394_left.bind (run row36647Orientation.signs 1 0x4051))).map Grid.toRows)
private def box36647_9_gram395_run0 : Option (Grid 11) := box36647_9_gram395_run0Rows.map Grid.ofRows
private theorem box36647_9_gram395_run0_eq : (box36647_9_gram394_left.bind (run row36647Orientation.signs 1 0x4051)) = box36647_9_gram395_run0 := by decide +kernel

private theorem box36647_9_gram395_run : box36647_9_gram394_left.bind (run row36647Orientation.signs 1 0x4051) = box36647_9_gram395_run0 :=
  box36647_9_gram395_run0_eq

private def box36647_9_gram395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram395_run0 0 0 5 6 (160793880264098) false).map Grid.toRows)
private def box36647_9_gram395_left : Option (Grid 11) := box36647_9_gram395_leftRows.map Grid.ofRows
private theorem box36647_9_gram395_left_eq : splitChild? row36647Orientation.signs box36647_9_gram395_run0 0 0 5 6 (160793880264098) false = box36647_9_gram395_left := by decide +kernel

private def box36647_9_gram395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram395_run0 0 0 5 6 (160793880264098) true).map Grid.toRows)
private def box36647_9_gram395_right : Option (Grid 11) := box36647_9_gram395_rightRows.map Grid.ofRows
private theorem box36647_9_gram395_right_eq : splitChild? row36647Orientation.signs box36647_9_gram395_run0 0 0 5 6 (160793880264098) true = box36647_9_gram395_right := by decide +kernel

private def box36647_9_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram395_left.bind (run row36647Orientation.signs 4 0x42a521a5a465a265))).map Grid.toRows)
private def box36647_9_gram396_run0 : Option (Grid 11) := box36647_9_gram396_run0Rows.map Grid.ofRows
private theorem box36647_9_gram396_run0_eq : (box36647_9_gram395_left.bind (run row36647Orientation.signs 4 0x42a521a5a465a265)) = box36647_9_gram396_run0 := by decide +kernel

private theorem box36647_9_gram396_run : box36647_9_gram395_left.bind (run row36647Orientation.signs 4 0x42a521a5a465a265) = box36647_9_gram396_run0 :=
  box36647_9_gram396_run0_eq

private def box36647_9_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram396_run0 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram396_left : Option (Grid 11) := box36647_9_gram396_leftRows.map Grid.ofRows
private theorem box36647_9_gram396_left_eq : splitChild? row36647Orientation.signs box36647_9_gram396_run0 0 0 4 6 (-185942216481570) false = box36647_9_gram396_left := by decide +kernel

private def box36647_9_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram396_run0 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram396_right : Option (Grid 11) := box36647_9_gram396_rightRows.map Grid.ofRows
private theorem box36647_9_gram396_right_eq : splitChild? row36647Orientation.signs box36647_9_gram396_run0 0 0 4 6 (-185942216481570) true = box36647_9_gram396_right := by decide +kernel

private def box36647_9_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram396_left.bind (run row36647Orientation.signs 8 0x81a985a6865461524051312085a6429686549254215450626052a961506185a6429692545062615260522154867282a9429698549254a96185a6429621659254867261525061425182a921a66194a9649854915485a6a465869495646154))).map Grid.toRows)
private def box36647_9_gram397_run0 : Option (Grid 11) := box36647_9_gram397_run0Rows.map Grid.ofRows
private theorem box36647_9_gram397_run0_eq : (box36647_9_gram396_left.bind (run row36647Orientation.signs 8 0x81a985a6865461524051312085a6429686549254215450626052a961506185a6429692545062615260522154867282a9429698549254a96185a6429621659254867261525061425182a921a66194a9649854915485a6a465869495646154)) = box36647_9_gram397_run0 := by decide +kernel

private def box36647_9_gram397_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram397_run0.bind (run row36647Orientation.signs 8 0x81a985a6865461524051312085a6429686549254215450626052a961506185a6429692545062615260522154867282a9429698549254a96185a6429621659254867261525061425182a921a66194))).map Grid.toRows)
private def box36647_9_gram397_run8 : Option (Grid 11) := box36647_9_gram397_run8Rows.map Grid.ofRows
private theorem box36647_9_gram397_run8_eq : (box36647_9_gram397_run0.bind (run row36647Orientation.signs 8 0x81a985a6865461524051312085a6429686549254215450626052a961506185a6429692545062615260522154867282a9429698549254a96185a6429621659254867261525061425182a921a66194)) = box36647_9_gram397_run8 := by decide +kernel

private def box36647_9_gram397_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram397_run8.bind (run row36647Orientation.signs 8 0x81a985a6865461524051312085a6429686549254215450626052a961506185a6429692545062615260522154867282a9429698549254a96185a642962165))).map Grid.toRows)
private def box36647_9_gram397_run16 : Option (Grid 11) := box36647_9_gram397_run16Rows.map Grid.ofRows
private theorem box36647_9_gram397_run16_eq : (box36647_9_gram397_run8.bind (run row36647Orientation.signs 8 0x81a985a6865461524051312085a6429686549254215450626052a961506185a6429692545062615260522154867282a9429698549254a96185a642962165)) = box36647_9_gram397_run16 := by decide +kernel

private def box36647_9_gram397_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram397_run16.bind (run row36647Orientation.signs 8 0x81a985a6865461524051312085a6429686549254215450626052a961506185a64296925450626152605221548672))).map Grid.toRows)
private def box36647_9_gram397_run24 : Option (Grid 11) := box36647_9_gram397_run24Rows.map Grid.ofRows
private theorem box36647_9_gram397_run24_eq : (box36647_9_gram397_run16.bind (run row36647Orientation.signs 8 0x81a985a6865461524051312085a6429686549254215450626052a961506185a64296925450626152605221548672)) = box36647_9_gram397_run24 := by decide +kernel

private def box36647_9_gram397_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram397_run24.bind (run row36647Orientation.signs 8 0x81a985a6865461524051312085a6429686549254215450626052a9615061))).map Grid.toRows)
private def box36647_9_gram397_run32 : Option (Grid 11) := box36647_9_gram397_run32Rows.map Grid.ofRows
private theorem box36647_9_gram397_run32_eq : (box36647_9_gram397_run24.bind (run row36647Orientation.signs 8 0x81a985a6865461524051312085a6429686549254215450626052a9615061)) = box36647_9_gram397_run32 := by decide +kernel

private def box36647_9_gram397_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram397_run32.bind (run row36647Orientation.signs 7 0x81a985a6865461524051312085a6))).map Grid.toRows)
private def box36647_9_gram397_run40 : Option (Grid 11) := box36647_9_gram397_run40Rows.map Grid.ofRows
private theorem box36647_9_gram397_run40_eq : (box36647_9_gram397_run32.bind (run row36647Orientation.signs 7 0x81a985a6865461524051312085a6)) = box36647_9_gram397_run40 := by decide +kernel

private theorem box36647_9_gram397_run : box36647_9_gram396_left.bind (run row36647Orientation.signs 47 0x81a985a6865461524051312085a6429686549254215450626052a961506185a6429692545062615260522154867282a9429698549254a96185a6429621659254867261525061425182a921a66194a9649854915485a6a465869495646154) = box36647_9_gram397_run40 :=
  run_from_eq row36647Orientation.signs 8 39 0x81a985a6865461524051312085a6429686549254215450626052a961506185a6429692545062615260522154867282a9429698549254a96185a6429621659254867261525061425182a921a66194a9649854915485a6a465869495646154 box36647_9_gram397_run0_eq (run_from_eq row36647Orientation.signs 8 31 0x81a985a6865461524051312085a6429686549254215450626052a961506185a6429692545062615260522154867282a9429698549254a96185a6429621659254867261525061425182a921a66194 box36647_9_gram397_run8_eq (run_from_eq row36647Orientation.signs 8 23 0x81a985a6865461524051312085a6429686549254215450626052a961506185a6429692545062615260522154867282a9429698549254a96185a642962165 box36647_9_gram397_run16_eq (run_from_eq row36647Orientation.signs 8 15 0x81a985a6865461524051312085a6429686549254215450626052a961506185a64296925450626152605221548672 box36647_9_gram397_run24_eq (run_from_eq row36647Orientation.signs 8 7 0x81a985a6865461524051312085a6429686549254215450626052a9615061 box36647_9_gram397_run32_eq (box36647_9_gram397_run40_eq)))))

private def box36647_9_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram397_run40 0 0 4 5 (28765115122375) false).map Grid.toRows)
private def box36647_9_gram397_left : Option (Grid 11) := box36647_9_gram397_leftRows.map Grid.ofRows
private theorem box36647_9_gram397_left_eq : splitChild? row36647Orientation.signs box36647_9_gram397_run40 0 0 4 5 (28765115122375) false = box36647_9_gram397_left := by decide +kernel

private def box36647_9_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram397_run40 0 0 4 5 (28765115122375) true).map Grid.toRows)
private def box36647_9_gram397_right : Option (Grid 11) := box36647_9_gram397_rightRows.map Grid.ofRows
private theorem box36647_9_gram397_right_eq : splitChild? row36647Orientation.signs box36647_9_gram397_run40 0 0 4 5 (28765115122375) true = box36647_9_gram397_right := by decide +kernel

private def box36647_9_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram397_left.bind (run row36647Orientation.signs 8 0x40a8a498a065a08450848054605250424081a96150614051812082a985a698548654915480415021812082a985a6a465426561949564985486549154815421548054a9614051804182303210))).map Grid.toRows)
private def box36647_9_gram398_run0 : Option (Grid 11) := box36647_9_gram398_run0Rows.map Grid.ofRows
private theorem box36647_9_gram398_run0_eq : (box36647_9_gram397_left.bind (run row36647Orientation.signs 8 0x40a8a498a065a08450848054605250424081a96150614051812082a985a698548654915480415021812082a985a6a465426561949564985486549154815421548054a9614051804182303210)) = box36647_9_gram398_run0 := by decide +kernel

private def box36647_9_gram398_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram398_run0.bind (run row36647Orientation.signs 8 0x40a8a498a065a08450848054605250424081a96150614051812082a985a698548654915480415021812082a985a6a465426561949564985486549154))).map Grid.toRows)
private def box36647_9_gram398_run8 : Option (Grid 11) := box36647_9_gram398_run8Rows.map Grid.ofRows
private theorem box36647_9_gram398_run8_eq : (box36647_9_gram398_run0.bind (run row36647Orientation.signs 8 0x40a8a498a065a08450848054605250424081a96150614051812082a985a698548654915480415021812082a985a6a465426561949564985486549154)) = box36647_9_gram398_run8 := by decide +kernel

private def box36647_9_gram398_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram398_run8.bind (run row36647Orientation.signs 8 0x40a8a498a065a08450848054605250424081a96150614051812082a985a698548654915480415021812082a9))).map Grid.toRows)
private def box36647_9_gram398_run16 : Option (Grid 11) := box36647_9_gram398_run16Rows.map Grid.ofRows
private theorem box36647_9_gram398_run16_eq : (box36647_9_gram398_run8.bind (run row36647Orientation.signs 8 0x40a8a498a065a08450848054605250424081a96150614051812082a985a698548654915480415021812082a9)) = box36647_9_gram398_run16 := by decide +kernel

private def box36647_9_gram398_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram398_run16.bind (run row36647Orientation.signs 8 0x40a8a498a065a08450848054605250424081a96150614051812082a9))).map Grid.toRows)
private def box36647_9_gram398_run24 : Option (Grid 11) := box36647_9_gram398_run24Rows.map Grid.ofRows
private theorem box36647_9_gram398_run24_eq : (box36647_9_gram398_run16.bind (run row36647Orientation.signs 8 0x40a8a498a065a08450848054605250424081a96150614051812082a9)) = box36647_9_gram398_run24 := by decide +kernel

private def box36647_9_gram398_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram398_run24.bind (run row36647Orientation.signs 6 0x40a8a498a065a08450848054))).map Grid.toRows)
private def box36647_9_gram398_run32 : Option (Grid 11) := box36647_9_gram398_run32Rows.map Grid.ofRows
private theorem box36647_9_gram398_run32_eq : (box36647_9_gram398_run24.bind (run row36647Orientation.signs 6 0x40a8a498a065a08450848054)) = box36647_9_gram398_run32 := by decide +kernel

private theorem box36647_9_gram398_run : box36647_9_gram397_left.bind (run row36647Orientation.signs 38 0x40a8a498a065a08450848054605250424081a96150614051812082a985a698548654915480415021812082a985a6a465426561949564985486549154815421548054a9614051804182303210) = box36647_9_gram398_run32 :=
  run_from_eq row36647Orientation.signs 8 30 0x40a8a498a065a08450848054605250424081a96150614051812082a985a698548654915480415021812082a985a6a465426561949564985486549154815421548054a9614051804182303210 box36647_9_gram398_run0_eq (run_from_eq row36647Orientation.signs 8 22 0x40a8a498a065a08450848054605250424081a96150614051812082a985a698548654915480415021812082a985a6a465426561949564985486549154 box36647_9_gram398_run8_eq (run_from_eq row36647Orientation.signs 8 14 0x40a8a498a065a08450848054605250424081a96150614051812082a985a698548654915480415021812082a9 box36647_9_gram398_run16_eq (run_from_eq row36647Orientation.signs 8 6 0x40a8a498a065a08450848054605250424081a96150614051812082a9 box36647_9_gram398_run24_eq (box36647_9_gram398_run32_eq))))

def box36647_9_gram398 : Tree 11 := .close 38 0x40a8a498a065a08450848054605250424081a96150614051812082a985a698548654915480415021812082a985a6a465426561949564985486549154815421548054a9614051804182303210
private theorem box36647_9_gram398_checked : box36647_9_gram398.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram397_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram398_run (by decide +kernel)

private def box36647_9_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram397_right.bind (run row36647Orientation.signs 8 0x40a8a065a08450848054a4526052504240815061405150218120821085a982a94296619498549254915421546152a961804185a94296a465619495649254915481542154a9614251))).map Grid.toRows)
private def box36647_9_gram399_run0 : Option (Grid 11) := box36647_9_gram399_run0Rows.map Grid.ofRows
private theorem box36647_9_gram399_run0_eq : (box36647_9_gram397_right.bind (run row36647Orientation.signs 8 0x40a8a065a08450848054a4526052504240815061405150218120821085a982a94296619498549254915421546152a961804185a94296a465619495649254915481542154a9614251)) = box36647_9_gram399_run0 := by decide +kernel

private def box36647_9_gram399_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram399_run0.bind (run row36647Orientation.signs 8 0x40a8a065a08450848054a4526052504240815061405150218120821085a982a94296619498549254915421546152a961804185a94296a465))).map Grid.toRows)
private def box36647_9_gram399_run8 : Option (Grid 11) := box36647_9_gram399_run8Rows.map Grid.ofRows
private theorem box36647_9_gram399_run8_eq : (box36647_9_gram399_run0.bind (run row36647Orientation.signs 8 0x40a8a065a08450848054a4526052504240815061405150218120821085a982a94296619498549254915421546152a961804185a94296a465)) = box36647_9_gram399_run8 := by decide +kernel

private def box36647_9_gram399_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram399_run8.bind (run row36647Orientation.signs 8 0x40a8a065a08450848054a4526052504240815061405150218120821085a982a94296619498549254))).map Grid.toRows)
private def box36647_9_gram399_run16 : Option (Grid 11) := box36647_9_gram399_run16Rows.map Grid.ofRows
private theorem box36647_9_gram399_run16_eq : (box36647_9_gram399_run8.bind (run row36647Orientation.signs 8 0x40a8a065a08450848054a4526052504240815061405150218120821085a982a94296619498549254)) = box36647_9_gram399_run16 := by decide +kernel

private def box36647_9_gram399_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram399_run16.bind (run row36647Orientation.signs 8 0x40a8a065a08450848054a452605250424081506140515021))).map Grid.toRows)
private def box36647_9_gram399_run24 : Option (Grid 11) := box36647_9_gram399_run24Rows.map Grid.ofRows
private theorem box36647_9_gram399_run24_eq : (box36647_9_gram399_run16.bind (run row36647Orientation.signs 8 0x40a8a065a08450848054a452605250424081506140515021)) = box36647_9_gram399_run24 := by decide +kernel

private def box36647_9_gram399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram399_run24.bind (run row36647Orientation.signs 4 0x40a8a065a0845084))).map Grid.toRows)
private def box36647_9_gram399_run32 : Option (Grid 11) := box36647_9_gram399_run32Rows.map Grid.ofRows
private theorem box36647_9_gram399_run32_eq : (box36647_9_gram399_run24.bind (run row36647Orientation.signs 4 0x40a8a065a0845084)) = box36647_9_gram399_run32 := by decide +kernel

private theorem box36647_9_gram399_run : box36647_9_gram397_right.bind (run row36647Orientation.signs 36 0x40a8a065a08450848054a4526052504240815061405150218120821085a982a94296619498549254915421546152a961804185a94296a465619495649254915481542154a9614251) = box36647_9_gram399_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x40a8a065a08450848054a4526052504240815061405150218120821085a982a94296619498549254915421546152a961804185a94296a465619495649254915481542154a9614251 box36647_9_gram399_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x40a8a065a08450848054a4526052504240815061405150218120821085a982a94296619498549254915421546152a961804185a94296a465 box36647_9_gram399_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x40a8a065a08450848054a4526052504240815061405150218120821085a982a94296619498549254 box36647_9_gram399_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x40a8a065a08450848054a452605250424081506140515021 box36647_9_gram399_run24_eq (box36647_9_gram399_run32_eq))))

def box36647_9_gram399 : Tree 11 := .close 36 0x40a8a065a08450848054a4526052504240815061405150218120821085a982a94296619498549254915421546152a961804185a94296a465619495649254915481542154a9614251
private theorem box36647_9_gram399_checked : box36647_9_gram399.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram397_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram399_run (by decide +kernel)

def box36647_9_gram397 : Tree 11 := .split 47 0x81a985a6865461524051312085a6429686549254215450626052a961506185a6429692545062615260522154867282a9429698549254a96185a6429621659254867261525061425182a921a66194a9649854915485a6a465869495646154 4 5 (28765115122375) box36647_9_gram398 box36647_9_gram399
private theorem box36647_9_gram397_checked : box36647_9_gram397.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram396_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram397_run box36647_9_gram397_left_eq box36647_9_gram397_right_eq box36647_9_gram398_checked box36647_9_gram399_checked

private def box36647_9_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram396_right.bind (run row36647Orientation.signs 8 0x40a8a4984081a961a06180418120821082a9a1659854805461526052a961506140518041502185a681a6a165865461542154615285a6216586a461949154a062a4524251a46542659564))).map Grid.toRows)
private def box36647_9_gram400_run0 : Option (Grid 11) := box36647_9_gram400_run0Rows.map Grid.ofRows
private theorem box36647_9_gram400_run0_eq : (box36647_9_gram396_right.bind (run row36647Orientation.signs 8 0x40a8a4984081a961a06180418120821082a9a1659854805461526052a961506140518041502185a681a6a165865461542154615285a6216586a461949154a062a4524251a46542659564)) = box36647_9_gram400_run0 := by decide +kernel

private def box36647_9_gram400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram400_run0.bind (run row36647Orientation.signs 8 0x40a8a4984081a961a06180418120821082a9a1659854805461526052a961506140518041502185a681a6a165865461542154615285a6216586a4))).map Grid.toRows)
private def box36647_9_gram400_run8 : Option (Grid 11) := box36647_9_gram400_run8Rows.map Grid.ofRows
private theorem box36647_9_gram400_run8_eq : (box36647_9_gram400_run0.bind (run row36647Orientation.signs 8 0x40a8a4984081a961a06180418120821082a9a1659854805461526052a961506140518041502185a681a6a165865461542154615285a6216586a4)) = box36647_9_gram400_run8 := by decide +kernel

private def box36647_9_gram400_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram400_run8.bind (run row36647Orientation.signs 8 0x40a8a4984081a961a06180418120821082a9a1659854805461526052a961506140518041502185a681a6))).map Grid.toRows)
private def box36647_9_gram400_run16 : Option (Grid 11) := box36647_9_gram400_run16Rows.map Grid.ofRows
private theorem box36647_9_gram400_run16_eq : (box36647_9_gram400_run8.bind (run row36647Orientation.signs 8 0x40a8a4984081a961a06180418120821082a9a1659854805461526052a961506140518041502185a681a6)) = box36647_9_gram400_run16 := by decide +kernel

private def box36647_9_gram400_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram400_run16.bind (run row36647Orientation.signs 8 0x40a8a4984081a961a06180418120821082a9a165985480546152))).map Grid.toRows)
private def box36647_9_gram400_run24 : Option (Grid 11) := box36647_9_gram400_run24Rows.map Grid.ofRows
private theorem box36647_9_gram400_run24_eq : (box36647_9_gram400_run16.bind (run row36647Orientation.signs 8 0x40a8a4984081a961a06180418120821082a9a165985480546152)) = box36647_9_gram400_run24 := by decide +kernel

private def box36647_9_gram400_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram400_run24.bind (run row36647Orientation.signs 5 0x40a8a4984081a961a061))).map Grid.toRows)
private def box36647_9_gram400_run32 : Option (Grid 11) := box36647_9_gram400_run32Rows.map Grid.ofRows
private theorem box36647_9_gram400_run32_eq : (box36647_9_gram400_run24.bind (run row36647Orientation.signs 5 0x40a8a4984081a961a061)) = box36647_9_gram400_run32 := by decide +kernel

private theorem box36647_9_gram400_run : box36647_9_gram396_right.bind (run row36647Orientation.signs 37 0x40a8a4984081a961a06180418120821082a9a1659854805461526052a961506140518041502185a681a6a165865461542154615285a6216586a461949154a062a4524251a46542659564) = box36647_9_gram400_run32 :=
  run_from_eq row36647Orientation.signs 8 29 0x40a8a4984081a961a06180418120821082a9a1659854805461526052a961506140518041502185a681a6a165865461542154615285a6216586a461949154a062a4524251a46542659564 box36647_9_gram400_run0_eq (run_from_eq row36647Orientation.signs 8 21 0x40a8a4984081a961a06180418120821082a9a1659854805461526052a961506140518041502185a681a6a165865461542154615285a6216586a4 box36647_9_gram400_run8_eq (run_from_eq row36647Orientation.signs 8 13 0x40a8a4984081a961a06180418120821082a9a1659854805461526052a961506140518041502185a681a6 box36647_9_gram400_run16_eq (run_from_eq row36647Orientation.signs 8 5 0x40a8a4984081a961a06180418120821082a9a165985480546152 box36647_9_gram400_run24_eq (box36647_9_gram400_run32_eq))))

def box36647_9_gram400 : Tree 11 := .close 37 0x40a8a4984081a961a06180418120821082a9a1659854805461526052a961506140518041502185a681a6a165865461542154615285a6216586a461949154a062a4524251a46542659564
private theorem box36647_9_gram400_checked : box36647_9_gram400.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram396_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram400_run (by decide +kernel)

def box36647_9_gram396 : Tree 11 := .split 4 0x42a521a5a465a265 4 6 (-185942216481570) box36647_9_gram397 box36647_9_gram400
private theorem box36647_9_gram396_checked : box36647_9_gram396.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram395_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram396_run box36647_9_gram396_left_eq box36647_9_gram396_right_eq box36647_9_gram397_checked box36647_9_gram400_checked

private def box36647_9_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram395_right.bind (run row36647Orientation.signs 8 0x4296925442969154425192a621a5a2659564))).map Grid.toRows)
private def box36647_9_gram401_run0 : Option (Grid 11) := box36647_9_gram401_run0Rows.map Grid.ofRows
private theorem box36647_9_gram401_run0_eq : (box36647_9_gram395_right.bind (run row36647Orientation.signs 8 0x4296925442969154425192a621a5a2659564)) = box36647_9_gram401_run0 := by decide +kernel

private def box36647_9_gram401_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram401_run0.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_9_gram401_run8 : Option (Grid 11) := box36647_9_gram401_run8Rows.map Grid.ofRows
private theorem box36647_9_gram401_run8_eq : (box36647_9_gram401_run0.bind (run row36647Orientation.signs 1 0x4296)) = box36647_9_gram401_run8 := by decide +kernel

private theorem box36647_9_gram401_run : box36647_9_gram395_right.bind (run row36647Orientation.signs 9 0x4296925442969154425192a621a5a2659564) = box36647_9_gram401_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x4296925442969154425192a621a5a2659564 box36647_9_gram401_run0_eq (box36647_9_gram401_run8_eq)

private def box36647_9_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram401_run8 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram401_left : Option (Grid 11) := box36647_9_gram401_leftRows.map Grid.ofRows
private theorem box36647_9_gram401_left_eq : splitChild? row36647Orientation.signs box36647_9_gram401_run8 0 0 4 6 (-185942216481570) false = box36647_9_gram401_left := by decide +kernel

private def box36647_9_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram401_run8 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram401_right : Option (Grid 11) := box36647_9_gram401_rightRows.map Grid.ofRows
private theorem box36647_9_gram401_right_eq : splitChild? row36647Orientation.signs box36647_9_gram401_run8 0 0 4 6 (-185942216481570) true = box36647_9_gram401_right := by decide +kernel

private def box36647_9_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram401_left.bind (run row36647Orientation.signs 8 0x40a8a495a06550848054a083a98260525042408150614051804150218120821082a942969276985476549254815421548054a452615240518041502185a981a97496429692769854765492542154a961425121a985a6749642966194765492549154a9617496429686946194956492546154))).map Grid.toRows)
private def box36647_9_gram402_run0 : Option (Grid 11) := box36647_9_gram402_run0Rows.map Grid.ofRows
private theorem box36647_9_gram402_run0_eq : (box36647_9_gram401_left.bind (run row36647Orientation.signs 8 0x40a8a495a06550848054a083a98260525042408150614051804150218120821082a942969276985476549254815421548054a452615240518041502185a981a97496429692769854765492542154a961425121a985a6749642966194765492549154a9617496429686946194956492546154)) = box36647_9_gram402_run0 := by decide +kernel

private def box36647_9_gram402_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram402_run0.bind (run row36647Orientation.signs 8 0x40a8a495a06550848054a083a98260525042408150614051804150218120821082a942969276985476549254815421548054a452615240518041502185a981a97496429692769854765492542154a961425121a985a6749642966194765492549154))).map Grid.toRows)
private def box36647_9_gram402_run8 : Option (Grid 11) := box36647_9_gram402_run8Rows.map Grid.ofRows
private theorem box36647_9_gram402_run8_eq : (box36647_9_gram402_run0.bind (run row36647Orientation.signs 8 0x40a8a495a06550848054a083a98260525042408150614051804150218120821082a942969276985476549254815421548054a452615240518041502185a981a97496429692769854765492542154a961425121a985a6749642966194765492549154)) = box36647_9_gram402_run8 := by decide +kernel

private def box36647_9_gram402_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram402_run8.bind (run row36647Orientation.signs 8 0x40a8a495a06550848054a083a98260525042408150614051804150218120821082a942969276985476549254815421548054a452615240518041502185a981a97496429692769854765492542154a9614251))).map Grid.toRows)
private def box36647_9_gram402_run16 : Option (Grid 11) := box36647_9_gram402_run16Rows.map Grid.ofRows
private theorem box36647_9_gram402_run16_eq : (box36647_9_gram402_run8.bind (run row36647Orientation.signs 8 0x40a8a495a06550848054a083a98260525042408150614051804150218120821082a942969276985476549254815421548054a452615240518041502185a981a97496429692769854765492542154a9614251)) = box36647_9_gram402_run16 := by decide +kernel

private def box36647_9_gram402_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram402_run16.bind (run row36647Orientation.signs 8 0x40a8a495a06550848054a083a98260525042408150614051804150218120821082a942969276985476549254815421548054a452615240518041502185a981a97496))).map Grid.toRows)
private def box36647_9_gram402_run24 : Option (Grid 11) := box36647_9_gram402_run24Rows.map Grid.ofRows
private theorem box36647_9_gram402_run24_eq : (box36647_9_gram402_run16.bind (run row36647Orientation.signs 8 0x40a8a495a06550848054a083a98260525042408150614051804150218120821082a942969276985476549254815421548054a452615240518041502185a981a97496)) = box36647_9_gram402_run24 := by decide +kernel

private def box36647_9_gram402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram402_run24.bind (run row36647Orientation.signs 8 0x40a8a495a06550848054a083a98260525042408150614051804150218120821082a942969276985476549254815421548054))).map Grid.toRows)
private def box36647_9_gram402_run32 : Option (Grid 11) := box36647_9_gram402_run32Rows.map Grid.ofRows
private theorem box36647_9_gram402_run32_eq : (box36647_9_gram402_run24.bind (run row36647Orientation.signs 8 0x40a8a495a06550848054a083a98260525042408150614051804150218120821082a942969276985476549254815421548054)) = box36647_9_gram402_run32 := by decide +kernel

private def box36647_9_gram402_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram402_run32.bind (run row36647Orientation.signs 8 0x40a8a495a06550848054a083a98260525042408150614051804150218120821082a9))).map Grid.toRows)
private def box36647_9_gram402_run40 : Option (Grid 11) := box36647_9_gram402_run40Rows.map Grid.ofRows
private theorem box36647_9_gram402_run40_eq : (box36647_9_gram402_run32.bind (run row36647Orientation.signs 8 0x40a8a495a06550848054a083a98260525042408150614051804150218120821082a9)) = box36647_9_gram402_run40 := by decide +kernel

private def box36647_9_gram402_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram402_run40.bind (run row36647Orientation.signs 8 0x40a8a495a06550848054a083a98260525042))).map Grid.toRows)
private def box36647_9_gram402_run48 : Option (Grid 11) := box36647_9_gram402_run48Rows.map Grid.ofRows
private theorem box36647_9_gram402_run48_eq : (box36647_9_gram402_run40.bind (run row36647Orientation.signs 8 0x40a8a495a06550848054a083a98260525042)) = box36647_9_gram402_run48 := by decide +kernel

private def box36647_9_gram402_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram402_run48.bind (run row36647Orientation.signs 1 0x40a8))).map Grid.toRows)
private def box36647_9_gram402_run56 : Option (Grid 11) := box36647_9_gram402_run56Rows.map Grid.ofRows
private theorem box36647_9_gram402_run56_eq : (box36647_9_gram402_run48.bind (run row36647Orientation.signs 1 0x40a8)) = box36647_9_gram402_run56 := by decide +kernel

private theorem box36647_9_gram402_run : box36647_9_gram401_left.bind (run row36647Orientation.signs 57 0x40a8a495a06550848054a083a98260525042408150614051804150218120821082a942969276985476549254815421548054a452615240518041502185a981a97496429692769854765492542154a961425121a985a6749642966194765492549154a9617496429686946194956492546154) = box36647_9_gram402_run56 :=
  run_from_eq row36647Orientation.signs 8 49 0x40a8a495a06550848054a083a98260525042408150614051804150218120821082a942969276985476549254815421548054a452615240518041502185a981a97496429692769854765492542154a961425121a985a6749642966194765492549154a9617496429686946194956492546154 box36647_9_gram402_run0_eq (run_from_eq row36647Orientation.signs 8 41 0x40a8a495a06550848054a083a98260525042408150614051804150218120821082a942969276985476549254815421548054a452615240518041502185a981a97496429692769854765492542154a961425121a985a6749642966194765492549154 box36647_9_gram402_run8_eq (run_from_eq row36647Orientation.signs 8 33 0x40a8a495a06550848054a083a98260525042408150614051804150218120821082a942969276985476549254815421548054a452615240518041502185a981a97496429692769854765492542154a9614251 box36647_9_gram402_run16_eq (run_from_eq row36647Orientation.signs 8 25 0x40a8a495a06550848054a083a98260525042408150614051804150218120821082a942969276985476549254815421548054a452615240518041502185a981a97496 box36647_9_gram402_run24_eq (run_from_eq row36647Orientation.signs 8 17 0x40a8a495a06550848054a083a98260525042408150614051804150218120821082a942969276985476549254815421548054 box36647_9_gram402_run32_eq (run_from_eq row36647Orientation.signs 8 9 0x40a8a495a06550848054a083a98260525042408150614051804150218120821082a9 box36647_9_gram402_run40_eq (run_from_eq row36647Orientation.signs 8 1 0x40a8a495a06550848054a083a98260525042 box36647_9_gram402_run48_eq (box36647_9_gram402_run56_eq)))))))

def box36647_9_gram402 : Tree 11 := .close 57 0x40a8a495a06550848054a083a98260525042408150614051804150218120821082a942969276985476549254815421548054a452615240518041502185a981a97496429692769854765492542154a961425121a985a6749642966194765492549154a9617496429686946194956492546154
private theorem box36647_9_gram402_checked : box36647_9_gram402.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram401_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram402_run (by decide +kernel)

private def box36647_9_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram401_right.bind (run row36647Orientation.signs 8 0x40a8a065a0845084a0526052504240818120821085a982a998548054a452a961506140518041502185a981a9985421546152a96185a6429686a52165619492549154615285a621a6426561949564))).map Grid.toRows)
private def box36647_9_gram403_run0 : Option (Grid 11) := box36647_9_gram403_run0Rows.map Grid.ofRows
private theorem box36647_9_gram403_run0_eq : (box36647_9_gram401_right.bind (run row36647Orientation.signs 8 0x40a8a065a0845084a0526052504240818120821085a982a998548054a452a961506140518041502185a981a9985421546152a96185a6429686a52165619492549154615285a621a6426561949564)) = box36647_9_gram403_run0 := by decide +kernel

private def box36647_9_gram403_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram403_run0.bind (run row36647Orientation.signs 8 0x40a8a065a0845084a0526052504240818120821085a982a998548054a452a961506140518041502185a981a9985421546152a96185a6429686a521656194))).map Grid.toRows)
private def box36647_9_gram403_run8 : Option (Grid 11) := box36647_9_gram403_run8Rows.map Grid.ofRows
private theorem box36647_9_gram403_run8_eq : (box36647_9_gram403_run0.bind (run row36647Orientation.signs 8 0x40a8a065a0845084a0526052504240818120821085a982a998548054a452a961506140518041502185a981a9985421546152a96185a6429686a521656194)) = box36647_9_gram403_run8 := by decide +kernel

private def box36647_9_gram403_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram403_run8.bind (run row36647Orientation.signs 8 0x40a8a065a0845084a0526052504240818120821085a982a998548054a452a961506140518041502185a981a99854))).map Grid.toRows)
private def box36647_9_gram403_run16 : Option (Grid 11) := box36647_9_gram403_run16Rows.map Grid.ofRows
private theorem box36647_9_gram403_run16_eq : (box36647_9_gram403_run8.bind (run row36647Orientation.signs 8 0x40a8a065a0845084a0526052504240818120821085a982a998548054a452a961506140518041502185a981a99854)) = box36647_9_gram403_run16 := by decide +kernel

private def box36647_9_gram403_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram403_run16.bind (run row36647Orientation.signs 8 0x40a8a065a0845084a0526052504240818120821085a982a998548054a452))).map Grid.toRows)
private def box36647_9_gram403_run24 : Option (Grid 11) := box36647_9_gram403_run24Rows.map Grid.ofRows
private theorem box36647_9_gram403_run24_eq : (box36647_9_gram403_run16.bind (run row36647Orientation.signs 8 0x40a8a065a0845084a0526052504240818120821085a982a998548054a452)) = box36647_9_gram403_run24 := by decide +kernel

private def box36647_9_gram403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram403_run24.bind (run row36647Orientation.signs 7 0x40a8a065a0845084a05260525042))).map Grid.toRows)
private def box36647_9_gram403_run32 : Option (Grid 11) := box36647_9_gram403_run32Rows.map Grid.ofRows
private theorem box36647_9_gram403_run32_eq : (box36647_9_gram403_run24.bind (run row36647Orientation.signs 7 0x40a8a065a0845084a05260525042)) = box36647_9_gram403_run32 := by decide +kernel

private theorem box36647_9_gram403_run : box36647_9_gram401_right.bind (run row36647Orientation.signs 39 0x40a8a065a0845084a0526052504240818120821085a982a998548054a452a961506140518041502185a981a9985421546152a96185a6429686a52165619492549154615285a621a6426561949564) = box36647_9_gram403_run32 :=
  run_from_eq row36647Orientation.signs 8 31 0x40a8a065a0845084a0526052504240818120821085a982a998548054a452a961506140518041502185a981a9985421546152a96185a6429686a52165619492549154615285a621a6426561949564 box36647_9_gram403_run0_eq (run_from_eq row36647Orientation.signs 8 23 0x40a8a065a0845084a0526052504240818120821085a982a998548054a452a961506140518041502185a981a9985421546152a96185a6429686a521656194 box36647_9_gram403_run8_eq (run_from_eq row36647Orientation.signs 8 15 0x40a8a065a0845084a0526052504240818120821085a982a998548054a452a961506140518041502185a981a99854 box36647_9_gram403_run16_eq (run_from_eq row36647Orientation.signs 8 7 0x40a8a065a0845084a0526052504240818120821085a982a998548054a452 box36647_9_gram403_run24_eq (box36647_9_gram403_run32_eq))))

def box36647_9_gram403 : Tree 11 := .close 39 0x40a8a065a0845084a0526052504240818120821085a982a998548054a452a961506140518041502185a981a9985421546152a96185a6429686a52165619492549154615285a621a6426561949564
private theorem box36647_9_gram403_checked : box36647_9_gram403.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram401_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram403_run (by decide +kernel)

def box36647_9_gram401 : Tree 11 := .split 9 0x4296925442969154425192a621a5a2659564 4 6 (-185942216481570) box36647_9_gram402 box36647_9_gram403
private theorem box36647_9_gram401_checked : box36647_9_gram401.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram395_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram401_run box36647_9_gram401_left_eq box36647_9_gram401_right_eq box36647_9_gram402_checked box36647_9_gram403_checked

def box36647_9_gram395 : Tree 11 := .split 1 0x4051 5 6 (160793880264098) box36647_9_gram396 box36647_9_gram401
private theorem box36647_9_gram395_checked : box36647_9_gram395.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram394_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram395_run box36647_9_gram395_left_eq box36647_9_gram395_right_eq box36647_9_gram396_checked box36647_9_gram401_checked

private def box36647_9_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram394_right.bind (run row36647Orientation.signs 8 0x4296925442969254429692544296925442969254429692a16194915495644251))).map Grid.toRows)
private def box36647_9_gram404_run0 : Option (Grid 11) := box36647_9_gram404_run0Rows.map Grid.ofRows
private theorem box36647_9_gram404_run0_eq : (box36647_9_gram394_right.bind (run row36647Orientation.signs 8 0x4296925442969254429692544296925442969254429692a16194915495644251)) = box36647_9_gram404_run0 := by decide +kernel

private def box36647_9_gram404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram404_run0.bind (run row36647Orientation.signs 8 0x42969254429692544296925442969254))).map Grid.toRows)
private def box36647_9_gram404_run8 : Option (Grid 11) := box36647_9_gram404_run8Rows.map Grid.ofRows
private theorem box36647_9_gram404_run8_eq : (box36647_9_gram404_run0.bind (run row36647Orientation.signs 8 0x42969254429692544296925442969254)) = box36647_9_gram404_run8 := by decide +kernel

private theorem box36647_9_gram404_run : box36647_9_gram394_right.bind (run row36647Orientation.signs 16 0x4296925442969254429692544296925442969254429692a16194915495644251) = box36647_9_gram404_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x4296925442969254429692544296925442969254429692a16194915495644251 box36647_9_gram404_run0_eq (box36647_9_gram404_run8_eq)

private def box36647_9_gram404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram404_run8 0 0 5 6 (160793880264098) false).map Grid.toRows)
private def box36647_9_gram404_left : Option (Grid 11) := box36647_9_gram404_leftRows.map Grid.ofRows
private theorem box36647_9_gram404_left_eq : splitChild? row36647Orientation.signs box36647_9_gram404_run8 0 0 5 6 (160793880264098) false = box36647_9_gram404_left := by decide +kernel

private def box36647_9_gram404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram404_run8 0 0 5 6 (160793880264098) true).map Grid.toRows)
private def box36647_9_gram404_right : Option (Grid 11) := box36647_9_gram404_rightRows.map Grid.ofRows
private theorem box36647_9_gram404_right_eq : splitChild? row36647Orientation.signs box36647_9_gram404_run8 0 0 5 6 (160793880264098) true = box36647_9_gram404_right := by decide +kernel

private def box36647_9_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram404_left.bind (run row36647Orientation.signs 8 0x429692546152215442969254425121a9429692a1a9616152a05285a621a6a265))).map Grid.toRows)
private def box36647_9_gram405_run0 : Option (Grid 11) := box36647_9_gram405_run0Rows.map Grid.ofRows
private theorem box36647_9_gram405_run0_eq : (box36647_9_gram404_left.bind (run row36647Orientation.signs 8 0x429692546152215442969254425121a9429692a1a9616152a05285a621a6a265)) = box36647_9_gram405_run0 := by decide +kernel

private def box36647_9_gram405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram405_run0.bind (run row36647Orientation.signs 8 0x429692546152215442969254425121a9))).map Grid.toRows)
private def box36647_9_gram405_run8 : Option (Grid 11) := box36647_9_gram405_run8Rows.map Grid.ofRows
private theorem box36647_9_gram405_run8_eq : (box36647_9_gram405_run0.bind (run row36647Orientation.signs 8 0x429692546152215442969254425121a9)) = box36647_9_gram405_run8 := by decide +kernel

private theorem box36647_9_gram405_run : box36647_9_gram404_left.bind (run row36647Orientation.signs 16 0x429692546152215442969254425121a9429692a1a9616152a05285a621a6a265) = box36647_9_gram405_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x429692546152215442969254425121a9429692a1a9616152a05285a621a6a265 box36647_9_gram405_run0_eq (box36647_9_gram405_run8_eq)

private def box36647_9_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram405_run8 0 0 4 6 (-185942216481570) false).map Grid.toRows)
private def box36647_9_gram405_left : Option (Grid 11) := box36647_9_gram405_leftRows.map Grid.ofRows
private theorem box36647_9_gram405_left_eq : splitChild? row36647Orientation.signs box36647_9_gram405_run8 0 0 4 6 (-185942216481570) false = box36647_9_gram405_left := by decide +kernel

private def box36647_9_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram405_run8 0 0 4 6 (-185942216481570) true).map Grid.toRows)
private def box36647_9_gram405_right : Option (Grid 11) := box36647_9_gram405_rightRows.map Grid.ofRows
private theorem box36647_9_gram405_right_eq : splitChild? row36647Orientation.signs box36647_9_gram405_run8 0 0 4 6 (-185942216481570) true = box36647_9_gram405_right := by decide +kernel

private def box36647_9_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram405_left.bind (run row36647Orientation.signs 8 0x541040a850a660a5a0655084a0835082a4526052a3428042504240814051802150218120821085a982a943a84296508498549254815421548054a39293829562a4524081a961405150218210321085a982a9429698549254815421546152a9618041312085a942969854925491548154215485a981a942969564985492a1a9614051))).map Grid.toRows)
private def box36647_9_gram406_run0 : Option (Grid 11) := box36647_9_gram406_run0Rows.map Grid.ofRows
private theorem box36647_9_gram406_run0_eq : (box36647_9_gram405_left.bind (run row36647Orientation.signs 8 0x541040a850a660a5a0655084a0835082a4526052a3428042504240814051802150218120821085a982a943a84296508498549254815421548054a39293829562a4524081a961405150218210321085a982a9429698549254815421546152a9618041312085a942969854925491548154215485a981a942969564985492a1a9614051)) = box36647_9_gram406_run0 := by decide +kernel

private def box36647_9_gram406_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram406_run0.bind (run row36647Orientation.signs 8 0x541040a850a660a5a0655084a0835082a4526052a3428042504240814051802150218120821085a982a943a84296508498549254815421548054a39293829562a4524081a961405150218210321085a982a9429698549254815421546152a9618041312085a9429698549254915481542154))).map Grid.toRows)
private def box36647_9_gram406_run8 : Option (Grid 11) := box36647_9_gram406_run8Rows.map Grid.ofRows
private theorem box36647_9_gram406_run8_eq : (box36647_9_gram406_run0.bind (run row36647Orientation.signs 8 0x541040a850a660a5a0655084a0835082a4526052a3428042504240814051802150218120821085a982a943a84296508498549254815421548054a39293829562a4524081a961405150218210321085a982a9429698549254815421546152a9618041312085a9429698549254915481542154)) = box36647_9_gram406_run8 := by decide +kernel

private def box36647_9_gram406_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram406_run8.bind (run row36647Orientation.signs 8 0x541040a850a660a5a0655084a0835082a4526052a3428042504240814051802150218120821085a982a943a84296508498549254815421548054a39293829562a4524081a961405150218210321085a982a9429698549254815421546152a9618041))).map Grid.toRows)
private def box36647_9_gram406_run16 : Option (Grid 11) := box36647_9_gram406_run16Rows.map Grid.ofRows
private theorem box36647_9_gram406_run16_eq : (box36647_9_gram406_run8.bind (run row36647Orientation.signs 8 0x541040a850a660a5a0655084a0835082a4526052a3428042504240814051802150218120821085a982a943a84296508498549254815421548054a39293829562a4524081a961405150218210321085a982a9429698549254815421546152a9618041)) = box36647_9_gram406_run16 := by decide +kernel

private def box36647_9_gram406_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram406_run16.bind (run row36647Orientation.signs 8 0x541040a850a660a5a0655084a0835082a4526052a3428042504240814051802150218120821085a982a943a84296508498549254815421548054a39293829562a4524081a961405150218210321085a982a9))).map Grid.toRows)
private def box36647_9_gram406_run24 : Option (Grid 11) := box36647_9_gram406_run24Rows.map Grid.ofRows
private theorem box36647_9_gram406_run24_eq : (box36647_9_gram406_run16.bind (run row36647Orientation.signs 8 0x541040a850a660a5a0655084a0835082a4526052a3428042504240814051802150218120821085a982a943a84296508498549254815421548054a39293829562a4524081a961405150218210321085a982a9)) = box36647_9_gram406_run24 := by decide +kernel

private def box36647_9_gram406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram406_run24.bind (run row36647Orientation.signs 8 0x541040a850a660a5a0655084a0835082a4526052a3428042504240814051802150218120821085a982a943a84296508498549254815421548054a39293829562a452))).map Grid.toRows)
private def box36647_9_gram406_run32 : Option (Grid 11) := box36647_9_gram406_run32Rows.map Grid.ofRows
private theorem box36647_9_gram406_run32_eq : (box36647_9_gram406_run24.bind (run row36647Orientation.signs 8 0x541040a850a660a5a0655084a0835082a4526052a3428042504240814051802150218120821085a982a943a84296508498549254815421548054a39293829562a452)) = box36647_9_gram406_run32 := by decide +kernel

private def box36647_9_gram406_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram406_run32.bind (run row36647Orientation.signs 8 0x541040a850a660a5a0655084a0835082a4526052a3428042504240814051802150218120821085a982a943a8429650849854))).map Grid.toRows)
private def box36647_9_gram406_run40 : Option (Grid 11) := box36647_9_gram406_run40Rows.map Grid.ofRows
private theorem box36647_9_gram406_run40_eq : (box36647_9_gram406_run32.bind (run row36647Orientation.signs 8 0x541040a850a660a5a0655084a0835082a4526052a3428042504240814051802150218120821085a982a943a8429650849854)) = box36647_9_gram406_run40 := by decide +kernel

private def box36647_9_gram406_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram406_run40.bind (run row36647Orientation.signs 8 0x541040a850a660a5a0655084a0835082a4526052a342804250424081405180215021))).map Grid.toRows)
private def box36647_9_gram406_run48 : Option (Grid 11) := box36647_9_gram406_run48Rows.map Grid.ofRows
private theorem box36647_9_gram406_run48_eq : (box36647_9_gram406_run40.bind (run row36647Orientation.signs 8 0x541040a850a660a5a0655084a0835082a4526052a342804250424081405180215021)) = box36647_9_gram406_run48 := by decide +kernel

private def box36647_9_gram406_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram406_run48.bind (run row36647Orientation.signs 8 0x541040a850a660a5a0655084a0835082a452))).map Grid.toRows)
private def box36647_9_gram406_run56 : Option (Grid 11) := box36647_9_gram406_run56Rows.map Grid.ofRows
private theorem box36647_9_gram406_run56_eq : (box36647_9_gram406_run48.bind (run row36647Orientation.signs 8 0x541040a850a660a5a0655084a0835082a452)) = box36647_9_gram406_run56 := by decide +kernel

private def box36647_9_gram406_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram406_run56.bind (run row36647Orientation.signs 1 0x5410))).map Grid.toRows)
private def box36647_9_gram406_run64 : Option (Grid 11) := box36647_9_gram406_run64Rows.map Grid.ofRows
private theorem box36647_9_gram406_run64_eq : (box36647_9_gram406_run56.bind (run row36647Orientation.signs 1 0x5410)) = box36647_9_gram406_run64 := by decide +kernel

private theorem box36647_9_gram406_run : box36647_9_gram405_left.bind (run row36647Orientation.signs 65 0x541040a850a660a5a0655084a0835082a4526052a3428042504240814051802150218120821085a982a943a84296508498549254815421548054a39293829562a4524081a961405150218210321085a982a9429698549254815421546152a9618041312085a942969854925491548154215485a981a942969564985492a1a9614051) = box36647_9_gram406_run64 :=
  run_from_eq row36647Orientation.signs 8 57 0x541040a850a660a5a0655084a0835082a4526052a3428042504240814051802150218120821085a982a943a84296508498549254815421548054a39293829562a4524081a961405150218210321085a982a9429698549254815421546152a9618041312085a942969854925491548154215485a981a942969564985492a1a9614051 box36647_9_gram406_run0_eq (run_from_eq row36647Orientation.signs 8 49 0x541040a850a660a5a0655084a0835082a4526052a3428042504240814051802150218120821085a982a943a84296508498549254815421548054a39293829562a4524081a961405150218210321085a982a9429698549254815421546152a9618041312085a9429698549254915481542154 box36647_9_gram406_run8_eq (run_from_eq row36647Orientation.signs 8 41 0x541040a850a660a5a0655084a0835082a4526052a3428042504240814051802150218120821085a982a943a84296508498549254815421548054a39293829562a4524081a961405150218210321085a982a9429698549254815421546152a9618041 box36647_9_gram406_run16_eq (run_from_eq row36647Orientation.signs 8 33 0x541040a850a660a5a0655084a0835082a4526052a3428042504240814051802150218120821085a982a943a84296508498549254815421548054a39293829562a4524081a961405150218210321085a982a9 box36647_9_gram406_run24_eq (run_from_eq row36647Orientation.signs 8 25 0x541040a850a660a5a0655084a0835082a4526052a3428042504240814051802150218120821085a982a943a84296508498549254815421548054a39293829562a452 box36647_9_gram406_run32_eq (run_from_eq row36647Orientation.signs 8 17 0x541040a850a660a5a0655084a0835082a4526052a3428042504240814051802150218120821085a982a943a8429650849854 box36647_9_gram406_run40_eq (run_from_eq row36647Orientation.signs 8 9 0x541040a850a660a5a0655084a0835082a4526052a342804250424081405180215021 box36647_9_gram406_run48_eq (run_from_eq row36647Orientation.signs 8 1 0x541040a850a660a5a0655084a0835082a452 box36647_9_gram406_run56_eq (box36647_9_gram406_run64_eq))))))))

def box36647_9_gram406 : Tree 11 := .close 65 0x541040a850a660a5a0655084a0835082a4526052a3428042504240814051802150218120821085a982a943a84296508498549254815421548054a39293829562a4524081a961405150218210321085a982a9429698549254815421546152a9618041312085a942969854925491548154215485a981a942969564985492a1a9614051
private theorem box36647_9_gram406_checked : box36647_9_gram406.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram405_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram406_run (by decide +kernel)

private def box36647_9_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram405_right.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342a0618041321043a8a16581546154a3929372a45261526052a9615061405150213120321085a9429661949854925491542154a961312085a981a9a46542656194956498542154a961))).map Grid.toRows)
private def box36647_9_gram407_run0 : Option (Grid 11) := box36647_9_gram407_run0Rows.map Grid.ofRows
private theorem box36647_9_gram407_run0_eq : (box36647_9_gram405_right.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342a0618041321043a8a16581546154a3929372a45261526052a9615061405150213120321085a9429661949854925491542154a961312085a981a9a46542656194956498542154a961)) = box36647_9_gram407_run0 := by decide +kernel

private def box36647_9_gram407_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram407_run0.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342a0618041321043a8a16581546154a3929372a45261526052a9615061405150213120321085a9429661949854925491542154a961312085a9))).map Grid.toRows)
private def box36647_9_gram407_run8 : Option (Grid 11) := box36647_9_gram407_run8Rows.map Grid.ofRows
private theorem box36647_9_gram407_run8_eq : (box36647_9_gram407_run0.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342a0618041321043a8a16581546154a3929372a45261526052a9615061405150213120321085a9429661949854925491542154a961312085a9)) = box36647_9_gram407_run8 := by decide +kernel

private def box36647_9_gram407_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram407_run8.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342a0618041321043a8a16581546154a3929372a45261526052a9615061405150213120321085a94296))).map Grid.toRows)
private def box36647_9_gram407_run16 : Option (Grid 11) := box36647_9_gram407_run16Rows.map Grid.ofRows
private theorem box36647_9_gram407_run16_eq : (box36647_9_gram407_run8.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342a0618041321043a8a16581546154a3929372a45261526052a9615061405150213120321085a94296)) = box36647_9_gram407_run16 := by decide +kernel

private def box36647_9_gram407_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram407_run16.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342a0618041321043a8a16581546154a3929372a45261526052))).map Grid.toRows)
private def box36647_9_gram407_run24 : Option (Grid 11) := box36647_9_gram407_run24Rows.map Grid.ofRows
private theorem box36647_9_gram407_run24_eq : (box36647_9_gram407_run16.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342a0618041321043a8a16581546154a3929372a45261526052)) = box36647_9_gram407_run24 := by decide +kernel

private def box36647_9_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram407_run24.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342a0618041321043a8))).map Grid.toRows)
private def box36647_9_gram407_run32 : Option (Grid 11) := box36647_9_gram407_run32Rows.map Grid.ofRows
private theorem box36647_9_gram407_run32_eq : (box36647_9_gram407_run24.bind (run row36647Orientation.signs 8 0xa120a2102154a083a342a0618041321043a8)) = box36647_9_gram407_run32 := by decide +kernel

private def box36647_9_gram407_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram407_run32.bind (run row36647Orientation.signs 1 0xa120))).map Grid.toRows)
private def box36647_9_gram407_run40 : Option (Grid 11) := box36647_9_gram407_run40Rows.map Grid.ofRows
private theorem box36647_9_gram407_run40_eq : (box36647_9_gram407_run32.bind (run row36647Orientation.signs 1 0xa120)) = box36647_9_gram407_run40 := by decide +kernel

private theorem box36647_9_gram407_run : box36647_9_gram405_right.bind (run row36647Orientation.signs 41 0xa120a2102154a083a342a0618041321043a8a16581546154a3929372a45261526052a9615061405150213120321085a9429661949854925491542154a961312085a981a9a46542656194956498542154a961) = box36647_9_gram407_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0xa120a2102154a083a342a0618041321043a8a16581546154a3929372a45261526052a9615061405150213120321085a9429661949854925491542154a961312085a981a9a46542656194956498542154a961 box36647_9_gram407_run0_eq (run_from_eq row36647Orientation.signs 8 25 0xa120a2102154a083a342a0618041321043a8a16581546154a3929372a45261526052a9615061405150213120321085a9429661949854925491542154a961312085a9 box36647_9_gram407_run8_eq (run_from_eq row36647Orientation.signs 8 17 0xa120a2102154a083a342a0618041321043a8a16581546154a3929372a45261526052a9615061405150213120321085a94296 box36647_9_gram407_run16_eq (run_from_eq row36647Orientation.signs 8 9 0xa120a2102154a083a342a0618041321043a8a16581546154a3929372a45261526052 box36647_9_gram407_run24_eq (run_from_eq row36647Orientation.signs 8 1 0xa120a2102154a083a342a0618041321043a8 box36647_9_gram407_run32_eq (box36647_9_gram407_run40_eq)))))

def box36647_9_gram407 : Tree 11 := .close 41 0xa120a2102154a083a342a0618041321043a8a16581546154a3929372a45261526052a9615061405150213120321085a9429661949854925491542154a961312085a981a9a46542656194956498542154a961
private theorem box36647_9_gram407_checked : box36647_9_gram407.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram405_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram407_run (by decide +kernel)

def box36647_9_gram405 : Tree 11 := .split 16 0x429692546152215442969254425121a9429692a1a9616152a05285a621a6a265 4 6 (-185942216481570) box36647_9_gram406 box36647_9_gram407
private theorem box36647_9_gram405_checked : box36647_9_gram405.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram404_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram405_run box36647_9_gram405_left_eq box36647_9_gram405_right_eq box36647_9_gram406_checked box36647_9_gram407_checked

private def box36647_9_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram404_right.bind (run row36647Orientation.signs 8 0x21a0a120a083a3428041a02132104296925481542154a392937243729562a452a961405150213120321085a942969254915495626152312081a94296985492542154956292a1a961425121a985a64296927676a5619492549154a7526152a052a96142514296927621a57465a2659564925461547652))).map Grid.toRows)
private def box36647_9_gram408_run0 : Option (Grid 11) := box36647_9_gram408_run0Rows.map Grid.ofRows
private theorem box36647_9_gram408_run0_eq : (box36647_9_gram404_right.bind (run row36647Orientation.signs 8 0x21a0a120a083a3428041a02132104296925481542154a392937243729562a452a961405150213120321085a942969254915495626152312081a94296985492542154956292a1a961425121a985a64296927676a5619492549154a7526152a052a96142514296927621a57465a2659564925461547652)) = box36647_9_gram408_run0 := by decide +kernel

private def box36647_9_gram408_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram408_run0.bind (run row36647Orientation.signs 8 0x21a0a120a083a3428041a02132104296925481542154a392937243729562a452a961405150213120321085a942969254915495626152312081a94296985492542154956292a1a961425121a985a64296927676a5619492549154a7526152a052a96142514296))).map Grid.toRows)
private def box36647_9_gram408_run8 : Option (Grid 11) := box36647_9_gram408_run8Rows.map Grid.ofRows
private theorem box36647_9_gram408_run8_eq : (box36647_9_gram408_run0.bind (run row36647Orientation.signs 8 0x21a0a120a083a3428041a02132104296925481542154a392937243729562a452a961405150213120321085a942969254915495626152312081a94296985492542154956292a1a961425121a985a64296927676a5619492549154a7526152a052a96142514296)) = box36647_9_gram408_run8 := by decide +kernel

private def box36647_9_gram408_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram408_run8.bind (run row36647Orientation.signs 8 0x21a0a120a083a3428041a02132104296925481542154a392937243729562a452a961405150213120321085a942969254915495626152312081a94296985492542154956292a1a961425121a985a64296927676a56194))).map Grid.toRows)
private def box36647_9_gram408_run16 : Option (Grid 11) := box36647_9_gram408_run16Rows.map Grid.ofRows
private theorem box36647_9_gram408_run16_eq : (box36647_9_gram408_run8.bind (run row36647Orientation.signs 8 0x21a0a120a083a3428041a02132104296925481542154a392937243729562a452a961405150213120321085a942969254915495626152312081a94296985492542154956292a1a961425121a985a64296927676a56194)) = box36647_9_gram408_run16 := by decide +kernel

private def box36647_9_gram408_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram408_run16.bind (run row36647Orientation.signs 8 0x21a0a120a083a3428041a02132104296925481542154a392937243729562a452a961405150213120321085a942969254915495626152312081a94296985492542154956292a1))).map Grid.toRows)
private def box36647_9_gram408_run24 : Option (Grid 11) := box36647_9_gram408_run24Rows.map Grid.ofRows
private theorem box36647_9_gram408_run24_eq : (box36647_9_gram408_run16.bind (run row36647Orientation.signs 8 0x21a0a120a083a3428041a02132104296925481542154a392937243729562a452a961405150213120321085a942969254915495626152312081a94296985492542154956292a1)) = box36647_9_gram408_run24 := by decide +kernel

private def box36647_9_gram408_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram408_run24.bind (run row36647Orientation.signs 8 0x21a0a120a083a3428041a02132104296925481542154a392937243729562a452a961405150213120321085a942969254915495626152))).map Grid.toRows)
private def box36647_9_gram408_run32 : Option (Grid 11) := box36647_9_gram408_run32Rows.map Grid.ofRows
private theorem box36647_9_gram408_run32_eq : (box36647_9_gram408_run24.bind (run row36647Orientation.signs 8 0x21a0a120a083a3428041a02132104296925481542154a392937243729562a452a961405150213120321085a942969254915495626152)) = box36647_9_gram408_run32 := by decide +kernel

private def box36647_9_gram408_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram408_run32.bind (run row36647Orientation.signs 8 0x21a0a120a083a3428041a02132104296925481542154a392937243729562a452a96140515021))).map Grid.toRows)
private def box36647_9_gram408_run40 : Option (Grid 11) := box36647_9_gram408_run40Rows.map Grid.ofRows
private theorem box36647_9_gram408_run40_eq : (box36647_9_gram408_run32.bind (run row36647Orientation.signs 8 0x21a0a120a083a3428041a02132104296925481542154a392937243729562a452a96140515021)) = box36647_9_gram408_run40 := by decide +kernel

private def box36647_9_gram408_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram408_run40.bind (run row36647Orientation.signs 8 0x21a0a120a083a3428041a02132104296925481542154))).map Grid.toRows)
private def box36647_9_gram408_run48 : Option (Grid 11) := box36647_9_gram408_run48Rows.map Grid.ofRows
private theorem box36647_9_gram408_run48_eq : (box36647_9_gram408_run40.bind (run row36647Orientation.signs 8 0x21a0a120a083a3428041a02132104296925481542154)) = box36647_9_gram408_run48 := by decide +kernel

private def box36647_9_gram408_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram408_run48.bind (run row36647Orientation.signs 3 0x21a0a120a083))).map Grid.toRows)
private def box36647_9_gram408_run56 : Option (Grid 11) := box36647_9_gram408_run56Rows.map Grid.ofRows
private theorem box36647_9_gram408_run56_eq : (box36647_9_gram408_run48.bind (run row36647Orientation.signs 3 0x21a0a120a083)) = box36647_9_gram408_run56 := by decide +kernel

private theorem box36647_9_gram408_run : box36647_9_gram404_right.bind (run row36647Orientation.signs 59 0x21a0a120a083a3428041a02132104296925481542154a392937243729562a452a961405150213120321085a942969254915495626152312081a94296985492542154956292a1a961425121a985a64296927676a5619492549154a7526152a052a96142514296927621a57465a2659564925461547652) = box36647_9_gram408_run56 :=
  run_from_eq row36647Orientation.signs 8 51 0x21a0a120a083a3428041a02132104296925481542154a392937243729562a452a961405150213120321085a942969254915495626152312081a94296985492542154956292a1a961425121a985a64296927676a5619492549154a7526152a052a96142514296927621a57465a2659564925461547652 box36647_9_gram408_run0_eq (run_from_eq row36647Orientation.signs 8 43 0x21a0a120a083a3428041a02132104296925481542154a392937243729562a452a961405150213120321085a942969254915495626152312081a94296985492542154956292a1a961425121a985a64296927676a5619492549154a7526152a052a96142514296 box36647_9_gram408_run8_eq (run_from_eq row36647Orientation.signs 8 35 0x21a0a120a083a3428041a02132104296925481542154a392937243729562a452a961405150213120321085a942969254915495626152312081a94296985492542154956292a1a961425121a985a64296927676a56194 box36647_9_gram408_run16_eq (run_from_eq row36647Orientation.signs 8 27 0x21a0a120a083a3428041a02132104296925481542154a392937243729562a452a961405150213120321085a942969254915495626152312081a94296985492542154956292a1 box36647_9_gram408_run24_eq (run_from_eq row36647Orientation.signs 8 19 0x21a0a120a083a3428041a02132104296925481542154a392937243729562a452a961405150213120321085a942969254915495626152 box36647_9_gram408_run32_eq (run_from_eq row36647Orientation.signs 8 11 0x21a0a120a083a3428041a02132104296925481542154a392937243729562a452a96140515021 box36647_9_gram408_run40_eq (run_from_eq row36647Orientation.signs 8 3 0x21a0a120a083a3428041a02132104296925481542154 box36647_9_gram408_run48_eq (box36647_9_gram408_run56_eq)))))))

def box36647_9_gram408 : Tree 11 := .close 59 0x21a0a120a083a3428041a02132104296925481542154a392937243729562a452a961405150213120321085a942969254915495626152312081a94296985492542154956292a1a961425121a985a64296927676a5619492549154a7526152a052a96142514296927621a57465a2659564925461547652
private theorem box36647_9_gram408_checked : box36647_9_gram408.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram404_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram408_run (by decide +kernel)

def box36647_9_gram404 : Tree 11 := .split 16 0x4296925442969254429692544296925442969254429692a16194915495644251 5 6 (160793880264098) box36647_9_gram405 box36647_9_gram408
private theorem box36647_9_gram404_checked : box36647_9_gram404.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram394_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram404_run box36647_9_gram404_left_eq box36647_9_gram404_right_eq box36647_9_gram405_checked box36647_9_gram408_checked

def box36647_9_gram394 : Tree 11 := .split 5 0xa96482a6a49686949864 4 5 (35052199176743) box36647_9_gram395 box36647_9_gram404
private theorem box36647_9_gram394_checked : box36647_9_gram394.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram393_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram394_run box36647_9_gram394_left_eq box36647_9_gram394_right_eq box36647_9_gram395_checked box36647_9_gram404_checked

private theorem box36647_9_gram409_run : box36647_9_gram393_right.bind (run row36647Orientation.signs 0 0x0) = box36647_9_gram393_right :=
  run_from_zero row36647Orientation.signs 0 box36647_9_gram393_right

private def box36647_9_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram393_right 0 0 4 5 (35052199176743) false).map Grid.toRows)
private def box36647_9_gram409_left : Option (Grid 11) := box36647_9_gram409_leftRows.map Grid.ofRows
private theorem box36647_9_gram409_left_eq : splitChild? row36647Orientation.signs box36647_9_gram393_right 0 0 4 5 (35052199176743) false = box36647_9_gram409_left := by decide +kernel

private def box36647_9_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram393_right 0 0 4 5 (35052199176743) true).map Grid.toRows)
private def box36647_9_gram409_right : Option (Grid 11) := box36647_9_gram409_rightRows.map Grid.ofRows
private theorem box36647_9_gram409_right_eq : splitChild? row36647Orientation.signs box36647_9_gram393_right 0 0 4 5 (35052199176743) true = box36647_9_gram409_right := by decide +kernel

private def box36647_9_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram409_left.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_9_gram410_run0 : Option (Grid 11) := box36647_9_gram410_run0Rows.map Grid.ofRows
private theorem box36647_9_gram410_run0_eq : (box36647_9_gram409_left.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_9_gram410_run0 := by decide +kernel

private theorem box36647_9_gram410_run : box36647_9_gram409_left.bind (run row36647Orientation.signs 2 0x91549564) = box36647_9_gram410_run0 :=
  box36647_9_gram410_run0_eq

private def box36647_9_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram410_run0 0 0 4 6 (-160793880264100) false).map Grid.toRows)
private def box36647_9_gram410_left : Option (Grid 11) := box36647_9_gram410_leftRows.map Grid.ofRows
private theorem box36647_9_gram410_left_eq : splitChild? row36647Orientation.signs box36647_9_gram410_run0 0 0 4 6 (-160793880264100) false = box36647_9_gram410_left := by decide +kernel

private def box36647_9_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram410_run0 0 0 4 6 (-160793880264100) true).map Grid.toRows)
private def box36647_9_gram410_right : Option (Grid 11) := box36647_9_gram410_rightRows.map Grid.ofRows
private theorem box36647_9_gram410_right_eq : splitChild? row36647Orientation.signs box36647_9_gram410_run0 0 0 4 6 (-160793880264100) true = box36647_9_gram410_right := by decide +kernel

private def box36647_9_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram410_left.bind (run row36647Orientation.signs 8 0x3120321085a9985480548041312085a981a98542a96182a961524051502121542165a964a4526152425121a64265619498649154615282a642a6a49686949564))).map Grid.toRows)
private def box36647_9_gram411_run0 : Option (Grid 11) := box36647_9_gram411_run0Rows.map Grid.ofRows
private theorem box36647_9_gram411_run0_eq : (box36647_9_gram410_left.bind (run row36647Orientation.signs 8 0x3120321085a9985480548041312085a981a98542a96182a961524051502121542165a964a4526152425121a64265619498649154615282a642a6a49686949564)) = box36647_9_gram411_run0 := by decide +kernel

private def box36647_9_gram411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram411_run0.bind (run row36647Orientation.signs 8 0x3120321085a9985480548041312085a981a98542a96182a961524051502121542165a964a4526152425121a642656194))).map Grid.toRows)
private def box36647_9_gram411_run8 : Option (Grid 11) := box36647_9_gram411_run8Rows.map Grid.ofRows
private theorem box36647_9_gram411_run8_eq : (box36647_9_gram411_run0.bind (run row36647Orientation.signs 8 0x3120321085a9985480548041312085a981a98542a96182a961524051502121542165a964a4526152425121a642656194)) = box36647_9_gram411_run8 := by decide +kernel

private def box36647_9_gram411_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram411_run8.bind (run row36647Orientation.signs 8 0x3120321085a9985480548041312085a981a98542a96182a96152405150212154))).map Grid.toRows)
private def box36647_9_gram411_run16 : Option (Grid 11) := box36647_9_gram411_run16Rows.map Grid.ofRows
private theorem box36647_9_gram411_run16_eq : (box36647_9_gram411_run8.bind (run row36647Orientation.signs 8 0x3120321085a9985480548041312085a981a98542a96182a96152405150212154)) = box36647_9_gram411_run16 := by decide +kernel

private def box36647_9_gram411_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram411_run16.bind (run row36647Orientation.signs 8 0x3120321085a9985480548041312085a9))).map Grid.toRows)
private def box36647_9_gram411_run24 : Option (Grid 11) := box36647_9_gram411_run24Rows.map Grid.ofRows
private theorem box36647_9_gram411_run24_eq : (box36647_9_gram411_run16.bind (run row36647Orientation.signs 8 0x3120321085a9985480548041312085a9)) = box36647_9_gram411_run24 := by decide +kernel

private theorem box36647_9_gram411_run : box36647_9_gram410_left.bind (run row36647Orientation.signs 32 0x3120321085a9985480548041312085a981a98542a96182a961524051502121542165a964a4526152425121a64265619498649154615282a642a6a49686949564) = box36647_9_gram411_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x3120321085a9985480548041312085a981a98542a96182a961524051502121542165a964a4526152425121a64265619498649154615282a642a6a49686949564 box36647_9_gram411_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x3120321085a9985480548041312085a981a98542a96182a961524051502121542165a964a4526152425121a642656194 box36647_9_gram411_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x3120321085a9985480548041312085a981a98542a96182a96152405150212154 box36647_9_gram411_run16_eq (box36647_9_gram411_run24_eq)))

private def box36647_9_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram411_run24 0 0 5 6 (160793880264098) false).map Grid.toRows)
private def box36647_9_gram411_left : Option (Grid 11) := box36647_9_gram411_leftRows.map Grid.ofRows
private theorem box36647_9_gram411_left_eq : splitChild? row36647Orientation.signs box36647_9_gram411_run24 0 0 5 6 (160793880264098) false = box36647_9_gram411_left := by decide +kernel

private def box36647_9_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram411_run24 0 0 5 6 (160793880264098) true).map Grid.toRows)
private def box36647_9_gram411_right : Option (Grid 11) := box36647_9_gram411_rightRows.map Grid.ofRows
private theorem box36647_9_gram411_right_eq : splitChild? row36647Orientation.signs box36647_9_gram411_run24 0 0 5 6 (160793880264098) true = box36647_9_gram411_right := by decide +kernel

private def box36647_9_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram411_left.bind (run row36647Orientation.signs 6 0x654265414265615464526152))).map Grid.toRows)
private def box36647_9_gram412_run0 : Option (Grid 11) := box36647_9_gram412_run0Rows.map Grid.ofRows
private theorem box36647_9_gram412_run0_eq : (box36647_9_gram411_left.bind (run row36647Orientation.signs 6 0x654265414265615464526152)) = box36647_9_gram412_run0 := by decide +kernel

private theorem box36647_9_gram412_run : box36647_9_gram411_left.bind (run row36647Orientation.signs 6 0x654265414265615464526152) = box36647_9_gram412_run0 :=
  box36647_9_gram412_run0_eq

def box36647_9_gram412 : Tree 11 := .close 6 0x654265414265615464526152
private theorem box36647_9_gram412_checked : box36647_9_gram412.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram411_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram412_run (by decide +kernel)

private def box36647_9_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram411_right.bind (run row36647Orientation.signs 8 0x40a84085a065a0848054a452a052605250424081812085a982a981a9a265426595649854506182303210))).map Grid.toRows)
private def box36647_9_gram413_run0 : Option (Grid 11) := box36647_9_gram413_run0Rows.map Grid.ofRows
private theorem box36647_9_gram413_run0_eq : (box36647_9_gram411_right.bind (run row36647Orientation.signs 8 0x40a84085a065a0848054a452a052605250424081812085a982a981a9a265426595649854506182303210)) = box36647_9_gram413_run0 := by decide +kernel

private def box36647_9_gram413_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram413_run0.bind (run row36647Orientation.signs 8 0x40a84085a065a0848054a452a052605250424081812085a982a9))).map Grid.toRows)
private def box36647_9_gram413_run8 : Option (Grid 11) := box36647_9_gram413_run8Rows.map Grid.ofRows
private theorem box36647_9_gram413_run8_eq : (box36647_9_gram413_run0.bind (run row36647Orientation.signs 8 0x40a84085a065a0848054a452a052605250424081812085a982a9)) = box36647_9_gram413_run8 := by decide +kernel

private def box36647_9_gram413_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram413_run8.bind (run row36647Orientation.signs 5 0x40a84085a065a0848054))).map Grid.toRows)
private def box36647_9_gram413_run16 : Option (Grid 11) := box36647_9_gram413_run16Rows.map Grid.ofRows
private theorem box36647_9_gram413_run16_eq : (box36647_9_gram413_run8.bind (run row36647Orientation.signs 5 0x40a84085a065a0848054)) = box36647_9_gram413_run16 := by decide +kernel

private theorem box36647_9_gram413_run : box36647_9_gram411_right.bind (run row36647Orientation.signs 21 0x40a84085a065a0848054a452a052605250424081812085a982a981a9a265426595649854506182303210) = box36647_9_gram413_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x40a84085a065a0848054a452a052605250424081812085a982a981a9a265426595649854506182303210 box36647_9_gram413_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x40a84085a065a0848054a452a052605250424081812085a982a9 box36647_9_gram413_run8_eq (box36647_9_gram413_run16_eq))

def box36647_9_gram413 : Tree 11 := .close 21 0x40a84085a065a0848054a452a052605250424081812085a982a981a9a265426595649854506182303210
private theorem box36647_9_gram413_checked : box36647_9_gram413.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram411_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram413_run (by decide +kernel)

def box36647_9_gram411 : Tree 11 := .split 32 0x3120321085a9985480548041312085a981a98542a96182a961524051502121542165a964a4526152425121a64265619498649154615282a642a6a49686949564 5 6 (160793880264098) box36647_9_gram412 box36647_9_gram413
private theorem box36647_9_gram411_checked : box36647_9_gram411.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram410_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram411_run box36647_9_gram411_left_eq box36647_9_gram411_right_eq box36647_9_gram412_checked box36647_9_gram413_checked

private def box36647_9_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram410_right.bind (run row36647Orientation.signs 7 0x52646452425142a621a6a4656194))).map Grid.toRows)
private def box36647_9_gram414_run0 : Option (Grid 11) := box36647_9_gram414_run0Rows.map Grid.ofRows
private theorem box36647_9_gram414_run0_eq : (box36647_9_gram410_right.bind (run row36647Orientation.signs 7 0x52646452425142a621a6a4656194)) = box36647_9_gram414_run0 := by decide +kernel

private theorem box36647_9_gram414_run : box36647_9_gram410_right.bind (run row36647Orientation.signs 7 0x52646452425142a621a6a4656194) = box36647_9_gram414_run0 :=
  box36647_9_gram414_run0_eq

def box36647_9_gram414 : Tree 11 := .close 7 0x52646452425142a621a6a4656194
private theorem box36647_9_gram414_checked : box36647_9_gram414.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram410_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram414_run (by decide +kernel)

def box36647_9_gram410 : Tree 11 := .split 2 0x91549564 4 6 (-160793880264100) box36647_9_gram411 box36647_9_gram414
private theorem box36647_9_gram410_checked : box36647_9_gram410.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram409_left = true :=
  Tree.checkToFrom_split_eq box36647_9_gram410_run box36647_9_gram410_left_eq box36647_9_gram410_right_eq box36647_9_gram411_checked box36647_9_gram414_checked

private def box36647_9_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram409_right.bind (run row36647Orientation.signs 8 0x615221a6615221a66194915461529564))).map Grid.toRows)
private def box36647_9_gram415_run0 : Option (Grid 11) := box36647_9_gram415_run0Rows.map Grid.ofRows
private theorem box36647_9_gram415_run0_eq : (box36647_9_gram409_right.bind (run row36647Orientation.signs 8 0x615221a6615221a66194915461529564)) = box36647_9_gram415_run0 := by decide +kernel

private theorem box36647_9_gram415_run : box36647_9_gram409_right.bind (run row36647Orientation.signs 8 0x615221a6615221a66194915461529564) = box36647_9_gram415_run0 :=
  box36647_9_gram415_run0_eq

private def box36647_9_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram415_run0 0 0 4 6 (-160793880264100) false).map Grid.toRows)
private def box36647_9_gram415_left : Option (Grid 11) := box36647_9_gram415_leftRows.map Grid.ofRows
private theorem box36647_9_gram415_left_eq : splitChild? row36647Orientation.signs box36647_9_gram415_run0 0 0 4 6 (-160793880264100) false = box36647_9_gram415_left := by decide +kernel

private def box36647_9_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_9_gram415_run0 0 0 4 6 (-160793880264100) true).map Grid.toRows)
private def box36647_9_gram415_right : Option (Grid 11) := box36647_9_gram415_rightRows.map Grid.ofRows
private theorem box36647_9_gram415_right_eq : splitChild? row36647Orientation.signs box36647_9_gram415_run0 0 0 4 6 (-160793880264100) true = box36647_9_gram415_right := by decide +kernel

private def box36647_9_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram415_left.bind (run row36647Orientation.signs 8 0x80414021812082a981a9429692768095a265926498542154905476929562654290424051502185a9429692642154a9614296925482546152425121a9429661949864915492a1a96185a682a68694a9649564))).map Grid.toRows)
private def box36647_9_gram416_run0 : Option (Grid 11) := box36647_9_gram416_run0Rows.map Grid.ofRows
private theorem box36647_9_gram416_run0_eq : (box36647_9_gram415_left.bind (run row36647Orientation.signs 8 0x80414021812082a981a9429692768095a265926498542154905476929562654290424051502185a9429692642154a9614296925482546152425121a9429661949864915492a1a96185a682a68694a9649564)) = box36647_9_gram416_run0 := by decide +kernel

private def box36647_9_gram416_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram416_run0.bind (run row36647Orientation.signs 8 0x80414021812082a981a9429692768095a265926498542154905476929562654290424051502185a9429692642154a9614296925482546152425121a9429661949864))).map Grid.toRows)
private def box36647_9_gram416_run8 : Option (Grid 11) := box36647_9_gram416_run8Rows.map Grid.ofRows
private theorem box36647_9_gram416_run8_eq : (box36647_9_gram416_run0.bind (run row36647Orientation.signs 8 0x80414021812082a981a9429692768095a265926498542154905476929562654290424051502185a9429692642154a9614296925482546152425121a9429661949864)) = box36647_9_gram416_run8 := by decide +kernel

private def box36647_9_gram416_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram416_run8.bind (run row36647Orientation.signs 8 0x80414021812082a981a9429692768095a265926498542154905476929562654290424051502185a9429692642154a9614296))).map Grid.toRows)
private def box36647_9_gram416_run16 : Option (Grid 11) := box36647_9_gram416_run16Rows.map Grid.ofRows
private theorem box36647_9_gram416_run16_eq : (box36647_9_gram416_run8.bind (run row36647Orientation.signs 8 0x80414021812082a981a9429692768095a265926498542154905476929562654290424051502185a9429692642154a9614296)) = box36647_9_gram416_run16 := by decide +kernel

private def box36647_9_gram416_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram416_run16.bind (run row36647Orientation.signs 8 0x80414021812082a981a9429692768095a26592649854215490547692956265429042))).map Grid.toRows)
private def box36647_9_gram416_run24 : Option (Grid 11) := box36647_9_gram416_run24Rows.map Grid.ofRows
private theorem box36647_9_gram416_run24_eq : (box36647_9_gram416_run16.bind (run row36647Orientation.signs 8 0x80414021812082a981a9429692768095a26592649854215490547692956265429042)) = box36647_9_gram416_run24 := by decide +kernel

private def box36647_9_gram416_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram416_run24.bind (run row36647Orientation.signs 8 0x80414021812082a981a9429692768095a265))).map Grid.toRows)
private def box36647_9_gram416_run32 : Option (Grid 11) := box36647_9_gram416_run32Rows.map Grid.ofRows
private theorem box36647_9_gram416_run32_eq : (box36647_9_gram416_run24.bind (run row36647Orientation.signs 8 0x80414021812082a981a9429692768095a265)) = box36647_9_gram416_run32 := by decide +kernel

private def box36647_9_gram416_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram416_run32.bind (run row36647Orientation.signs 1 0x8041))).map Grid.toRows)
private def box36647_9_gram416_run40 : Option (Grid 11) := box36647_9_gram416_run40Rows.map Grid.ofRows
private theorem box36647_9_gram416_run40_eq : (box36647_9_gram416_run32.bind (run row36647Orientation.signs 1 0x8041)) = box36647_9_gram416_run40 := by decide +kernel

private theorem box36647_9_gram416_run : box36647_9_gram415_left.bind (run row36647Orientation.signs 41 0x80414021812082a981a9429692768095a265926498542154905476929562654290424051502185a9429692642154a9614296925482546152425121a9429661949864915492a1a96185a682a68694a9649564) = box36647_9_gram416_run40 :=
  run_from_eq row36647Orientation.signs 8 33 0x80414021812082a981a9429692768095a265926498542154905476929562654290424051502185a9429692642154a9614296925482546152425121a9429661949864915492a1a96185a682a68694a9649564 box36647_9_gram416_run0_eq (run_from_eq row36647Orientation.signs 8 25 0x80414021812082a981a9429692768095a265926498542154905476929562654290424051502185a9429692642154a9614296925482546152425121a9429661949864 box36647_9_gram416_run8_eq (run_from_eq row36647Orientation.signs 8 17 0x80414021812082a981a9429692768095a265926498542154905476929562654290424051502185a9429692642154a9614296 box36647_9_gram416_run16_eq (run_from_eq row36647Orientation.signs 8 9 0x80414021812082a981a9429692768095a26592649854215490547692956265429042 box36647_9_gram416_run24_eq (run_from_eq row36647Orientation.signs 8 1 0x80414021812082a981a9429692768095a265 box36647_9_gram416_run32_eq (box36647_9_gram416_run40_eq)))))

def box36647_9_gram416 : Tree 11 := .close 41 0x80414021812082a981a9429692768095a265926498542154905476929562654290424051502185a9429692642154a9614296925482546152425121a9429661949864915492a1a96185a682a68694a9649564
private theorem box36647_9_gram416_checked : box36647_9_gram416.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram415_left = true :=
  Tree.checkToFrom_close_eq box36647_9_gram416_run (by decide +kernel)

private def box36647_9_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_9_gram415_right.bind (run row36647Orientation.signs 7 0x52646542425142a621a6a4656194))).map Grid.toRows)
private def box36647_9_gram417_run0 : Option (Grid 11) := box36647_9_gram417_run0Rows.map Grid.ofRows
private theorem box36647_9_gram417_run0_eq : (box36647_9_gram415_right.bind (run row36647Orientation.signs 7 0x52646542425142a621a6a4656194)) = box36647_9_gram417_run0 := by decide +kernel

private theorem box36647_9_gram417_run : box36647_9_gram415_right.bind (run row36647Orientation.signs 7 0x52646542425142a621a6a4656194) = box36647_9_gram417_run0 :=
  box36647_9_gram417_run0_eq

def box36647_9_gram417 : Tree 11 := .close 7 0x52646542425142a621a6a4656194
private theorem box36647_9_gram417_checked : box36647_9_gram417.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram415_right = true :=
  Tree.checkToFrom_close_eq box36647_9_gram417_run (by decide +kernel)

def box36647_9_gram415 : Tree 11 := .split 8 0x615221a6615221a66194915461529564 4 6 (-160793880264100) box36647_9_gram416 box36647_9_gram417
private theorem box36647_9_gram415_checked : box36647_9_gram415.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram409_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram415_run box36647_9_gram415_left_eq box36647_9_gram415_right_eq box36647_9_gram416_checked box36647_9_gram417_checked

def box36647_9_gram409 : Tree 11 := .split 0 0x0 4 5 (35052199176743) box36647_9_gram410 box36647_9_gram415
private theorem box36647_9_gram409_checked : box36647_9_gram409.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram393_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram409_run box36647_9_gram409_left_eq box36647_9_gram409_right_eq box36647_9_gram410_checked box36647_9_gram415_checked

def box36647_9_gram393 : Tree 11 := .split 0 0x0 4 6 (-173368048372835) box36647_9_gram394 box36647_9_gram409
theorem box36647_9_gram393_checked : box36647_9_gram393.checkToFrom row36647Orientation.signs (fun _ => false) box36647_9_gram357_right = true :=
  Tree.checkToFrom_split_eq box36647_9_gram393_run box36647_9_gram393_left_eq box36647_9_gram393_right_eq box36647_9_gram394_checked box36647_9_gram409_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
