module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box00.Bounds

/-! # Gram checks for row 36647 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_0_gram147_run : box36647_0_gram103_right.bind (run row36647Orientation.signs 0 0x0) = box36647_0_gram103_right :=
  run_from_zero row36647Orientation.signs 0 box36647_0_gram103_right

private def box36647_0_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram103_right 0 0 4 6 (-116609310415178) false).map Grid.toRows)
private def box36647_0_gram147_left : Option (Grid 11) := box36647_0_gram147_leftRows.map Grid.ofRows
private theorem box36647_0_gram147_left_eq : splitChild? row36647Orientation.signs box36647_0_gram103_right 0 0 4 6 (-116609310415178) false = box36647_0_gram147_left := by decide +kernel

private def box36647_0_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram103_right 0 0 4 6 (-116609310415178) true).map Grid.toRows)
private def box36647_0_gram147_right : Option (Grid 11) := box36647_0_gram147_rightRows.map Grid.ofRows
private theorem box36647_0_gram147_right_eq : splitChild? row36647Orientation.signs box36647_0_gram103_right 0 0 4 6 (-116609310415178) true = box36647_0_gram147_right := by decide +kernel

private theorem box36647_0_gram148_run : box36647_0_gram147_left.bind (run row36647Orientation.signs 0 0x0) = box36647_0_gram147_left :=
  run_from_zero row36647Orientation.signs 0 box36647_0_gram147_left

private def box36647_0_gram148_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram147_left 0 0 5 6 (168634836135957) false).map Grid.toRows)
private def box36647_0_gram148_left : Option (Grid 11) := box36647_0_gram148_leftRows.map Grid.ofRows
private theorem box36647_0_gram148_left_eq : splitChild? row36647Orientation.signs box36647_0_gram147_left 0 0 5 6 (168634836135957) false = box36647_0_gram148_left := by decide +kernel

private def box36647_0_gram148_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram147_left 0 0 5 6 (168634836135957) true).map Grid.toRows)
private def box36647_0_gram148_right : Option (Grid 11) := box36647_0_gram148_rightRows.map Grid.ofRows
private theorem box36647_0_gram148_right_eq : splitChild? row36647Orientation.signs box36647_0_gram147_left 0 0 5 6 (168634836135957) true = box36647_0_gram148_right := by decide +kernel

private def box36647_0_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram148_left.bind (run row36647Orientation.signs 6 0x98644265615242a621a5a265))).map Grid.toRows)
private def box36647_0_gram149_run0 : Option (Grid 11) := box36647_0_gram149_run0Rows.map Grid.ofRows
private theorem box36647_0_gram149_run0_eq : (box36647_0_gram148_left.bind (run row36647Orientation.signs 6 0x98644265615242a621a5a265)) = box36647_0_gram149_run0 := by decide +kernel

private theorem box36647_0_gram149_run : box36647_0_gram148_left.bind (run row36647Orientation.signs 6 0x98644265615242a621a5a265) = box36647_0_gram149_run0 :=
  box36647_0_gram149_run0_eq

private def box36647_0_gram149_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram149_run0 0 0 4 5 (12558258973617) false).map Grid.toRows)
private def box36647_0_gram149_left : Option (Grid 11) := box36647_0_gram149_leftRows.map Grid.ofRows
private theorem box36647_0_gram149_left_eq : splitChild? row36647Orientation.signs box36647_0_gram149_run0 0 0 4 5 (12558258973617) false = box36647_0_gram149_left := by decide +kernel

private def box36647_0_gram149_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram149_run0 0 0 4 5 (12558258973617) true).map Grid.toRows)
private def box36647_0_gram149_right : Option (Grid 11) := box36647_0_gram149_rightRows.map Grid.ofRows
private theorem box36647_0_gram149_right_eq : splitChild? row36647Orientation.signs box36647_0_gram149_run0 0 0 4 5 (12558258973617) true = box36647_0_gram149_right := by decide +kernel

private def box36647_0_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram149_left.bind (run row36647Orientation.signs 8 0xa8618631816031606384816460546372605286a1806150613210216586a481946194916460546152605250424051312043a8a4654265216561949154215442515041))).map Grid.toRows)
private def box36647_0_gram150_run0 : Option (Grid 11) := box36647_0_gram150_run0Rows.map Grid.ofRows
private theorem box36647_0_gram150_run0_eq : (box36647_0_gram149_left.bind (run row36647Orientation.signs 8 0xa8618631816031606384816460546372605286a1806150613210216586a481946194916460546152605250424051312043a8a4654265216561949154215442515041)) = box36647_0_gram150_run0 := by decide +kernel

private def box36647_0_gram150_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram150_run0.bind (run row36647Orientation.signs 8 0xa8618631816031606384816460546372605286a1806150613210216586a481946194916460546152605250424051312043a8))).map Grid.toRows)
private def box36647_0_gram150_run8 : Option (Grid 11) := box36647_0_gram150_run8Rows.map Grid.ofRows
private theorem box36647_0_gram150_run8_eq : (box36647_0_gram150_run0.bind (run row36647Orientation.signs 8 0xa8618631816031606384816460546372605286a1806150613210216586a481946194916460546152605250424051312043a8)) = box36647_0_gram150_run8 := by decide +kernel

private def box36647_0_gram150_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram150_run8.bind (run row36647Orientation.signs 8 0xa8618631816031606384816460546372605286a1806150613210216586a481946194))).map Grid.toRows)
private def box36647_0_gram150_run16 : Option (Grid 11) := box36647_0_gram150_run16Rows.map Grid.ofRows
private theorem box36647_0_gram150_run16_eq : (box36647_0_gram150_run8.bind (run row36647Orientation.signs 8 0xa8618631816031606384816460546372605286a1806150613210216586a481946194)) = box36647_0_gram150_run16 := by decide +kernel

private def box36647_0_gram150_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram150_run16.bind (run row36647Orientation.signs 8 0xa86186318160316063848164605463726052))).map Grid.toRows)
private def box36647_0_gram150_run24 : Option (Grid 11) := box36647_0_gram150_run24Rows.map Grid.ofRows
private theorem box36647_0_gram150_run24_eq : (box36647_0_gram150_run16.bind (run row36647Orientation.signs 8 0xa86186318160316063848164605463726052)) = box36647_0_gram150_run24 := by decide +kernel

private def box36647_0_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram150_run24.bind (run row36647Orientation.signs 1 0xa861))).map Grid.toRows)
private def box36647_0_gram150_run32 : Option (Grid 11) := box36647_0_gram150_run32Rows.map Grid.ofRows
private theorem box36647_0_gram150_run32_eq : (box36647_0_gram150_run24.bind (run row36647Orientation.signs 1 0xa861)) = box36647_0_gram150_run32 := by decide +kernel

private theorem box36647_0_gram150_run : box36647_0_gram149_left.bind (run row36647Orientation.signs 33 0xa8618631816031606384816460546372605286a1806150613210216586a481946194916460546152605250424051312043a8a4654265216561949154215442515041) = box36647_0_gram150_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0xa8618631816031606384816460546372605286a1806150613210216586a481946194916460546152605250424051312043a8a4654265216561949154215442515041 box36647_0_gram150_run0_eq (run_from_eq row36647Orientation.signs 8 17 0xa8618631816031606384816460546372605286a1806150613210216586a481946194916460546152605250424051312043a8 box36647_0_gram150_run8_eq (run_from_eq row36647Orientation.signs 8 9 0xa8618631816031606384816460546372605286a1806150613210216586a481946194 box36647_0_gram150_run16_eq (run_from_eq row36647Orientation.signs 8 1 0xa86186318160316063848164605463726052 box36647_0_gram150_run24_eq (box36647_0_gram150_run32_eq))))

def box36647_0_gram150 : Tree 11 := .close 33 0xa8618631816031606384816460546372605286a1806150613210216586a481946194916460546152605250424051312043a8a4654265216561949154215442515041
private theorem box36647_0_gram150_checked : box36647_0_gram150.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram149_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram150_run (by decide +kernel)

private def box36647_0_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram149_right.bind (run row36647Orientation.signs 2 0x65424251))).map Grid.toRows)
private def box36647_0_gram151_run0 : Option (Grid 11) := box36647_0_gram151_run0Rows.map Grid.ofRows
private theorem box36647_0_gram151_run0_eq : (box36647_0_gram149_right.bind (run row36647Orientation.signs 2 0x65424251)) = box36647_0_gram151_run0 := by decide +kernel

private theorem box36647_0_gram151_run : box36647_0_gram149_right.bind (run row36647Orientation.signs 2 0x65424251) = box36647_0_gram151_run0 :=
  box36647_0_gram151_run0_eq

def box36647_0_gram151 : Tree 11 := .close 2 0x65424251
private theorem box36647_0_gram151_checked : box36647_0_gram151.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram149_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram151_run (by decide +kernel)

def box36647_0_gram149 : Tree 11 := .split 6 0x98644265615242a621a5a265 4 5 (12558258973617) box36647_0_gram150 box36647_0_gram151
private theorem box36647_0_gram149_checked : box36647_0_gram149.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram148_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram149_run box36647_0_gram149_left_eq box36647_0_gram149_right_eq box36647_0_gram150_checked box36647_0_gram151_checked

private def box36647_0_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram148_right.bind (run row36647Orientation.signs 4 0x429621a5a2657652))).map Grid.toRows)
private def box36647_0_gram152_run0 : Option (Grid 11) := box36647_0_gram152_run0Rows.map Grid.ofRows
private theorem box36647_0_gram152_run0_eq : (box36647_0_gram148_right.bind (run row36647Orientation.signs 4 0x429621a5a2657652)) = box36647_0_gram152_run0 := by decide +kernel

private theorem box36647_0_gram152_run : box36647_0_gram148_right.bind (run row36647Orientation.signs 4 0x429621a5a2657652) = box36647_0_gram152_run0 :=
  box36647_0_gram152_run0_eq

private def box36647_0_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram152_run0 0 0 4 5 (12558258973617) false).map Grid.toRows)
private def box36647_0_gram152_left : Option (Grid 11) := box36647_0_gram152_leftRows.map Grid.ofRows
private theorem box36647_0_gram152_left_eq : splitChild? row36647Orientation.signs box36647_0_gram152_run0 0 0 4 5 (12558258973617) false = box36647_0_gram152_left := by decide +kernel

private def box36647_0_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram152_run0 0 0 4 5 (12558258973617) true).map Grid.toRows)
private def box36647_0_gram152_right : Option (Grid 11) := box36647_0_gram152_rightRows.map Grid.ofRows
private theorem box36647_0_gram152_right_eq : splitChild? row36647Orientation.signs box36647_0_gram152_run0 0 0 4 5 (12558258973617) true = box36647_0_gram152_right := by decide +kernel

private def box36647_0_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram152_left.bind (run row36647Orientation.signs 8 0x21549041a46542659154425140515041))).map Grid.toRows)
private def box36647_0_gram153_run0 : Option (Grid 11) := box36647_0_gram153_run0Rows.map Grid.ofRows
private theorem box36647_0_gram153_run0_eq : (box36647_0_gram152_left.bind (run row36647Orientation.signs 8 0x21549041a46542659154425140515041)) = box36647_0_gram153_run0 := by decide +kernel

private theorem box36647_0_gram153_run : box36647_0_gram152_left.bind (run row36647Orientation.signs 8 0x21549041a46542659154425140515041) = box36647_0_gram153_run0 :=
  box36647_0_gram153_run0_eq

private def box36647_0_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram153_run0 0 0 4 6 (-129615691845373) false).map Grid.toRows)
private def box36647_0_gram153_left : Option (Grid 11) := box36647_0_gram153_leftRows.map Grid.ofRows
private theorem box36647_0_gram153_left_eq : splitChild? row36647Orientation.signs box36647_0_gram153_run0 0 0 4 6 (-129615691845373) false = box36647_0_gram153_left := by decide +kernel

private def box36647_0_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram153_run0 0 0 4 6 (-129615691845373) true).map Grid.toRows)
private def box36647_0_gram153_right : Option (Grid 11) := box36647_0_gram153_rightRows.map Grid.ofRows
private theorem box36647_0_gram153_right_eq : splitChild? row36647Orientation.signs box36647_0_gram153_run0 0 0 4 6 (-129615691845373) true = box36647_0_gram153_right := by decide +kernel

private def box36647_0_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram153_left.bind (run row36647Orientation.signs 7 0x86a4a964986482a6a46586a46194))).map Grid.toRows)
private def box36647_0_gram154_run0 : Option (Grid 11) := box36647_0_gram154_run0Rows.map Grid.ofRows
private theorem box36647_0_gram154_run0_eq : (box36647_0_gram153_left.bind (run row36647Orientation.signs 7 0x86a4a964986482a6a46586a46194)) = box36647_0_gram154_run0 := by decide +kernel

private theorem box36647_0_gram154_run : box36647_0_gram153_left.bind (run row36647Orientation.signs 7 0x86a4a964986482a6a46586a46194) = box36647_0_gram154_run0 :=
  box36647_0_gram154_run0_eq

private def box36647_0_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram154_run0 0 0 5 6 (181641217566152) false).map Grid.toRows)
private def box36647_0_gram154_left : Option (Grid 11) := box36647_0_gram154_leftRows.map Grid.ofRows
private theorem box36647_0_gram154_left_eq : splitChild? row36647Orientation.signs box36647_0_gram154_run0 0 0 5 6 (181641217566152) false = box36647_0_gram154_left := by decide +kernel

private def box36647_0_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram154_run0 0 0 5 6 (181641217566152) true).map Grid.toRows)
private def box36647_0_gram154_right : Option (Grid 11) := box36647_0_gram154_rightRows.map Grid.ofRows
private theorem box36647_0_gram154_right_eq : splitChild? row36647Orientation.signs box36647_0_gram154_run0 0 0 5 6 (181641217566152) true = box36647_0_gram154_right := by decide +kernel

private def box36647_0_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram154_left.bind (run row36647Orientation.signs 8 0x85418120821085a982a981a985a692a68096a9649864816492549054605461526052504286a190514051a465a26542652165819461949564916450626152))).map Grid.toRows)
private def box36647_0_gram155_run0 : Option (Grid 11) := box36647_0_gram155_run0Rows.map Grid.ofRows
private theorem box36647_0_gram155_run0_eq : (box36647_0_gram154_left.bind (run row36647Orientation.signs 8 0x85418120821085a982a981a985a692a68096a9649864816492549054605461526052504286a190514051a465a26542652165819461949564916450626152)) = box36647_0_gram155_run0 := by decide +kernel

private def box36647_0_gram155_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram155_run0.bind (run row36647Orientation.signs 8 0x85418120821085a982a981a985a692a68096a9649864816492549054605461526052504286a190514051a465a265))).map Grid.toRows)
private def box36647_0_gram155_run8 : Option (Grid 11) := box36647_0_gram155_run8Rows.map Grid.ofRows
private theorem box36647_0_gram155_run8_eq : (box36647_0_gram155_run0.bind (run row36647Orientation.signs 8 0x85418120821085a982a981a985a692a68096a9649864816492549054605461526052504286a190514051a465a265)) = box36647_0_gram155_run8 := by decide +kernel

private def box36647_0_gram155_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram155_run8.bind (run row36647Orientation.signs 8 0x85418120821085a982a981a985a692a68096a96498648164925490546054))).map Grid.toRows)
private def box36647_0_gram155_run16 : Option (Grid 11) := box36647_0_gram155_run16Rows.map Grid.ofRows
private theorem box36647_0_gram155_run16_eq : (box36647_0_gram155_run8.bind (run row36647Orientation.signs 8 0x85418120821085a982a981a985a692a68096a96498648164925490546054)) = box36647_0_gram155_run16 := by decide +kernel

private def box36647_0_gram155_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram155_run16.bind (run row36647Orientation.signs 7 0x85418120821085a982a981a985a6))).map Grid.toRows)
private def box36647_0_gram155_run24 : Option (Grid 11) := box36647_0_gram155_run24Rows.map Grid.ofRows
private theorem box36647_0_gram155_run24_eq : (box36647_0_gram155_run16.bind (run row36647Orientation.signs 7 0x85418120821085a982a981a985a6)) = box36647_0_gram155_run24 := by decide +kernel

private theorem box36647_0_gram155_run : box36647_0_gram154_left.bind (run row36647Orientation.signs 31 0x85418120821085a982a981a985a692a68096a9649864816492549054605461526052504286a190514051a465a26542652165819461949564916450626152) = box36647_0_gram155_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0x85418120821085a982a981a985a692a68096a9649864816492549054605461526052504286a190514051a465a26542652165819461949564916450626152 box36647_0_gram155_run0_eq (run_from_eq row36647Orientation.signs 8 15 0x85418120821085a982a981a985a692a68096a9649864816492549054605461526052504286a190514051a465a265 box36647_0_gram155_run8_eq (run_from_eq row36647Orientation.signs 8 7 0x85418120821085a982a981a985a692a68096a96498648164925490546054 box36647_0_gram155_run16_eq (box36647_0_gram155_run24_eq)))

def box36647_0_gram155 : Tree 11 := .close 31 0x85418120821085a982a981a985a692a68096a9649864816492549054605461526052504286a190514051a465a26542652165819461949564916450626152
private theorem box36647_0_gram155_checked : box36647_0_gram155.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram154_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram155_run (by decide +kernel)

private def box36647_0_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram154_right.bind (run row36647Orientation.signs 8 0xa4828210421082a981a992a6809540959085a9649854915490545042405185a985a6a465a2654265956450626052))).map Grid.toRows)
private def box36647_0_gram156_run0 : Option (Grid 11) := box36647_0_gram156_run0Rows.map Grid.ofRows
private theorem box36647_0_gram156_run0_eq : (box36647_0_gram154_right.bind (run row36647Orientation.signs 8 0xa4828210421082a981a992a6809540959085a9649854915490545042405185a985a6a465a2654265956450626052)) = box36647_0_gram156_run0 := by decide +kernel

private def box36647_0_gram156_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram156_run0.bind (run row36647Orientation.signs 8 0xa4828210421082a981a992a6809540959085a96498549154905450424051))).map Grid.toRows)
private def box36647_0_gram156_run8 : Option (Grid 11) := box36647_0_gram156_run8Rows.map Grid.ofRows
private theorem box36647_0_gram156_run8_eq : (box36647_0_gram156_run0.bind (run row36647Orientation.signs 8 0xa4828210421082a981a992a6809540959085a96498549154905450424051)) = box36647_0_gram156_run8 := by decide +kernel

private def box36647_0_gram156_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram156_run8.bind (run row36647Orientation.signs 7 0xa4828210421082a981a992a68095))).map Grid.toRows)
private def box36647_0_gram156_run16 : Option (Grid 11) := box36647_0_gram156_run16Rows.map Grid.ofRows
private theorem box36647_0_gram156_run16_eq : (box36647_0_gram156_run8.bind (run row36647Orientation.signs 7 0xa4828210421082a981a992a68095)) = box36647_0_gram156_run16 := by decide +kernel

private theorem box36647_0_gram156_run : box36647_0_gram154_right.bind (run row36647Orientation.signs 23 0xa4828210421082a981a992a6809540959085a9649854915490545042405185a985a6a465a2654265956450626052) = box36647_0_gram156_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0xa4828210421082a981a992a6809540959085a9649854915490545042405185a985a6a465a2654265956450626052 box36647_0_gram156_run0_eq (run_from_eq row36647Orientation.signs 8 7 0xa4828210421082a981a992a6809540959085a96498549154905450424051 box36647_0_gram156_run8_eq (box36647_0_gram156_run16_eq))

def box36647_0_gram156 : Tree 11 := .close 23 0xa4828210421082a981a992a6809540959085a9649854915490545042405185a985a6a465a2654265956450626052
private theorem box36647_0_gram156_checked : box36647_0_gram156.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram154_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram156_run (by decide +kernel)

def box36647_0_gram154 : Tree 11 := .split 7 0x86a4a964986482a6a46586a46194 5 6 (181641217566152) box36647_0_gram155 box36647_0_gram156
private theorem box36647_0_gram154_checked : box36647_0_gram154.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram153_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram154_run box36647_0_gram154_left_eq box36647_0_gram154_right_eq box36647_0_gram155_checked box36647_0_gram156_checked

private def box36647_0_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram153_right.bind (run row36647Orientation.signs 5 0x65424210405150424265))).map Grid.toRows)
private def box36647_0_gram157_run0 : Option (Grid 11) := box36647_0_gram157_run0Rows.map Grid.ofRows
private theorem box36647_0_gram157_run0_eq : (box36647_0_gram153_right.bind (run row36647Orientation.signs 5 0x65424210405150424265)) = box36647_0_gram157_run0 := by decide +kernel

private theorem box36647_0_gram157_run : box36647_0_gram153_right.bind (run row36647Orientation.signs 5 0x65424210405150424265) = box36647_0_gram157_run0 :=
  box36647_0_gram157_run0_eq

def box36647_0_gram157 : Tree 11 := .close 5 0x65424210405150424265
private theorem box36647_0_gram157_checked : box36647_0_gram157.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram153_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram157_run (by decide +kernel)

def box36647_0_gram153 : Tree 11 := .split 8 0x21549041a46542659154425140515041 4 6 (-129615691845373) box36647_0_gram154 box36647_0_gram157
private theorem box36647_0_gram153_checked : box36647_0_gram153.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram152_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram153_run box36647_0_gram153_left_eq box36647_0_gram153_right_eq box36647_0_gram154_checked box36647_0_gram157_checked

private def box36647_0_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram152_right.bind (run row36647Orientation.signs 8 0x62546542427674957694956474624251))).map Grid.toRows)
private def box36647_0_gram158_run0 : Option (Grid 11) := box36647_0_gram158_run0Rows.map Grid.ofRows
private theorem box36647_0_gram158_run0_eq : (box36647_0_gram152_right.bind (run row36647Orientation.signs 8 0x62546542427674957694956474624251)) = box36647_0_gram158_run0 := by decide +kernel

private theorem box36647_0_gram158_run : box36647_0_gram152_right.bind (run row36647Orientation.signs 8 0x62546542427674957694956474624251) = box36647_0_gram158_run0 :=
  box36647_0_gram158_run0_eq

def box36647_0_gram158 : Tree 11 := .close 8 0x62546542427674957694956474624251
private theorem box36647_0_gram158_checked : box36647_0_gram158.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram152_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram158_run (by decide +kernel)

def box36647_0_gram152 : Tree 11 := .split 4 0x429621a5a2657652 4 5 (12558258973617) box36647_0_gram153 box36647_0_gram158
private theorem box36647_0_gram152_checked : box36647_0_gram152.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram148_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram152_run box36647_0_gram152_left_eq box36647_0_gram152_right_eq box36647_0_gram153_checked box36647_0_gram158_checked

def box36647_0_gram148 : Tree 11 := .split 0 0x0 5 6 (168634836135957) box36647_0_gram149 box36647_0_gram152
private theorem box36647_0_gram148_checked : box36647_0_gram148.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram147_left = true :=
  Tree.checkToFrom_split_eq box36647_0_gram148_run box36647_0_gram148_left_eq box36647_0_gram148_right_eq box36647_0_gram149_checked box36647_0_gram152_checked

private def box36647_0_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram147_right.bind (run row36647Orientation.signs 1 0x4296))).map Grid.toRows)
private def box36647_0_gram159_run0 : Option (Grid 11) := box36647_0_gram159_run0Rows.map Grid.ofRows
private theorem box36647_0_gram159_run0_eq : (box36647_0_gram147_right.bind (run row36647Orientation.signs 1 0x4296)) = box36647_0_gram159_run0 := by decide +kernel

private theorem box36647_0_gram159_run : box36647_0_gram147_right.bind (run row36647Orientation.signs 1 0x4296) = box36647_0_gram159_run0 :=
  box36647_0_gram159_run0_eq

private def box36647_0_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram159_run0 0 0 5 6 (168634836135957) false).map Grid.toRows)
private def box36647_0_gram159_left : Option (Grid 11) := box36647_0_gram159_leftRows.map Grid.ofRows
private theorem box36647_0_gram159_left_eq : splitChild? row36647Orientation.signs box36647_0_gram159_run0 0 0 5 6 (168634836135957) false = box36647_0_gram159_left := by decide +kernel

private def box36647_0_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram159_run0 0 0 5 6 (168634836135957) true).map Grid.toRows)
private def box36647_0_gram159_right : Option (Grid 11) := box36647_0_gram159_rightRows.map Grid.ofRows
private theorem box36647_0_gram159_right_eq : splitChild? row36647Orientation.signs box36647_0_gram159_run0 0 0 5 6 (168634836135957) true = box36647_0_gram159_right := by decide +kernel

private def box36647_0_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram159_left.bind (run row36647Orientation.signs 7 0x6542421040512150504240514265))).map Grid.toRows)
private def box36647_0_gram160_run0 : Option (Grid 11) := box36647_0_gram160_run0Rows.map Grid.ofRows
private theorem box36647_0_gram160_run0_eq : (box36647_0_gram159_left.bind (run row36647Orientation.signs 7 0x6542421040512150504240514265)) = box36647_0_gram160_run0 := by decide +kernel

private theorem box36647_0_gram160_run : box36647_0_gram159_left.bind (run row36647Orientation.signs 7 0x6542421040512150504240514265) = box36647_0_gram160_run0 :=
  box36647_0_gram160_run0_eq

def box36647_0_gram160 : Tree 11 := .close 7 0x6542421040512150504240514265
private theorem box36647_0_gram160_checked : box36647_0_gram160.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram159_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram160_run (by decide +kernel)

private def box36647_0_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram159_right.bind (run row36647Orientation.signs 5 0x426542a621a5a465a265))).map Grid.toRows)
private def box36647_0_gram161_run0 : Option (Grid 11) := box36647_0_gram161_run0Rows.map Grid.ofRows
private theorem box36647_0_gram161_run0_eq : (box36647_0_gram159_right.bind (run row36647Orientation.signs 5 0x426542a621a5a465a265)) = box36647_0_gram161_run0 := by decide +kernel

private theorem box36647_0_gram161_run : box36647_0_gram159_right.bind (run row36647Orientation.signs 5 0x426542a621a5a465a265) = box36647_0_gram161_run0 :=
  box36647_0_gram161_run0_eq

private def box36647_0_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram161_run0 0 0 4 5 (12558258973617) false).map Grid.toRows)
private def box36647_0_gram161_left : Option (Grid 11) := box36647_0_gram161_leftRows.map Grid.ofRows
private theorem box36647_0_gram161_left_eq : splitChild? row36647Orientation.signs box36647_0_gram161_run0 0 0 4 5 (12558258973617) false = box36647_0_gram161_left := by decide +kernel

private def box36647_0_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_0_gram161_run0 0 0 4 5 (12558258973617) true).map Grid.toRows)
private def box36647_0_gram161_right : Option (Grid 11) := box36647_0_gram161_rightRows.map Grid.ofRows
private theorem box36647_0_gram161_right_eq : splitChild? row36647Orientation.signs box36647_0_gram161_run0 0 0 4 5 (12558258973617) true = box36647_0_gram161_right := by decide +kernel

private def box36647_0_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram161_left.bind (run row36647Orientation.signs 2 0x54624251))).map Grid.toRows)
private def box36647_0_gram162_run0 : Option (Grid 11) := box36647_0_gram162_run0Rows.map Grid.ofRows
private theorem box36647_0_gram162_run0_eq : (box36647_0_gram161_left.bind (run row36647Orientation.signs 2 0x54624251)) = box36647_0_gram162_run0 := by decide +kernel

private theorem box36647_0_gram162_run : box36647_0_gram161_left.bind (run row36647Orientation.signs 2 0x54624251) = box36647_0_gram162_run0 :=
  box36647_0_gram162_run0_eq

def box36647_0_gram162 : Tree 11 := .close 2 0x54624251
private theorem box36647_0_gram162_checked : box36647_0_gram162.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram161_left = true :=
  Tree.checkToFrom_close_eq box36647_0_gram162_run (by decide +kernel)

private def box36647_0_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_0_gram161_right.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_0_gram163_run0 : Option (Grid 11) := box36647_0_gram163_run0Rows.map Grid.ofRows
private theorem box36647_0_gram163_run0_eq : (box36647_0_gram161_right.bind (run row36647Orientation.signs 1 0x4251)) = box36647_0_gram163_run0 := by decide +kernel

private theorem box36647_0_gram163_run : box36647_0_gram161_right.bind (run row36647Orientation.signs 1 0x4251) = box36647_0_gram163_run0 :=
  box36647_0_gram163_run0_eq

def box36647_0_gram163 : Tree 11 := .close 1 0x4251
private theorem box36647_0_gram163_checked : box36647_0_gram163.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram161_right = true :=
  Tree.checkToFrom_close_eq box36647_0_gram163_run (by decide +kernel)

def box36647_0_gram161 : Tree 11 := .split 5 0x426542a621a5a465a265 4 5 (12558258973617) box36647_0_gram162 box36647_0_gram163
private theorem box36647_0_gram161_checked : box36647_0_gram161.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram159_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram161_run box36647_0_gram161_left_eq box36647_0_gram161_right_eq box36647_0_gram162_checked box36647_0_gram163_checked

def box36647_0_gram159 : Tree 11 := .split 1 0x4296 5 6 (168634836135957) box36647_0_gram160 box36647_0_gram161
private theorem box36647_0_gram159_checked : box36647_0_gram159.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram147_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram159_run box36647_0_gram159_left_eq box36647_0_gram159_right_eq box36647_0_gram160_checked box36647_0_gram161_checked

def box36647_0_gram147 : Tree 11 := .split 0 0x0 4 6 (-116609310415178) box36647_0_gram148 box36647_0_gram159
theorem box36647_0_gram147_checked : box36647_0_gram147.checkToFrom row36647Orientation.signs (fun _ => false) box36647_0_gram103_right = true :=
  Tree.checkToFrom_split_eq box36647_0_gram147_run box36647_0_gram147_left_eq box36647_0_gram147_right_eq box36647_0_gram148_checked box36647_0_gram159_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
