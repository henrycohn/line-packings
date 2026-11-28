module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box08.Bounds

/-! # Gram checks for row 27686 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_8_gram615_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram614_left.bind (run row27686Orientation.signs 2 0x87a175a1))).map Grid.toRows)
private def box27686_8_gram615_run0 : Option (Grid 12) := box27686_8_gram615_run0Rows.map Grid.ofRows
private theorem box27686_8_gram615_run0_eq : (box27686_8_gram614_left.bind (run row27686Orientation.signs 2 0x87a175a1)) = box27686_8_gram615_run0 := by decide +kernel

private theorem box27686_8_gram615_run : box27686_8_gram614_left.bind (run row27686Orientation.signs 2 0x87a175a1) = box27686_8_gram615_run0 :=
  box27686_8_gram615_run0_eq

private def box27686_8_gram615_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram615_run0 0 0 3 7 (97007395969161) false).map Grid.toRows)
private def box27686_8_gram615_left : Option (Grid 12) := box27686_8_gram615_leftRows.map Grid.ofRows
private theorem box27686_8_gram615_left_eq : splitChild? row27686Orientation.signs box27686_8_gram615_run0 0 0 3 7 (97007395969161) false = box27686_8_gram615_left := by decide +kernel

private def box27686_8_gram615_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram615_run0 0 0 3 7 (97007395969161) true).map Grid.toRows)
private def box27686_8_gram615_right : Option (Grid 12) := box27686_8_gram615_rightRows.map Grid.ofRows
private theorem box27686_8_gram615_right_eq : splitChild? row27686Orientation.signs box27686_8_gram615_run0 0 0 3 7 (97007395969161) true = box27686_8_gram615_right := by decide +kernel

private def box27686_8_gram616_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram615_left.bind (run row27686Orientation.signs 4 0x9783983080737031))).map Grid.toRows)
private def box27686_8_gram616_run0 : Option (Grid 12) := box27686_8_gram616_run0Rows.map Grid.ofRows
private theorem box27686_8_gram616_run0_eq : (box27686_8_gram615_left.bind (run row27686Orientation.signs 4 0x9783983080737031)) = box27686_8_gram616_run0 := by decide +kernel

private theorem box27686_8_gram616_run : box27686_8_gram615_left.bind (run row27686Orientation.signs 4 0x9783983080737031) = box27686_8_gram616_run0 :=
  box27686_8_gram616_run0_eq

private def box27686_8_gram616_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram616_run0 0 0 1 7 (-29626527727398) false).map Grid.toRows)
private def box27686_8_gram616_left : Option (Grid 12) := box27686_8_gram616_leftRows.map Grid.ofRows
private theorem box27686_8_gram616_left_eq : splitChild? row27686Orientation.signs box27686_8_gram616_run0 0 0 1 7 (-29626527727398) false = box27686_8_gram616_left := by decide +kernel

private def box27686_8_gram616_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram616_run0 0 0 1 7 (-29626527727398) true).map Grid.toRows)
private def box27686_8_gram616_right : Option (Grid 12) := box27686_8_gram616_rightRows.map Grid.ofRows
private theorem box27686_8_gram616_right_eq : splitChild? row27686Orientation.signs box27686_8_gram616_run0 0 0 1 7 (-29626527727398) true = box27686_8_gram616_right := by decide +kernel

private def box27686_8_gram617_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram616_left.bind (run row27686Orientation.signs 32 0xa871874184909840719491748193978391838173807387a1408184719841874190318490917481939783918391738173807387a14081847187418490917481939783817380739843914387a184a14371403184a08490983043a784a591748173a0738073a4715471a37143717031))).map Grid.toRows)
private def box27686_8_gram617_run0 : Option (Grid 12) := box27686_8_gram617_run0Rows.map Grid.ofRows
private theorem box27686_8_gram617_run0_eq : (box27686_8_gram616_left.bind (run row27686Orientation.signs 32 0xa871874184909840719491748193978391838173807387a1408184719841874190318490917481939783918391738173807387a14081847187418490917481939783817380739843914387a184a14371403184a08490983043a784a591748173a0738073a4715471a37143717031)) = box27686_8_gram617_run0 := by decide +kernel

private def box27686_8_gram617_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram617_run0.bind (run row27686Orientation.signs 23 0xa871874184909840719491748193978391838173807387a140818471984187419031849091748193978391839173))).map Grid.toRows)
private def box27686_8_gram617_run32 : Option (Grid 12) := box27686_8_gram617_run32Rows.map Grid.ofRows
private theorem box27686_8_gram617_run32_eq : (box27686_8_gram617_run0.bind (run row27686Orientation.signs 23 0xa871874184909840719491748193978391838173807387a140818471984187419031849091748193978391839173)) = box27686_8_gram617_run32 := by decide +kernel

private theorem box27686_8_gram617_run : box27686_8_gram616_left.bind (run row27686Orientation.signs 55 0xa871874184909840719491748193978391838173807387a1408184719841874190318490917481939783918391738173807387a14081847187418490917481939783817380739843914387a184a14371403184a08490983043a784a591748173a0738073a4715471a37143717031) = box27686_8_gram617_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xa871874184909840719491748193978391838173807387a1408184719841874190318490917481939783918391738173807387a14081847187418490917481939783817380739843914387a184a14371403184a08490983043a784a591748173a0738073a4715471a37143717031 box27686_8_gram617_run0_eq (box27686_8_gram617_run32_eq)

def box27686_8_gram617 : Tree 12 := .close 55 0xa871874184909840719491748193978391838173807387a1408184719841874190318490917481939783918391738173807387a14081847187418490917481939783817380739843914387a184a14371403184a08490983043a784a591748173a0738073a4715471a37143717031
private theorem box27686_8_gram617_checked : box27686_8_gram617.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram616_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram617_run (by decide +kernel)

private def box27686_8_gram618_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram616_right.bind (run row27686Orientation.signs 4 0x3270607276517031))).map Grid.toRows)
private def box27686_8_gram618_run0 : Option (Grid 12) := box27686_8_gram618_run0Rows.map Grid.ofRows
private theorem box27686_8_gram618_run0_eq : (box27686_8_gram616_right.bind (run row27686Orientation.signs 4 0x3270607276517031)) = box27686_8_gram618_run0 := by decide +kernel

private theorem box27686_8_gram618_run : box27686_8_gram616_right.bind (run row27686Orientation.signs 4 0x3270607276517031) = box27686_8_gram618_run0 :=
  box27686_8_gram618_run0_eq

private def box27686_8_gram618_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram618_run0 0 0 1 10 (76512878925347) false).map Grid.toRows)
private def box27686_8_gram618_left : Option (Grid 12) := box27686_8_gram618_leftRows.map Grid.ofRows
private theorem box27686_8_gram618_left_eq : splitChild? row27686Orientation.signs box27686_8_gram618_run0 0 0 1 10 (76512878925347) false = box27686_8_gram618_left := by decide +kernel

private def box27686_8_gram618_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram618_run0 0 0 1 10 (76512878925347) true).map Grid.toRows)
private def box27686_8_gram618_right : Option (Grid 12) := box27686_8_gram618_rightRows.map Grid.ofRows
private theorem box27686_8_gram618_right_eq : splitChild? row27686Orientation.signs box27686_8_gram618_run0 0 0 1 10 (76512878925347) true = box27686_8_gram618_right := by decide +kernel

private def box27686_8_gram619_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram618_left.bind (run row27686Orientation.signs 13 0x63208173607287a152738173765387a15371817387a175a16320))).map Grid.toRows)
private def box27686_8_gram619_run0 : Option (Grid 12) := box27686_8_gram619_run0Rows.map Grid.ofRows
private theorem box27686_8_gram619_run0_eq : (box27686_8_gram618_left.bind (run row27686Orientation.signs 13 0x63208173607287a152738173765387a15371817387a175a16320)) = box27686_8_gram619_run0 := by decide +kernel

private theorem box27686_8_gram619_run : box27686_8_gram618_left.bind (run row27686Orientation.signs 13 0x63208173607287a152738173765387a15371817387a175a16320) = box27686_8_gram619_run0 :=
  box27686_8_gram619_run0_eq

private def box27686_8_gram619_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram619_run0 0 0 3 7 (90982787705241) false).map Grid.toRows)
private def box27686_8_gram619_left : Option (Grid 12) := box27686_8_gram619_leftRows.map Grid.ofRows
private theorem box27686_8_gram619_left_eq : splitChild? row27686Orientation.signs box27686_8_gram619_run0 0 0 3 7 (90982787705241) false = box27686_8_gram619_left := by decide +kernel

private def box27686_8_gram619_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram619_run0 0 0 3 7 (90982787705241) true).map Grid.toRows)
private def box27686_8_gram619_right : Option (Grid 12) := box27686_8_gram619_rightRows.map Grid.ofRows
private theorem box27686_8_gram619_right_eq : splitChild? row27686Orientation.signs box27686_8_gram619_run0 0 0 3 7 (90982787705241) true = box27686_8_gram619_right := by decide +kernel

private def box27686_8_gram620_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram619_left.bind (run row27686Orientation.signs 21 0x52868675826585738273763287a1321063a886a5a6858573527381732173a65376536352a37153713270))).map Grid.toRows)
private def box27686_8_gram620_run0 : Option (Grid 12) := box27686_8_gram620_run0Rows.map Grid.ofRows
private theorem box27686_8_gram620_run0_eq : (box27686_8_gram619_left.bind (run row27686Orientation.signs 21 0x52868675826585738273763287a1321063a886a5a6858573527381732173a65376536352a37153713270)) = box27686_8_gram620_run0 := by decide +kernel

private theorem box27686_8_gram620_run : box27686_8_gram619_left.bind (run row27686Orientation.signs 21 0x52868675826585738273763287a1321063a886a5a6858573527381732173a65376536352a37153713270) = box27686_8_gram620_run0 :=
  box27686_8_gram620_run0_eq

def box27686_8_gram620 : Tree 12 := .close 21 0x52868675826585738273763287a1321063a886a5a6858573527381732173a65376536352a37153713270
private theorem box27686_8_gram620_checked : box27686_8_gram620.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram619_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram620_run (by decide +kernel)

private def box27686_8_gram621_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram619_right.bind (run row27686Orientation.signs 32 0x856286717621528686756175826585738273527381732173763287a185717621327063a886a561a5a685857381732173a653765363528571a371537170313270))).map Grid.toRows)
private def box27686_8_gram621_run0 : Option (Grid 12) := box27686_8_gram621_run0Rows.map Grid.ofRows
private theorem box27686_8_gram621_run0_eq : (box27686_8_gram619_right.bind (run row27686Orientation.signs 32 0x856286717621528686756175826585738273527381732173763287a185717621327063a886a561a5a685857381732173a653765363528571a371537170313270)) = box27686_8_gram621_run0 := by decide +kernel

private theorem box27686_8_gram621_run : box27686_8_gram619_right.bind (run row27686Orientation.signs 32 0x856286717621528686756175826585738273527381732173763287a185717621327063a886a561a5a685857381732173a653765363528571a371537170313270) = box27686_8_gram621_run0 :=
  box27686_8_gram621_run0_eq

def box27686_8_gram621 : Tree 12 := .close 32 0x856286717621528686756175826585738273527381732173763287a185717621327063a886a561a5a685857381732173a653765363528571a371537170313270
private theorem box27686_8_gram621_checked : box27686_8_gram621.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram619_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram621_run (by decide +kernel)

def box27686_8_gram619 : Tree 12 := .split 13 0x63208173607287a152738173765387a15371817387a175a16320 3 7 (90982787705241) box27686_8_gram620 box27686_8_gram621
private theorem box27686_8_gram619_checked : box27686_8_gram619.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram618_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram619_run box27686_8_gram619_left_eq box27686_8_gram619_right_eq box27686_8_gram620_checked box27686_8_gram621_checked

private def box27686_8_gram622_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram618_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_8_gram622_run0 : Option (Grid 12) := box27686_8_gram622_run0Rows.map Grid.ofRows
private theorem box27686_8_gram622_run0_eq : (box27686_8_gram618_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_8_gram622_run0 := by decide +kernel

private theorem box27686_8_gram622_run : box27686_8_gram618_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_8_gram622_run0 :=
  box27686_8_gram622_run0_eq

private def box27686_8_gram622_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram622_run0 0 0 3 7 (90982787705241) false).map Grid.toRows)
private def box27686_8_gram622_left : Option (Grid 12) := box27686_8_gram622_leftRows.map Grid.ofRows
private theorem box27686_8_gram622_left_eq : splitChild? row27686Orientation.signs box27686_8_gram622_run0 0 0 3 7 (90982787705241) false = box27686_8_gram622_left := by decide +kernel

private def box27686_8_gram622_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram622_run0 0 0 3 7 (90982787705241) true).map Grid.toRows)
private def box27686_8_gram622_right : Option (Grid 12) := box27686_8_gram622_rightRows.map Grid.ofRows
private theorem box27686_8_gram622_right_eq : splitChild? row27686Orientation.signs box27686_8_gram622_run0 0 0 3 7 (90982787705241) true = box27686_8_gram622_right := by decide +kernel

private def box27686_8_gram623_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram622_left.bind (run row27686Orientation.signs 32 0x817681a5768561758562763287a18671762163a886a561a5a685826585738273527381732173a65386537653635287a13270632085735273817387a1a371537170313270))).map Grid.toRows)
private def box27686_8_gram623_run0 : Option (Grid 12) := box27686_8_gram623_run0Rows.map Grid.ofRows
private theorem box27686_8_gram623_run0_eq : (box27686_8_gram622_left.bind (run row27686Orientation.signs 32 0x817681a5768561758562763287a18671762163a886a561a5a685826585738273527381732173a65386537653635287a13270632085735273817387a1a371537170313270)) = box27686_8_gram623_run0 := by decide +kernel

private def box27686_8_gram623_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram623_run0.bind (run row27686Orientation.signs 2 0x817681a5))).map Grid.toRows)
private def box27686_8_gram623_run32 : Option (Grid 12) := box27686_8_gram623_run32Rows.map Grid.ofRows
private theorem box27686_8_gram623_run32_eq : (box27686_8_gram623_run0.bind (run row27686Orientation.signs 2 0x817681a5)) = box27686_8_gram623_run32 := by decide +kernel

private theorem box27686_8_gram623_run : box27686_8_gram622_left.bind (run row27686Orientation.signs 34 0x817681a5768561758562763287a18671762163a886a561a5a685826585738273527381732173a65386537653635287a13270632085735273817387a1a371537170313270) = box27686_8_gram623_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x817681a5768561758562763287a18671762163a886a561a5a685826585738273527381732173a65386537653635287a13270632085735273817387a1a371537170313270 box27686_8_gram623_run0_eq (box27686_8_gram623_run32_eq)

def box27686_8_gram623 : Tree 12 := .close 34 0x817681a5768561758562763287a18671762163a886a561a5a685826585738273527381732173a65386537653635287a13270632085735273817387a1a371537170313270
private theorem box27686_8_gram623_checked : box27686_8_gram623.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram622_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram623_run (by decide +kernel)

private def box27686_8_gram624_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram622_right.bind (run row27686Orientation.signs 20 0x7062768160816175762161a521738073a6537653635287a1327063205273817387a1a37153717031))).map Grid.toRows)
private def box27686_8_gram624_run0 : Option (Grid 12) := box27686_8_gram624_run0Rows.map Grid.ofRows
private theorem box27686_8_gram624_run0_eq : (box27686_8_gram622_right.bind (run row27686Orientation.signs 20 0x7062768160816175762161a521738073a6537653635287a1327063205273817387a1a37153717031)) = box27686_8_gram624_run0 := by decide +kernel

private theorem box27686_8_gram624_run : box27686_8_gram622_right.bind (run row27686Orientation.signs 20 0x7062768160816175762161a521738073a6537653635287a1327063205273817387a1a37153717031) = box27686_8_gram624_run0 :=
  box27686_8_gram624_run0_eq

def box27686_8_gram624 : Tree 12 := .close 20 0x7062768160816175762161a521738073a6537653635287a1327063205273817387a1a37153717031
private theorem box27686_8_gram624_checked : box27686_8_gram624.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram622_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram624_run (by decide +kernel)

def box27686_8_gram622 : Tree 12 := .split 1 0x75a1 3 7 (90982787705241) box27686_8_gram623 box27686_8_gram624
private theorem box27686_8_gram622_checked : box27686_8_gram622.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram618_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram622_run box27686_8_gram622_left_eq box27686_8_gram622_right_eq box27686_8_gram623_checked box27686_8_gram624_checked

def box27686_8_gram618 : Tree 12 := .split 4 0x3270607276517031 1 10 (76512878925347) box27686_8_gram619 box27686_8_gram622
private theorem box27686_8_gram618_checked : box27686_8_gram618.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram616_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram618_run box27686_8_gram618_left_eq box27686_8_gram618_right_eq box27686_8_gram619_checked box27686_8_gram622_checked

def box27686_8_gram616 : Tree 12 := .split 4 0x9783983080737031 1 7 (-29626527727398) box27686_8_gram617 box27686_8_gram618
private theorem box27686_8_gram616_checked : box27686_8_gram616.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram615_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram616_run box27686_8_gram616_left_eq box27686_8_gram616_right_eq box27686_8_gram617_checked box27686_8_gram618_checked

private def box27686_8_gram625_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram615_right.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_8_gram625_run0 : Option (Grid 12) := box27686_8_gram625_run0Rows.map Grid.ofRows
private theorem box27686_8_gram625_run0_eq : (box27686_8_gram615_right.bind (run row27686Orientation.signs 1 0x9230)) = box27686_8_gram625_run0 := by decide +kernel

private theorem box27686_8_gram625_run : box27686_8_gram615_right.bind (run row27686Orientation.signs 1 0x9230) = box27686_8_gram625_run0 :=
  box27686_8_gram625_run0_eq

private def box27686_8_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram625_run0 0 0 1 7 (-29626527727398) false).map Grid.toRows)
private def box27686_8_gram625_left : Option (Grid 12) := box27686_8_gram625_leftRows.map Grid.ofRows
private theorem box27686_8_gram625_left_eq : splitChild? row27686Orientation.signs box27686_8_gram625_run0 0 0 1 7 (-29626527727398) false = box27686_8_gram625_left := by decide +kernel

private def box27686_8_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram625_run0 0 0 1 7 (-29626527727398) true).map Grid.toRows)
private def box27686_8_gram625_right : Option (Grid 12) := box27686_8_gram625_rightRows.map Grid.ofRows
private theorem box27686_8_gram625_right_eq : splitChild? row27686Orientation.signs box27686_8_gram625_run0 0 0 1 7 (-29626527727398) true = box27686_8_gram625_right := by decide +kernel

private def box27686_8_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram625_left.bind (run row27686Orientation.signs 32 0x807282b187a1b28170818271874180312180b19884a782a7b297b1977194917481749783918382738173807387a1b781874192a08490a980b1809840b098b193819381738073984387a140818471a27197418741903184909840b0a891748193b783978391838173217380739843914387a184a1a0814081437184a084903270983043a784a5a2738173a073807387a1a4715471a3717031))).map Grid.toRows)
private def box27686_8_gram626_run0 : Option (Grid 12) := box27686_8_gram626_run0Rows.map Grid.ofRows
private theorem box27686_8_gram626_run0_eq : (box27686_8_gram625_left.bind (run row27686Orientation.signs 32 0x807282b187a1b28170818271874180312180b19884a782a7b297b1977194917481749783918382738173807387a1b781874192a08490a980b1809840b098b193819381738073984387a140818471a27197418741903184909840b0a891748193b783978391838173217380739843914387a184a1a0814081437184a084903270983043a784a5a2738173a073807387a1a4715471a3717031)) = box27686_8_gram626_run0 := by decide +kernel

private def box27686_8_gram626_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram626_run0.bind (run row27686Orientation.signs 32 0x807282b187a1b28170818271874180312180b19884a782a7b297b1977194917481749783918382738173807387a1b781874192a08490a980b1809840b098b193819381738073984387a140818471a2719741874190318490))).map Grid.toRows)
private def box27686_8_gram626_run32 : Option (Grid 12) := box27686_8_gram626_run32Rows.map Grid.ofRows
private theorem box27686_8_gram626_run32_eq : (box27686_8_gram626_run0.bind (run row27686Orientation.signs 32 0x807282b187a1b28170818271874180312180b19884a782a7b297b1977194917481749783918382738173807387a1b781874192a08490a980b1809840b098b193819381738073984387a140818471a2719741874190318490)) = box27686_8_gram626_run32 := by decide +kernel

private def box27686_8_gram626_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram626_run32.bind (run row27686Orientation.signs 12 0x807282b187a1b28170818271874180312180b19884a782a7))).map Grid.toRows)
private def box27686_8_gram626_run64 : Option (Grid 12) := box27686_8_gram626_run64Rows.map Grid.ofRows
private theorem box27686_8_gram626_run64_eq : (box27686_8_gram626_run32.bind (run row27686Orientation.signs 12 0x807282b187a1b28170818271874180312180b19884a782a7)) = box27686_8_gram626_run64 := by decide +kernel

private theorem box27686_8_gram626_run : box27686_8_gram625_left.bind (run row27686Orientation.signs 76 0x807282b187a1b28170818271874180312180b19884a782a7b297b1977194917481749783918382738173807387a1b781874192a08490a980b1809840b098b193819381738073984387a140818471a27197418741903184909840b0a891748193b783978391838173217380739843914387a184a1a0814081437184a084903270983043a784a5a2738173a073807387a1a4715471a3717031) = box27686_8_gram626_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x807282b187a1b28170818271874180312180b19884a782a7b297b1977194917481749783918382738173807387a1b781874192a08490a980b1809840b098b193819381738073984387a140818471a27197418741903184909840b0a891748193b783978391838173217380739843914387a184a1a0814081437184a084903270983043a784a5a2738173a073807387a1a4715471a3717031 box27686_8_gram626_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x807282b187a1b28170818271874180312180b19884a782a7b297b1977194917481749783918382738173807387a1b781874192a08490a980b1809840b098b193819381738073984387a140818471a2719741874190318490 box27686_8_gram626_run32_eq (box27686_8_gram626_run64_eq))

def box27686_8_gram626 : Tree 12 := .close 76 0x807282b187a1b28170818271874180312180b19884a782a7b297b1977194917481749783918382738173807387a1b781874192a08490a980b1809840b098b193819381738073984387a140818471a27197418741903184909840b0a891748193b783978391838173217380739843914387a184a1a0814081437184a084903270983043a784a5a2738173a073807387a1a4715471a3717031
private theorem box27686_8_gram626_checked : box27686_8_gram626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram625_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram626_run (by decide +kernel)

private def box27686_8_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram625_right.bind (run row27686Orientation.signs 4 0x9143327043717031))).map Grid.toRows)
private def box27686_8_gram627_run0 : Option (Grid 12) := box27686_8_gram627_run0Rows.map Grid.ofRows
private theorem box27686_8_gram627_run0_eq : (box27686_8_gram625_right.bind (run row27686Orientation.signs 4 0x9143327043717031)) = box27686_8_gram627_run0 := by decide +kernel

private theorem box27686_8_gram627_run : box27686_8_gram625_right.bind (run row27686Orientation.signs 4 0x9143327043717031) = box27686_8_gram627_run0 :=
  box27686_8_gram627_run0_eq

private def box27686_8_gram627_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram627_run0 0 0 1 10 (76512878925347) false).map Grid.toRows)
private def box27686_8_gram627_left : Option (Grid 12) := box27686_8_gram627_leftRows.map Grid.ofRows
private theorem box27686_8_gram627_left_eq : splitChild? row27686Orientation.signs box27686_8_gram627_run0 0 0 1 10 (76512878925347) false = box27686_8_gram627_left := by decide +kernel

private def box27686_8_gram627_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram627_run0 0 0 1 10 (76512878925347) true).map Grid.toRows)
private def box27686_8_gram627_right : Option (Grid 12) := box27686_8_gram627_rightRows.map Grid.ofRows
private theorem box27686_8_gram627_right_eq : splitChild? row27686Orientation.signs box27686_8_gram627_run0 0 0 1 10 (76512878925347) true = box27686_8_gram627_right := by decide +kernel

private def box27686_8_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram627_left.bind (run row27686Orientation.signs 18 0x6072765363206072765387a184a1857154715371983084738173807387a175a1a4716320))).map Grid.toRows)
private def box27686_8_gram628_run0 : Option (Grid 12) := box27686_8_gram628_run0Rows.map Grid.ofRows
private theorem box27686_8_gram628_run0_eq : (box27686_8_gram627_left.bind (run row27686Orientation.signs 18 0x6072765363206072765387a184a1857154715371983084738173807387a175a1a4716320)) = box27686_8_gram628_run0 := by decide +kernel

private theorem box27686_8_gram628_run : box27686_8_gram627_left.bind (run row27686Orientation.signs 18 0x6072765363206072765387a184a1857154715371983084738173807387a175a1a4716320) = box27686_8_gram628_run0 :=
  box27686_8_gram628_run0_eq

private def box27686_8_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram628_run0 0 0 3 7 (103032004233080) false).map Grid.toRows)
private def box27686_8_gram628_left : Option (Grid 12) := box27686_8_gram628_leftRows.map Grid.ofRows
private theorem box27686_8_gram628_left_eq : splitChild? row27686Orientation.signs box27686_8_gram628_run0 0 0 3 7 (103032004233080) false = box27686_8_gram628_left := by decide +kernel

private def box27686_8_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram628_run0 0 0 3 7 (103032004233080) true).map Grid.toRows)
private def box27686_8_gram628_right : Option (Grid 12) := box27686_8_gram628_rightRows.map Grid.ofRows
private theorem box27686_8_gram628_right_eq : splitChild? row27686Orientation.signs box27686_8_gram628_run0 0 0 3 7 (103032004233080) true = box27686_8_gram628_right := by decide +kernel

private def box27686_8_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram628_left.bind (run row27686Orientation.signs 32 0x768386738753637285627632768186716371762163a852868675617582658671a621762161a5a68585738273a653765363528571a2715273217332706320a371537170313270))).map Grid.toRows)
private def box27686_8_gram629_run0 : Option (Grid 12) := box27686_8_gram629_run0Rows.map Grid.ofRows
private theorem box27686_8_gram629_run0_eq : (box27686_8_gram628_left.bind (run row27686Orientation.signs 32 0x768386738753637285627632768186716371762163a852868675617582658671a621762161a5a68585738273a653765363528571a2715273217332706320a371537170313270)) = box27686_8_gram629_run0 := by decide +kernel

private def box27686_8_gram629_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram629_run0.bind (run row27686Orientation.signs 3 0x768386738753))).map Grid.toRows)
private def box27686_8_gram629_run32 : Option (Grid 12) := box27686_8_gram629_run32Rows.map Grid.ofRows
private theorem box27686_8_gram629_run32_eq : (box27686_8_gram629_run0.bind (run row27686Orientation.signs 3 0x768386738753)) = box27686_8_gram629_run32 := by decide +kernel

private theorem box27686_8_gram629_run : box27686_8_gram628_left.bind (run row27686Orientation.signs 35 0x768386738753637285627632768186716371762163a852868675617582658671a621762161a5a68585738273a653765363528571a2715273217332706320a371537170313270) = box27686_8_gram629_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x768386738753637285627632768186716371762163a852868675617582658671a621762161a5a68585738273a653765363528571a2715273217332706320a371537170313270 box27686_8_gram629_run0_eq (box27686_8_gram629_run32_eq)

def box27686_8_gram629 : Tree 12 := .close 35 0x768386738753637285627632768186716371762163a852868675617582658671a621762161a5a68585738273a653765363528571a2715273217332706320a371537170313270
private theorem box27686_8_gram629_checked : box27686_8_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram628_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram629_run (by decide +kernel)

private def box27686_8_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram628_right.bind (run row27686Orientation.signs 32 0x98b696758675763295416370762086b960a996b863a8a685607285719831a690864086b996b8a97497839183857381738073765364539672607287a184a163719831903192a043908640632061a5a685a9749783918385738173807376536453607287a185a184a1a0816371a271405198319031503184903270632064a561a5a685a9839183857381732173a0738073507376536072a37153714371703132706320))).map Grid.toRows)
private def box27686_8_gram630_run0 : Option (Grid 12) := box27686_8_gram630_run0Rows.map Grid.ofRows
private theorem box27686_8_gram630_run0_eq : (box27686_8_gram628_right.bind (run row27686Orientation.signs 32 0x98b696758675763295416370762086b960a996b863a8a685607285719831a690864086b996b8a97497839183857381738073765364539672607287a184a163719831903192a043908640632061a5a685a9749783918385738173807376536453607287a185a184a1a0816371a271405198319031503184903270632064a561a5a685a9839183857381732173a0738073507376536072a37153714371703132706320)) = box27686_8_gram630_run0 := by decide +kernel

private def box27686_8_gram630_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram630_run0.bind (run row27686Orientation.signs 32 0x98b696758675763295416370762086b960a996b863a8a685607285719831a690864086b996b8a97497839183857381738073765364539672607287a184a163719831903192a043908640632061a5a685a97497839183857381738073765364536072))).map Grid.toRows)
private def box27686_8_gram630_run32 : Option (Grid 12) := box27686_8_gram630_run32Rows.map Grid.ofRows
private theorem box27686_8_gram630_run32_eq : (box27686_8_gram630_run0.bind (run row27686Orientation.signs 32 0x98b696758675763295416370762086b960a996b863a8a685607285719831a690864086b996b8a97497839183857381738073765364539672607287a184a163719831903192a043908640632061a5a685a97497839183857381738073765364536072)) = box27686_8_gram630_run32 := by decide +kernel

private def box27686_8_gram630_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram630_run32.bind (run row27686Orientation.signs 17 0x98b696758675763295416370762086b960a996b863a8a685607285719831a6908640))).map Grid.toRows)
private def box27686_8_gram630_run64 : Option (Grid 12) := box27686_8_gram630_run64Rows.map Grid.ofRows
private theorem box27686_8_gram630_run64_eq : (box27686_8_gram630_run32.bind (run row27686Orientation.signs 17 0x98b696758675763295416370762086b960a996b863a8a685607285719831a6908640)) = box27686_8_gram630_run64 := by decide +kernel

private theorem box27686_8_gram630_run : box27686_8_gram628_right.bind (run row27686Orientation.signs 81 0x98b696758675763295416370762086b960a996b863a8a685607285719831a690864086b996b8a97497839183857381738073765364539672607287a184a163719831903192a043908640632061a5a685a9749783918385738173807376536453607287a185a184a1a0816371a271405198319031503184903270632064a561a5a685a9839183857381732173a0738073507376536072a37153714371703132706320) = box27686_8_gram630_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x98b696758675763295416370762086b960a996b863a8a685607285719831a690864086b996b8a97497839183857381738073765364539672607287a184a163719831903192a043908640632061a5a685a9749783918385738173807376536453607287a185a184a1a0816371a271405198319031503184903270632064a561a5a685a9839183857381732173a0738073507376536072a37153714371703132706320 box27686_8_gram630_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x98b696758675763295416370762086b960a996b863a8a685607285719831a690864086b996b8a97497839183857381738073765364539672607287a184a163719831903192a043908640632061a5a685a97497839183857381738073765364536072 box27686_8_gram630_run32_eq (box27686_8_gram630_run64_eq))

def box27686_8_gram630 : Tree 12 := .close 81 0x98b696758675763295416370762086b960a996b863a8a685607285719831a690864086b996b8a97497839183857381738073765364539672607287a184a163719831903192a043908640632061a5a685a9749783918385738173807376536453607287a185a184a1a0816371a271405198319031503184903270632064a561a5a685a9839183857381732173a0738073507376536072a37153714371703132706320
private theorem box27686_8_gram630_checked : box27686_8_gram630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram628_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram630_run (by decide +kernel)

def box27686_8_gram628 : Tree 12 := .split 18 0x6072765363206072765387a184a1857154715371983084738173807387a175a1a4716320 3 7 (103032004233080) box27686_8_gram629 box27686_8_gram630
private theorem box27686_8_gram628_checked : box27686_8_gram628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram627_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram628_run box27686_8_gram628_left_eq box27686_8_gram628_right_eq box27686_8_gram629_checked box27686_8_gram630_checked

private def box27686_8_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram627_right.bind (run row27686Orientation.signs 10 0x607287a140515471983081738073507375a1a471))).map Grid.toRows)
private def box27686_8_gram631_run0 : Option (Grid 12) := box27686_8_gram631_run0Rows.map Grid.ofRows
private theorem box27686_8_gram631_run0_eq : (box27686_8_gram627_right.bind (run row27686Orientation.signs 10 0x607287a140515471983081738073507375a1a471)) = box27686_8_gram631_run0 := by decide +kernel

private theorem box27686_8_gram631_run : box27686_8_gram627_right.bind (run row27686Orientation.signs 10 0x607287a140515471983081738073507375a1a471) = box27686_8_gram631_run0 :=
  box27686_8_gram631_run0_eq

private def box27686_8_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram631_run0 0 0 3 7 (103032004233080) false).map Grid.toRows)
private def box27686_8_gram631_left : Option (Grid 12) := box27686_8_gram631_leftRows.map Grid.ofRows
private theorem box27686_8_gram631_left_eq : splitChild? row27686Orientation.signs box27686_8_gram631_run0 0 0 3 7 (103032004233080) false = box27686_8_gram631_left := by decide +kernel

private def box27686_8_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_8_gram631_run0 0 0 3 7 (103032004233080) true).map Grid.toRows)
private def box27686_8_gram631_right : Option (Grid 12) := box27686_8_gram631_rightRows.map Grid.ofRows
private theorem box27686_8_gram631_right_eq : splitChild? row27686Orientation.signs box27686_8_gram631_run0 0 0 3 7 (103032004233080) true = box27686_8_gram631_right := by decide +kernel

private def box27686_8_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram631_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597838573967287a185719541762192a0984096b886a561a5857391738173a6537653635287a184a18571a271849098406320a9749783527381732173607287a184a14051503184a0849032709830a9838173a073807350737653a371537170316320))).map Grid.toRows)
private def box27686_8_gram632_run0 : Option (Grid 12) := box27686_8_gram632_run0Rows.map Grid.ofRows
private theorem box27686_8_gram632_run0_eq : (box27686_8_gram631_left.bind (run row27686Orientation.signs 32 0x86b996b898b69675867597838573967287a185719541762192a0984096b886a561a5857391738173a6537653635287a184a18571a271849098406320a9749783527381732173607287a184a14051503184a0849032709830a9838173a073807350737653a371537170316320)) = box27686_8_gram632_run0 := by decide +kernel

private def box27686_8_gram632_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram632_run0.bind (run row27686Orientation.signs 22 0x86b996b898b69675867597838573967287a185719541762192a0984096b886a561a5857391738173a6537653))).map Grid.toRows)
private def box27686_8_gram632_run32 : Option (Grid 12) := box27686_8_gram632_run32Rows.map Grid.ofRows
private theorem box27686_8_gram632_run32_eq : (box27686_8_gram632_run0.bind (run row27686Orientation.signs 22 0x86b996b898b69675867597838573967287a185719541762192a0984096b886a561a5857391738173a6537653)) = box27686_8_gram632_run32 := by decide +kernel

private theorem box27686_8_gram632_run : box27686_8_gram631_left.bind (run row27686Orientation.signs 54 0x86b996b898b69675867597838573967287a185719541762192a0984096b886a561a5857391738173a6537653635287a184a18571a271849098406320a9749783527381732173607287a184a14051503184a0849032709830a9838173a073807350737653a371537170316320) = box27686_8_gram632_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x86b996b898b69675867597838573967287a185719541762192a0984096b886a561a5857391738173a6537653635287a184a18571a271849098406320a9749783527381732173607287a184a14051503184a0849032709830a9838173a073807350737653a371537170316320 box27686_8_gram632_run0_eq (box27686_8_gram632_run32_eq)

def box27686_8_gram632 : Tree 12 := .close 54 0x86b996b898b69675867597838573967287a185719541762192a0984096b886a561a5857391738173a6537653635287a184a18571a271849098406320a9749783527381732173607287a184a14051503184a0849032709830a9838173a073807350737653a371537170316320
private theorem box27686_8_gram632_checked : box27686_8_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram631_left = true :=
  Tree.checkToFrom_close_eq box27686_8_gram632_run (by decide +kernel)

private def box27686_8_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram631_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758675762196b861a5a621862161a5a62161a5a653635263707692607296b882a77692967292a0864096b8a9749783645398408640632060728571405195418490439076536453a07287a184a150a1a2714051632082735273817321738073a072607287a1503184a08490327043a7a983a2738173a0737653a3716371537170316320))).map Grid.toRows)
private def box27686_8_gram633_run0 : Option (Grid 12) := box27686_8_gram633_run0Rows.map Grid.ofRows
private theorem box27686_8_gram633_run0_eq : (box27686_8_gram631_right.bind (run row27686Orientation.signs 32 0x86b996b898b696758675762196b861a5a621862161a5a62161a5a653635263707692607296b882a77692967292a0864096b8a9749783645398408640632060728571405195418490439076536453a07287a184a150a1a2714051632082735273817321738073a072607287a1503184a08490327043a7a983a2738173a0737653a3716371537170316320)) = box27686_8_gram633_run0 := by decide +kernel

private def box27686_8_gram633_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram633_run0.bind (run row27686Orientation.signs 32 0x86b996b898b696758675762196b861a5a621862161a5a62161a5a653635263707692607296b882a77692967292a0864096b8a97497836453984086406320607285714051954184904390))).map Grid.toRows)
private def box27686_8_gram633_run32 : Option (Grid 12) := box27686_8_gram633_run32Rows.map Grid.ofRows
private theorem box27686_8_gram633_run32_eq : (box27686_8_gram633_run0.bind (run row27686Orientation.signs 32 0x86b996b898b696758675762196b861a5a621862161a5a62161a5a653635263707692607296b882a77692967292a0864096b8a97497836453984086406320607285714051954184904390)) = box27686_8_gram633_run32 := by decide +kernel

private def box27686_8_gram633_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_8_gram633_run32.bind (run row27686Orientation.signs 5 0x86b996b898b696758675))).map Grid.toRows)
private def box27686_8_gram633_run64 : Option (Grid 12) := box27686_8_gram633_run64Rows.map Grid.ofRows
private theorem box27686_8_gram633_run64_eq : (box27686_8_gram633_run32.bind (run row27686Orientation.signs 5 0x86b996b898b696758675)) = box27686_8_gram633_run64 := by decide +kernel

private theorem box27686_8_gram633_run : box27686_8_gram631_right.bind (run row27686Orientation.signs 69 0x86b996b898b696758675762196b861a5a621862161a5a62161a5a653635263707692607296b882a77692967292a0864096b8a9749783645398408640632060728571405195418490439076536453a07287a184a150a1a2714051632082735273817321738073a072607287a1503184a08490327043a7a983a2738173a0737653a3716371537170316320) = box27686_8_gram633_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x86b996b898b696758675762196b861a5a621862161a5a62161a5a653635263707692607296b882a77692967292a0864096b8a9749783645398408640632060728571405195418490439076536453a07287a184a150a1a2714051632082735273817321738073a072607287a1503184a08490327043a7a983a2738173a0737653a3716371537170316320 box27686_8_gram633_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x86b996b898b696758675762196b861a5a621862161a5a62161a5a653635263707692607296b882a77692967292a0864096b8a97497836453984086406320607285714051954184904390 box27686_8_gram633_run32_eq (box27686_8_gram633_run64_eq))

def box27686_8_gram633 : Tree 12 := .close 69 0x86b996b898b696758675762196b861a5a621862161a5a62161a5a653635263707692607296b882a77692967292a0864096b8a9749783645398408640632060728571405195418490439076536453a07287a184a150a1a2714051632082735273817321738073a072607287a1503184a08490327043a7a983a2738173a0737653a3716371537170316320
private theorem box27686_8_gram633_checked : box27686_8_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram631_right = true :=
  Tree.checkToFrom_close_eq box27686_8_gram633_run (by decide +kernel)

def box27686_8_gram631 : Tree 12 := .split 10 0x607287a140515471983081738073507375a1a471 3 7 (103032004233080) box27686_8_gram632 box27686_8_gram633
private theorem box27686_8_gram631_checked : box27686_8_gram631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram627_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram631_run box27686_8_gram631_left_eq box27686_8_gram631_right_eq box27686_8_gram632_checked box27686_8_gram633_checked

def box27686_8_gram627 : Tree 12 := .split 4 0x9143327043717031 1 10 (76512878925347) box27686_8_gram628 box27686_8_gram631
private theorem box27686_8_gram627_checked : box27686_8_gram627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram625_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram627_run box27686_8_gram627_left_eq box27686_8_gram627_right_eq box27686_8_gram628_checked box27686_8_gram631_checked

def box27686_8_gram625 : Tree 12 := .split 1 0x9230 1 7 (-29626527727398) box27686_8_gram626 box27686_8_gram627
private theorem box27686_8_gram625_checked : box27686_8_gram625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram615_right = true :=
  Tree.checkToFrom_split_eq box27686_8_gram625_run box27686_8_gram625_left_eq box27686_8_gram625_right_eq box27686_8_gram626_checked box27686_8_gram627_checked

def box27686_8_gram615 : Tree 12 := .split 2 0x87a175a1 3 7 (97007395969161) box27686_8_gram616 box27686_8_gram625
theorem box27686_8_gram615_checked : box27686_8_gram615.checkToFrom row27686Orientation.signs (fun _ => false) box27686_8_gram614_left = true :=
  Tree.checkToFrom_split_eq box27686_8_gram615_run box27686_8_gram615_left_eq box27686_8_gram615_right_eq box27686_8_gram616_checked box27686_8_gram625_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
