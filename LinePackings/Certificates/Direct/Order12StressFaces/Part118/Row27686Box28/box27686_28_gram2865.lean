module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_28_gram2865_run : box27686_28_gram2845_right.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2845_right :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2845_right

private def box27686_28_gram2865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2845_right 0 0 3 7 (126811997377039) false).map Grid.toRows)
private def box27686_28_gram2865_left : Option (Grid 12) := box27686_28_gram2865_leftRows.map Grid.ofRows
private theorem box27686_28_gram2865_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2845_right 0 0 3 7 (126811997377039) false = box27686_28_gram2865_left := by decide +kernel

private def box27686_28_gram2865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2845_right 0 0 3 7 (126811997377039) true).map Grid.toRows)
private def box27686_28_gram2865_right : Option (Grid 12) := box27686_28_gram2865_rightRows.map Grid.ofRows
private theorem box27686_28_gram2865_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2845_right 0 0 3 7 (126811997377039) true = box27686_28_gram2865_right := by decide +kernel

private theorem box27686_28_gram2866_run : box27686_28_gram2865_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram2865_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram2865_left

private def box27686_28_gram2866_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2865_left 0 0 1 7 (-40392062809756) false).map Grid.toRows)
private def box27686_28_gram2866_left : Option (Grid 12) := box27686_28_gram2866_leftRows.map Grid.ofRows
private theorem box27686_28_gram2866_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2865_left 0 0 1 7 (-40392062809756) false = box27686_28_gram2866_left := by decide +kernel

private def box27686_28_gram2866_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2865_left 0 0 1 7 (-40392062809756) true).map Grid.toRows)
private def box27686_28_gram2866_right : Option (Grid 12) := box27686_28_gram2866_rightRows.map Grid.ofRows
private theorem box27686_28_gram2866_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2865_left 0 0 1 7 (-40392062809756) true = box27686_28_gram2866_right := by decide +kernel

private def box27686_28_gram2867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2866_left.bind (run row27686Orientation.signs 14 0x321021303210213032102130403187a3507375a1a371437132717031))).map Grid.toRows)
private def box27686_28_gram2867_run0 : Option (Grid 12) := box27686_28_gram2867_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2867_run0_eq : (box27686_28_gram2866_left.bind (run row27686Orientation.signs 14 0x321021303210213032102130403187a3507375a1a371437132717031)) = box27686_28_gram2867_run0 := by decide +kernel

private theorem box27686_28_gram2867_run : box27686_28_gram2866_left.bind (run row27686Orientation.signs 14 0x321021303210213032102130403187a3507375a1a371437132717031) = box27686_28_gram2867_run0 :=
  box27686_28_gram2867_run0_eq

private def box27686_28_gram2867_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2867_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram2867_left : Option (Grid 12) := box27686_28_gram2867_leftRows.map Grid.ofRows
private theorem box27686_28_gram2867_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2867_run0 0 0 1 10 (107688636678228) false = box27686_28_gram2867_left := by decide +kernel

private def box27686_28_gram2867_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2867_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram2867_right : Option (Grid 12) := box27686_28_gram2867_rightRows.map Grid.ofRows
private theorem box27686_28_gram2867_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2867_run0 0 0 1 10 (107688636678228) true = box27686_28_gram2867_right := by decide +kernel

private def box27686_28_gram2868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2867_left.bind (run row27686Orientation.signs 32 0xb740b098b0839840b3984051503184a084909840807391439043615287a15471537152717051543184a08490983084a743a78173a073807387a175a152a1a471a371a271a051))).map Grid.toRows)
private def box27686_28_gram2868_run0 : Option (Grid 12) := box27686_28_gram2868_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2868_run0_eq : (box27686_28_gram2867_left.bind (run row27686Orientation.signs 32 0xb740b098b0839840b3984051503184a084909840807391439043615287a15471537152717051543184a08490983084a743a78173a073807387a175a152a1a471a371a271a051)) = box27686_28_gram2868_run0 := by decide +kernel

private def box27686_28_gram2868_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2868_run0.bind (run row27686Orientation.signs 3 0xb740b098b083))).map Grid.toRows)
private def box27686_28_gram2868_run32 : Option (Grid 12) := box27686_28_gram2868_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2868_run32_eq : (box27686_28_gram2868_run0.bind (run row27686Orientation.signs 3 0xb740b098b083)) = box27686_28_gram2868_run32 := by decide +kernel

private theorem box27686_28_gram2868_run : box27686_28_gram2867_left.bind (run row27686Orientation.signs 35 0xb740b098b0839840b3984051503184a084909840807391439043615287a15471537152717051543184a08490983084a743a78173a073807387a175a152a1a471a371a271a051) = box27686_28_gram2868_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0xb740b098b0839840b3984051503184a084909840807391439043615287a15471537152717051543184a08490983084a743a78173a073807387a175a152a1a471a371a271a051 box27686_28_gram2868_run0_eq (box27686_28_gram2868_run32_eq)

private def box27686_28_gram2868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2868_run32 0 0 3 7 (120931089776182) false).map Grid.toRows)
private def box27686_28_gram2868_left : Option (Grid 12) := box27686_28_gram2868_leftRows.map Grid.ofRows
private theorem box27686_28_gram2868_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2868_run32 0 0 3 7 (120931089776182) false = box27686_28_gram2868_left := by decide +kernel

private def box27686_28_gram2868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2868_run32 0 0 3 7 (120931089776182) true).map Grid.toRows)
private def box27686_28_gram2868_right : Option (Grid 12) := box27686_28_gram2868_rightRows.map Grid.ofRows
private theorem box27686_28_gram2868_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2868_run32 0 0 3 7 (120931089776182) true = box27686_28_gram2868_right := by decide +kernel

private def box27686_28_gram2869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2868_left.bind (run row27686Orientation.signs 32 0x409898b696758671957176218490984086b996b8967586756175978387a185a1957185418621762184a082a0984061a5817380737653a62184a084906320615287a152a1a27152719731602121309541403132708173a07390436072a37143717031))).map Grid.toRows)
private def box27686_28_gram2869_run0 : Option (Grid 12) := box27686_28_gram2869_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2869_run0_eq : (box27686_28_gram2868_left.bind (run row27686Orientation.signs 32 0x409898b696758671957176218490984086b996b8967586756175978387a185a1957185418621762184a082a0984061a5817380737653a62184a084906320615287a152a1a27152719731602121309541403132708173a07390436072a37143717031)) = box27686_28_gram2869_run0 := by decide +kernel

private def box27686_28_gram2869_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2869_run0.bind (run row27686Orientation.signs 17 0x409898b696758671957176218490984086b996b8967586756175978387a185a19571))).map Grid.toRows)
private def box27686_28_gram2869_run32 : Option (Grid 12) := box27686_28_gram2869_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2869_run32_eq : (box27686_28_gram2869_run0.bind (run row27686Orientation.signs 17 0x409898b696758671957176218490984086b996b8967586756175978387a185a19571)) = box27686_28_gram2869_run32 := by decide +kernel

private theorem box27686_28_gram2869_run : box27686_28_gram2868_left.bind (run row27686Orientation.signs 49 0x409898b696758671957176218490984086b996b8967586756175978387a185a1957185418621762184a082a0984061a5817380737653a62184a084906320615287a152a1a27152719731602121309541403132708173a07390436072a37143717031) = box27686_28_gram2869_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x409898b696758671957176218490984086b996b8967586756175978387a185a1957185418621762184a082a0984061a5817380737653a62184a084906320615287a152a1a27152719731602121309541403132708173a07390436072a37143717031 box27686_28_gram2869_run0_eq (box27686_28_gram2869_run32_eq)

def box27686_28_gram2869 : Tree 12 := .close 49 0x409898b696758671957176218490984086b996b8967586756175978387a185a1957185418621762184a082a0984061a5817380737653a62184a084906320615287a152a1a27152719731602121309541403132708173a07390436072a37143717031
private theorem box27686_28_gram2869_checked : box27686_28_gram2869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2868_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2869_run (by decide +kernel)

private def box27686_28_gram2870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2868_right.bind (run row27686Orientation.signs 32 0x862182a086b996b796756175b7817621984021303210b1979783827391439043b7927692615287a152a1b781a2715271405195415431923184a092a0a980b180a940b7402130b09843a7b197b08497838173a0738073b7813271973187317031))).map Grid.toRows)
private def box27686_28_gram2870_run0 : Option (Grid 12) := box27686_28_gram2870_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2870_run0_eq : (box27686_28_gram2868_right.bind (run row27686Orientation.signs 32 0x862182a086b996b796756175b7817621984021303210b1979783827391439043b7927692615287a152a1b781a2715271405195415431923184a092a0a980b180a940b7402130b09843a7b197b08497838173a0738073b7813271973187317031)) = box27686_28_gram2870_run0 := by decide +kernel

private def box27686_28_gram2870_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2870_run0.bind (run row27686Orientation.signs 16 0x862182a086b996b796756175b7817621984021303210b1979783827391439043))).map Grid.toRows)
private def box27686_28_gram2870_run32 : Option (Grid 12) := box27686_28_gram2870_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2870_run32_eq : (box27686_28_gram2870_run0.bind (run row27686Orientation.signs 16 0x862182a086b996b796756175b7817621984021303210b1979783827391439043)) = box27686_28_gram2870_run32 := by decide +kernel

private theorem box27686_28_gram2870_run : box27686_28_gram2868_right.bind (run row27686Orientation.signs 48 0x862182a086b996b796756175b7817621984021303210b1979783827391439043b7927692615287a152a1b781a2715271405195415431923184a092a0a980b180a940b7402130b09843a7b197b08497838173a0738073b7813271973187317031) = box27686_28_gram2870_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x862182a086b996b796756175b7817621984021303210b1979783827391439043b7927692615287a152a1b781a2715271405195415431923184a092a0a980b180a940b7402130b09843a7b197b08497838173a0738073b7813271973187317031 box27686_28_gram2870_run0_eq (box27686_28_gram2870_run32_eq)

def box27686_28_gram2870 : Tree 12 := .close 48 0x862182a086b996b796756175b7817621984021303210b1979783827391439043b7927692615287a152a1b781a2715271405195415431923184a092a0a980b180a940b7402130b09843a7b197b08497838173a0738073b7813271973187317031
private theorem box27686_28_gram2870_checked : box27686_28_gram2870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2868_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2870_run (by decide +kernel)

def box27686_28_gram2868 : Tree 12 := .split 35 0xb740b098b0839840b3984051503184a084909840807391439043615287a15471537152717051543184a08490983084a743a78173a073807387a175a152a1a471a371a271a051 3 7 (120931089776182) box27686_28_gram2869 box27686_28_gram2870
private theorem box27686_28_gram2868_checked : box27686_28_gram2868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2867_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2868_run box27686_28_gram2868_left_eq box27686_28_gram2868_right_eq box27686_28_gram2869_checked box27686_28_gram2870_checked

private def box27686_28_gram2871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2867_right.bind (run row27686Orientation.signs 9 0x615254715271705175a152a1a471a271a051))).map Grid.toRows)
private def box27686_28_gram2871_run0 : Option (Grid 12) := box27686_28_gram2871_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2871_run0_eq : (box27686_28_gram2867_right.bind (run row27686Orientation.signs 9 0x615254715271705175a152a1a471a271a051)) = box27686_28_gram2871_run0 := by decide +kernel

private theorem box27686_28_gram2871_run : box27686_28_gram2867_right.bind (run row27686Orientation.signs 9 0x615254715271705175a152a1a471a271a051) = box27686_28_gram2871_run0 :=
  box27686_28_gram2871_run0_eq

private def box27686_28_gram2871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2871_run0 0 0 3 7 (120931089776182) false).map Grid.toRows)
private def box27686_28_gram2871_left : Option (Grid 12) := box27686_28_gram2871_leftRows.map Grid.ofRows
private theorem box27686_28_gram2871_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2871_run0 0 0 3 7 (120931089776182) false = box27686_28_gram2871_left := by decide +kernel

private def box27686_28_gram2871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2871_run0 0 0 3 7 (120931089776182) true).map Grid.toRows)
private def box27686_28_gram2871_right : Option (Grid 12) := box27686_28_gram2871_rightRows.map Grid.ofRows
private theorem box27686_28_gram2871_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2871_run0 0 0 3 7 (120931089776182) true = box27686_28_gram2871_right := by decide +kernel

private def box27686_28_gram2872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2871_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758621762182a098406175762184a084908073975376a2615287a152a19571a27152714051954154315031a621213043a732a787a3a07391439043a3715371437170313270))).map Grid.toRows)
private def box27686_28_gram2872_run0 : Option (Grid 12) := box27686_28_gram2872_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2872_run0_eq : (box27686_28_gram2871_left.bind (run row27686Orientation.signs 32 0x86b996b898b696758621762182a098406175762184a084908073975376a2615287a152a19571a27152714051954154315031a621213043a732a787a3a07391439043a3715371437170313270)) = box27686_28_gram2872_run0 := by decide +kernel

private def box27686_28_gram2872_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2872_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967586217621))).map Grid.toRows)
private def box27686_28_gram2872_run32 : Option (Grid 12) := box27686_28_gram2872_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2872_run32_eq : (box27686_28_gram2872_run0.bind (run row27686Orientation.signs 6 0x86b996b898b6967586217621)) = box27686_28_gram2872_run32 := by decide +kernel

private theorem box27686_28_gram2872_run : box27686_28_gram2871_left.bind (run row27686Orientation.signs 38 0x86b996b898b696758621762182a098406175762184a084908073975376a2615287a152a19571a27152714051954154315031a621213043a732a787a3a07391439043a3715371437170313270) = box27686_28_gram2872_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x86b996b898b696758621762182a098406175762184a084908073975376a2615287a152a19571a27152714051954154315031a621213043a732a787a3a07391439043a3715371437170313270 box27686_28_gram2872_run0_eq (box27686_28_gram2872_run32_eq)

def box27686_28_gram2872 : Tree 12 := .close 38 0x86b996b898b696758621762182a098406175762184a084908073975376a2615287a152a19571a27152714051954154315031a621213043a732a787a3a07391439043a3715371437170313270
private theorem box27686_28_gram2872_checked : box27686_28_gram2872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2871_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2872_run (by decide +kernel)

private def box27686_28_gram2873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2871_right.bind (run row27686Orientation.signs 32 0x807387a280a270a2a082a271826182a02130321086b996b896756175807387a2a27195418621762198a082a0a9402130321080739753765391439043615287a152a1a2715271405195415431503182302130632043a732a787a3a0739143a371537175317031))).map Grid.toRows)
private def box27686_28_gram2873_run0 : Option (Grid 12) := box27686_28_gram2873_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2873_run0_eq : (box27686_28_gram2871_right.bind (run row27686Orientation.signs 32 0x807387a280a270a2a082a271826182a02130321086b996b896756175807387a2a27195418621762198a082a0a9402130321080739753765391439043615287a152a1a2715271405195415431503182302130632043a732a787a3a0739143a371537175317031)) = box27686_28_gram2873_run0 := by decide +kernel

private def box27686_28_gram2873_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2873_run0.bind (run row27686Orientation.signs 19 0x807387a280a270a2a082a271826182a02130321086b996b896756175807387a2a27195418621))).map Grid.toRows)
private def box27686_28_gram2873_run32 : Option (Grid 12) := box27686_28_gram2873_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2873_run32_eq : (box27686_28_gram2873_run0.bind (run row27686Orientation.signs 19 0x807387a280a270a2a082a271826182a02130321086b996b896756175807387a2a27195418621)) = box27686_28_gram2873_run32 := by decide +kernel

private theorem box27686_28_gram2873_run : box27686_28_gram2871_right.bind (run row27686Orientation.signs 51 0x807387a280a270a2a082a271826182a02130321086b996b896756175807387a2a27195418621762198a082a0a9402130321080739753765391439043615287a152a1a2715271405195415431503182302130632043a732a787a3a0739143a371537175317031) = box27686_28_gram2873_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x807387a280a270a2a082a271826182a02130321086b996b896756175807387a2a27195418621762198a082a0a9402130321080739753765391439043615287a152a1a2715271405195415431503182302130632043a732a787a3a0739143a371537175317031 box27686_28_gram2873_run0_eq (box27686_28_gram2873_run32_eq)

def box27686_28_gram2873 : Tree 12 := .close 51 0x807387a280a270a2a082a271826182a02130321086b996b896756175807387a2a27195418621762198a082a0a9402130321080739753765391439043615287a152a1a2715271405195415431503182302130632043a732a787a3a0739143a371537175317031
private theorem box27686_28_gram2873_checked : box27686_28_gram2873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2871_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2873_run (by decide +kernel)

def box27686_28_gram2871 : Tree 12 := .split 9 0x615254715271705175a152a1a471a271a051 3 7 (120931089776182) box27686_28_gram2872 box27686_28_gram2873
private theorem box27686_28_gram2871_checked : box27686_28_gram2871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2867_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2871_run box27686_28_gram2871_left_eq box27686_28_gram2871_right_eq box27686_28_gram2872_checked box27686_28_gram2873_checked

def box27686_28_gram2867 : Tree 12 := .split 14 0x321021303210213032102130403187a3507375a1a371437132717031 1 10 (107688636678228) box27686_28_gram2868 box27686_28_gram2871
private theorem box27686_28_gram2867_checked : box27686_28_gram2867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2866_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2867_run box27686_28_gram2867_left_eq box27686_28_gram2867_right_eq box27686_28_gram2868_checked box27686_28_gram2871_checked

private def box27686_28_gram2874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2866_right.bind (run row27686Orientation.signs 14 0x97419731403143903270213032a787a391439043a072a37143717031))).map Grid.toRows)
private def box27686_28_gram2874_run0 : Option (Grid 12) := box27686_28_gram2874_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2874_run0_eq : (box27686_28_gram2866_right.bind (run row27686Orientation.signs 14 0x97419731403143903270213032a787a391439043a072a37143717031)) = box27686_28_gram2874_run0 := by decide +kernel

private theorem box27686_28_gram2874_run : box27686_28_gram2866_right.bind (run row27686Orientation.signs 14 0x97419731403143903270213032a787a391439043a072a37143717031) = box27686_28_gram2874_run0 :=
  box27686_28_gram2874_run0_eq

private def box27686_28_gram2874_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2874_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram2874_left : Option (Grid 12) := box27686_28_gram2874_leftRows.map Grid.ofRows
private theorem box27686_28_gram2874_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2874_run0 0 0 1 10 (107688636678228) false = box27686_28_gram2874_left := by decide +kernel

private def box27686_28_gram2874_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2874_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram2874_right : Option (Grid 12) := box27686_28_gram2874_rightRows.map Grid.ofRows
private theorem box27686_28_gram2874_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2874_run0 0 0 1 10 (107688636678228) true = box27686_28_gram2874_right := by decide +kernel

private def box27686_28_gram2875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2874_left.bind (run row27686Orientation.signs 6 0x87a175a1a971a471a271a941))).map Grid.toRows)
private def box27686_28_gram2875_run0 : Option (Grid 12) := box27686_28_gram2875_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2875_run0_eq : (box27686_28_gram2874_left.bind (run row27686Orientation.signs 6 0x87a175a1a971a471a271a941)) = box27686_28_gram2875_run0 := by decide +kernel

private theorem box27686_28_gram2875_run : box27686_28_gram2874_left.bind (run row27686Orientation.signs 6 0x87a175a1a971a471a271a941) = box27686_28_gram2875_run0 :=
  box27686_28_gram2875_run0_eq

private def box27686_28_gram2875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2875_run0 0 0 3 7 (120931089776182) false).map Grid.toRows)
private def box27686_28_gram2875_left : Option (Grid 12) := box27686_28_gram2875_leftRows.map Grid.ofRows
private theorem box27686_28_gram2875_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2875_run0 0 0 3 7 (120931089776182) false = box27686_28_gram2875_left := by decide +kernel

private def box27686_28_gram2875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2875_run0 0 0 3 7 (120931089776182) true).map Grid.toRows)
private def box27686_28_gram2875_right : Option (Grid 12) := box27686_28_gram2875_rightRows.map Grid.ofRows
private theorem box27686_28_gram2875_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2875_run0 0 0 3 7 (120931089776182) true = box27686_28_gram2875_right := by decide +kernel

private def box27686_28_gram2876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2875_left.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b898b69675617586717621617576217692615252a195715271923192a0983021309143a27182a03270a940213043a732a7a0738073a072a3717031))).map Grid.toRows)
private def box27686_28_gram2876_run0 : Option (Grid 12) := box27686_28_gram2876_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2876_run0_eq : (box27686_28_gram2875_left.bind (run row27686Orientation.signs 32 0x6082607276816081826186b996b898b69675617586717621617576217692615252a195715271923192a0983021309143a27182a03270a940213043a732a7a0738073a072a3717031)) = box27686_28_gram2876_run0 := by decide +kernel

private def box27686_28_gram2876_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2876_run0.bind (run row27686Orientation.signs 4 0x6082607276816081))).map Grid.toRows)
private def box27686_28_gram2876_run32 : Option (Grid 12) := box27686_28_gram2876_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2876_run32_eq : (box27686_28_gram2876_run0.bind (run row27686Orientation.signs 4 0x6082607276816081)) = box27686_28_gram2876_run32 := by decide +kernel

private theorem box27686_28_gram2876_run : box27686_28_gram2875_left.bind (run row27686Orientation.signs 36 0x6082607276816081826186b996b898b69675617586717621617576217692615252a195715271923192a0983021309143a27182a03270a940213043a732a7a0738073a072a3717031) = box27686_28_gram2876_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x6082607276816081826186b996b898b69675617586717621617576217692615252a195715271923192a0983021309143a27182a03270a940213043a732a7a0738073a072a3717031 box27686_28_gram2876_run0_eq (box27686_28_gram2876_run32_eq)

def box27686_28_gram2876 : Tree 12 := .close 36 0x6082607276816081826186b996b898b69675617586717621617576217692615252a195715271923192a0983021309143a27182a03270a940213043a732a7a0738073a072a3717031
private theorem box27686_28_gram2876_checked : box27686_28_gram2876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2875_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2876_run (by decide +kernel)

private def box27686_28_gram2877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2875_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762186b996b89675867561758621762182a098302130904376926372615287a185a152a19571a271527197419731923192a043903270a940213043a732a785738173a073807391439043a371537143717031))).map Grid.toRows)
private def box27686_28_gram2877_run0 : Option (Grid 12) := box27686_28_gram2877_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2877_run0_eq : (box27686_28_gram2875_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6967563758671762186b996b89675867561758621762182a098302130904376926372615287a185a152a19571a271527197419731923192a043903270a940213043a732a785738173a073807391439043a371537143717031)) = box27686_28_gram2877_run0 := by decide +kernel

private def box27686_28_gram2877_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2877_run0.bind (run row27686Orientation.signs 16 0x63b996b8b39898b6967563758671762186b996b89675867561758621762182a0))).map Grid.toRows)
private def box27686_28_gram2877_run32 : Option (Grid 12) := box27686_28_gram2877_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2877_run32_eq : (box27686_28_gram2877_run0.bind (run row27686Orientation.signs 16 0x63b996b8b39898b6967563758671762186b996b89675867561758621762182a0)) = box27686_28_gram2877_run32 := by decide +kernel

private theorem box27686_28_gram2877_run : box27686_28_gram2875_right.bind (run row27686Orientation.signs 48 0x63b996b8b39898b6967563758671762186b996b89675867561758621762182a098302130904376926372615287a185a152a19571a271527197419731923192a043903270a940213043a732a785738173a073807391439043a371537143717031) = box27686_28_gram2877_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x63b996b8b39898b6967563758671762186b996b89675867561758621762182a098302130904376926372615287a185a152a19571a271527197419731923192a043903270a940213043a732a785738173a073807391439043a371537143717031 box27686_28_gram2877_run0_eq (box27686_28_gram2877_run32_eq)

def box27686_28_gram2877 : Tree 12 := .close 48 0x63b996b8b39898b6967563758671762186b996b89675867561758621762182a098302130904376926372615287a185a152a19571a271527197419731923192a043903270a940213043a732a785738173a073807391439043a371537143717031
private theorem box27686_28_gram2877_checked : box27686_28_gram2877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2875_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2877_run (by decide +kernel)

def box27686_28_gram2875 : Tree 12 := .split 6 0x87a175a1a971a471a271a941 3 7 (120931089776182) box27686_28_gram2876 box27686_28_gram2877
private theorem box27686_28_gram2875_checked : box27686_28_gram2875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2874_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2875_run box27686_28_gram2875_left_eq box27686_28_gram2875_right_eq box27686_28_gram2876_checked box27686_28_gram2877_checked

private def box27686_28_gram2878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2874_right.bind (run row27686Orientation.signs 32 0x862182302130321086b996b832a721a798b69675617582a38273a37286719571a271974197317621a32198a02130321021a7617591439043a271a0515031762143902130321021a750737692615252a15371a2715271923192a0a940213032a7a073807387a175a1a971a471a371a271a941))).map Grid.toRows)
private def box27686_28_gram2878_run0 : Option (Grid 12) := box27686_28_gram2878_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2878_run0_eq : (box27686_28_gram2874_right.bind (run row27686Orientation.signs 32 0x862182302130321086b996b832a721a798b69675617582a38273a37286719571a271974197317621a32198a02130321021a7617591439043a271a0515031762143902130321021a750737692615252a15371a2715271923192a0a940213032a7a073807387a175a1a971a471a371a271a941)) = box27686_28_gram2878_run0 := by decide +kernel

private def box27686_28_gram2878_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2878_run0.bind (run row27686Orientation.signs 25 0x862182302130321086b996b832a721a798b69675617582a38273a37286719571a271974197317621a32198a02130321021a7))).map Grid.toRows)
private def box27686_28_gram2878_run32 : Option (Grid 12) := box27686_28_gram2878_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2878_run32_eq : (box27686_28_gram2878_run0.bind (run row27686Orientation.signs 25 0x862182302130321086b996b832a721a798b69675617582a38273a37286719571a271974197317621a32198a02130321021a7)) = box27686_28_gram2878_run32 := by decide +kernel

private theorem box27686_28_gram2878_run : box27686_28_gram2874_right.bind (run row27686Orientation.signs 57 0x862182302130321086b996b832a721a798b69675617582a38273a37286719571a271974197317621a32198a02130321021a7617591439043a271a0515031762143902130321021a750737692615252a15371a2715271923192a0a940213032a7a073807387a175a1a971a471a371a271a941) = box27686_28_gram2878_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x862182302130321086b996b832a721a798b69675617582a38273a37286719571a271974197317621a32198a02130321021a7617591439043a271a0515031762143902130321021a750737692615252a15371a2715271923192a0a940213032a7a073807387a175a1a971a471a371a271a941 box27686_28_gram2878_run0_eq (box27686_28_gram2878_run32_eq)

def box27686_28_gram2878 : Tree 12 := .close 57 0x862182302130321086b996b832a721a798b69675617582a38273a37286719571a271974197317621a32198a02130321021a7617591439043a271a0515031762143902130321021a750737692615252a15371a2715271923192a0a940213032a7a073807387a175a1a971a471a371a271a941
private theorem box27686_28_gram2878_checked : box27686_28_gram2878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2874_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2878_run (by decide +kernel)

def box27686_28_gram2874 : Tree 12 := .split 14 0x97419731403143903270213032a787a391439043a072a37143717031 1 10 (107688636678228) box27686_28_gram2875 box27686_28_gram2878
private theorem box27686_28_gram2874_checked : box27686_28_gram2874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2866_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2874_run box27686_28_gram2874_left_eq box27686_28_gram2874_right_eq box27686_28_gram2875_checked box27686_28_gram2878_checked

def box27686_28_gram2866 : Tree 12 := .split 0 0x0 1 7 (-40392062809756) box27686_28_gram2867 box27686_28_gram2874
private theorem box27686_28_gram2866_checked : box27686_28_gram2866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2865_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2866_run box27686_28_gram2866_left_eq box27686_28_gram2866_right_eq box27686_28_gram2867_checked box27686_28_gram2874_checked

private def box27686_28_gram2879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2865_right.bind (run row27686Orientation.signs 6 0x3210a0512130504343713271))).map Grid.toRows)
private def box27686_28_gram2879_run0 : Option (Grid 12) := box27686_28_gram2879_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2879_run0_eq : (box27686_28_gram2865_right.bind (run row27686Orientation.signs 6 0x3210a0512130504343713271)) = box27686_28_gram2879_run0 := by decide +kernel

private theorem box27686_28_gram2879_run : box27686_28_gram2865_right.bind (run row27686Orientation.signs 6 0x3210a0512130504343713271) = box27686_28_gram2879_run0 :=
  box27686_28_gram2879_run0_eq

private def box27686_28_gram2879_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2879_run0 0 0 1 7 (-40392062809756) false).map Grid.toRows)
private def box27686_28_gram2879_left : Option (Grid 12) := box27686_28_gram2879_leftRows.map Grid.ofRows
private theorem box27686_28_gram2879_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2879_run0 0 0 1 7 (-40392062809756) false = box27686_28_gram2879_left := by decide +kernel

private def box27686_28_gram2879_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2879_run0 0 0 1 7 (-40392062809756) true).map Grid.toRows)
private def box27686_28_gram2879_right : Option (Grid 12) := box27686_28_gram2879_rightRows.map Grid.ofRows
private theorem box27686_28_gram2879_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2879_run0 0 0 1 7 (-40392062809756) true = box27686_28_gram2879_right := by decide +kernel

private def box27686_28_gram2880_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2879_left.bind (run row27686Orientation.signs 32 0x86b996b898b696759671957197318621762182a0983021303210617580739143904387a176214390904387a2615282a1a271527182a0213082a74093a073807375a1a3714371a27132717651873175317031))).map Grid.toRows)
private def box27686_28_gram2880_run0 : Option (Grid 12) := box27686_28_gram2880_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2880_run0_eq : (box27686_28_gram2879_left.bind (run row27686Orientation.signs 32 0x86b996b898b696759671957197318621762182a0983021303210617580739143904387a176214390904387a2615282a1a271527182a0213082a74093a073807375a1a3714371a27132717651873175317031)) = box27686_28_gram2880_run0 := by decide +kernel

private def box27686_28_gram2880_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2880_run0.bind (run row27686Orientation.signs 9 0x86b996b898b6967596719571973186217621))).map Grid.toRows)
private def box27686_28_gram2880_run32 : Option (Grid 12) := box27686_28_gram2880_run32Rows.map Grid.ofRows
private theorem box27686_28_gram2880_run32_eq : (box27686_28_gram2880_run0.bind (run row27686Orientation.signs 9 0x86b996b898b6967596719571973186217621)) = box27686_28_gram2880_run32 := by decide +kernel

private theorem box27686_28_gram2880_run : box27686_28_gram2879_left.bind (run row27686Orientation.signs 41 0x86b996b898b696759671957197318621762182a0983021303210617580739143904387a176214390904387a2615282a1a271527182a0213082a74093a073807375a1a3714371a27132717651873175317031) = box27686_28_gram2880_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x86b996b898b696759671957197318621762182a0983021303210617580739143904387a176214390904387a2615282a1a271527182a0213082a74093a073807375a1a3714371a27132717651873175317031 box27686_28_gram2880_run0_eq (box27686_28_gram2880_run32_eq)

def box27686_28_gram2880 : Tree 12 := .close 41 0x86b996b898b696759671957197318621762182a0983021303210617580739143904387a176214390904387a2615282a1a271527182a0213082a74093a073807375a1a3714371a27132717651873175317031
private theorem box27686_28_gram2880_checked : box27686_28_gram2880.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2879_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2880_run (by decide +kernel)

private def box27686_28_gram2881_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2879_right.bind (run row27686Orientation.signs 11 0x97419731213032109143213032a7a371437176517031))).map Grid.toRows)
private def box27686_28_gram2881_run0 : Option (Grid 12) := box27686_28_gram2881_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2881_run0_eq : (box27686_28_gram2879_right.bind (run row27686Orientation.signs 11 0x97419731213032109143213032a7a371437176517031)) = box27686_28_gram2881_run0 := by decide +kernel

private theorem box27686_28_gram2881_run : box27686_28_gram2879_right.bind (run row27686Orientation.signs 11 0x97419731213032109143213032a7a371437176517031) = box27686_28_gram2881_run0 :=
  box27686_28_gram2881_run0_eq

private def box27686_28_gram2881_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2881_run0 0 0 1 10 (107688636678228) false).map Grid.toRows)
private def box27686_28_gram2881_left : Option (Grid 12) := box27686_28_gram2881_leftRows.map Grid.ofRows
private theorem box27686_28_gram2881_left_eq : splitChild? row27686Orientation.signs box27686_28_gram2881_run0 0 0 1 10 (107688636678228) false = box27686_28_gram2881_left := by decide +kernel

private def box27686_28_gram2881_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram2881_run0 0 0 1 10 (107688636678228) true).map Grid.toRows)
private def box27686_28_gram2881_right : Option (Grid 12) := box27686_28_gram2881_rightRows.map Grid.ofRows
private theorem box27686_28_gram2881_right_eq : splitChild? row27686Orientation.signs box27686_28_gram2881_run0 0 0 1 10 (107688636678228) true = box27686_28_gram2881_right := by decide +kernel

private def box27686_28_gram2882_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2881_left.bind (run row27686Orientation.signs 24 0x98b696758671762186b996b89675867561758593957153718621762182a09830a0738073615287a175a152a1a271a051))).map Grid.toRows)
private def box27686_28_gram2882_run0 : Option (Grid 12) := box27686_28_gram2882_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2882_run0_eq : (box27686_28_gram2881_left.bind (run row27686Orientation.signs 24 0x98b696758671762186b996b89675867561758593957153718621762182a09830a0738073615287a175a152a1a271a051)) = box27686_28_gram2882_run0 := by decide +kernel

private theorem box27686_28_gram2882_run : box27686_28_gram2881_left.bind (run row27686Orientation.signs 24 0x98b696758671762186b996b89675867561758593957153718621762182a09830a0738073615287a175a152a1a271a051) = box27686_28_gram2882_run0 :=
  box27686_28_gram2882_run0_eq

def box27686_28_gram2882 : Tree 12 := .close 24 0x98b696758671762186b996b89675867561758593957153718621762182a09830a0738073615287a175a152a1a271a051
private theorem box27686_28_gram2882_checked : box27686_28_gram2882.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2881_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2882_run (by decide +kernel)

private def box27686_28_gram2883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram2881_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271))).map Grid.toRows)
private def box27686_28_gram2883_run0 : Option (Grid 12) := box27686_28_gram2883_run0Rows.map Grid.ofRows
private theorem box27686_28_gram2883_run0_eq : (box27686_28_gram2881_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271)) = box27686_28_gram2883_run0 := by decide +kernel

private theorem box27686_28_gram2883_run : box27686_28_gram2881_right.bind (run row27686Orientation.signs 5 0x312032a721a7a371a271) = box27686_28_gram2883_run0 :=
  box27686_28_gram2883_run0_eq

def box27686_28_gram2883 : Tree 12 := .close 5 0x312032a721a7a371a271
private theorem box27686_28_gram2883_checked : box27686_28_gram2883.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2881_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram2883_run (by decide +kernel)

def box27686_28_gram2881 : Tree 12 := .split 11 0x97419731213032109143213032a7a371437176517031 1 10 (107688636678228) box27686_28_gram2882 box27686_28_gram2883
private theorem box27686_28_gram2881_checked : box27686_28_gram2881.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2879_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2881_run box27686_28_gram2881_left_eq box27686_28_gram2881_right_eq box27686_28_gram2882_checked box27686_28_gram2883_checked

def box27686_28_gram2879 : Tree 12 := .split 6 0x3210a0512130504343713271 1 7 (-40392062809756) box27686_28_gram2880 box27686_28_gram2881
private theorem box27686_28_gram2879_checked : box27686_28_gram2879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2865_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2879_run box27686_28_gram2879_left_eq box27686_28_gram2879_right_eq box27686_28_gram2880_checked box27686_28_gram2881_checked

def box27686_28_gram2865 : Tree 12 := .split 0 0x0 3 7 (126811997377039) box27686_28_gram2866 box27686_28_gram2879
theorem box27686_28_gram2865_checked : box27686_28_gram2865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram2845_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram2865_run box27686_28_gram2865_left_eq box27686_28_gram2865_right_eq box27686_28_gram2866_checked box27686_28_gram2879_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
