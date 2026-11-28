module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box13.Bounds

/-! # Gram checks for row 27686 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_13_gram892_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram878_right.bind (run row27686Orientation.signs 5 0x954143a7a4715471a371))).map Grid.toRows)
private def box27686_13_gram892_run0 : Option (Grid 12) := box27686_13_gram892_run0Rows.map Grid.ofRows
private theorem box27686_13_gram892_run0_eq : (box27686_13_gram878_right.bind (run row27686Orientation.signs 5 0x954143a7a4715471a371)) = box27686_13_gram892_run0 := by decide +kernel

private theorem box27686_13_gram892_run : box27686_13_gram878_right.bind (run row27686Orientation.signs 5 0x954143a7a4715471a371) = box27686_13_gram892_run0 :=
  box27686_13_gram892_run0_eq

private def box27686_13_gram892_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram892_run0 0 0 1 10 (136710626180799) false).map Grid.toRows)
private def box27686_13_gram892_left : Option (Grid 12) := box27686_13_gram892_leftRows.map Grid.ofRows
private theorem box27686_13_gram892_left_eq : splitChild? row27686Orientation.signs box27686_13_gram892_run0 0 0 1 10 (136710626180799) false = box27686_13_gram892_left := by decide +kernel

private def box27686_13_gram892_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram892_run0 0 0 1 10 (136710626180799) true).map Grid.toRows)
private def box27686_13_gram892_right : Option (Grid 12) := box27686_13_gram892_rightRows.map Grid.ofRows
private theorem box27686_13_gram892_right_eq : splitChild? row27686Orientation.signs box27686_13_gram892_run0 0 0 1 10 (136710626180799) true = box27686_13_gram892_right := by decide +kernel

private theorem box27686_13_gram893_run : box27686_13_gram892_left.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram892_left :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram892_left

private def box27686_13_gram893_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram892_left 0 0 3 7 (50635630354203) false).map Grid.toRows)
private def box27686_13_gram893_left : Option (Grid 12) := box27686_13_gram893_leftRows.map Grid.ofRows
private theorem box27686_13_gram893_left_eq : splitChild? row27686Orientation.signs box27686_13_gram892_left 0 0 3 7 (50635630354203) false = box27686_13_gram893_left := by decide +kernel

private def box27686_13_gram893_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram892_left 0 0 3 7 (50635630354203) true).map Grid.toRows)
private def box27686_13_gram893_right : Option (Grid 12) := box27686_13_gram893_rightRows.map Grid.ofRows
private theorem box27686_13_gram893_right_eq : splitChild? row27686Orientation.signs box27686_13_gram892_left 0 0 3 7 (50635630354203) true = box27686_13_gram893_right := by decide +kernel

private def box27686_13_gram894_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram893_left.bind (run row27686Orientation.signs 4 0x4031923091434371))).map Grid.toRows)
private def box27686_13_gram894_run0 : Option (Grid 12) := box27686_13_gram894_run0Rows.map Grid.ofRows
private theorem box27686_13_gram894_run0_eq : (box27686_13_gram893_left.bind (run row27686Orientation.signs 4 0x4031923091434371)) = box27686_13_gram894_run0 := by decide +kernel

private theorem box27686_13_gram894_run : box27686_13_gram893_left.bind (run row27686Orientation.signs 4 0x4031923091434371) = box27686_13_gram894_run0 :=
  box27686_13_gram894_run0_eq

private def box27686_13_gram894_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram894_run0 0 0 1 7 (-78657869258932) false).map Grid.toRows)
private def box27686_13_gram894_left : Option (Grid 12) := box27686_13_gram894_leftRows.map Grid.ofRows
private theorem box27686_13_gram894_left_eq : splitChild? row27686Orientation.signs box27686_13_gram894_run0 0 0 1 7 (-78657869258932) false = box27686_13_gram894_left := by decide +kernel

private def box27686_13_gram894_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram894_run0 0 0 1 7 (-78657869258932) true).map Grid.toRows)
private def box27686_13_gram894_right : Option (Grid 12) := box27686_13_gram894_rightRows.map Grid.ofRows
private theorem box27686_13_gram894_right_eq : splitChild? row27686Orientation.signs box27686_13_gram894_run0 0 0 1 7 (-78657869258932) true = box27686_13_gram894_right := by decide +kernel

private def box27686_13_gram895_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram894_left.bind (run row27686Orientation.signs 32 0xa094a084a983807387a1a0919031a49084a7a38791748193a9839783987387a1874184a791748793819397839873a0739740914087a384939871a3414031974087a39143a471a371437197317031))).map Grid.toRows)
private def box27686_13_gram895_run0 : Option (Grid 12) := box27686_13_gram895_run0Rows.map Grid.ofRows
private theorem box27686_13_gram895_run0_eq : (box27686_13_gram894_left.bind (run row27686Orientation.signs 32 0xa094a084a983807387a1a0919031a49084a7a38791748193a9839783987387a1874184a791748793819397839873a0739740914087a384939871a3414031974087a39143a471a371437197317031)) = box27686_13_gram895_run0 := by decide +kernel

private def box27686_13_gram895_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram895_run0.bind (run row27686Orientation.signs 7 0xa094a084a983807387a1a0919031))).map Grid.toRows)
private def box27686_13_gram895_run32 : Option (Grid 12) := box27686_13_gram895_run32Rows.map Grid.ofRows
private theorem box27686_13_gram895_run32_eq : (box27686_13_gram895_run0.bind (run row27686Orientation.signs 7 0xa094a084a983807387a1a0919031)) = box27686_13_gram895_run32 := by decide +kernel

private theorem box27686_13_gram895_run : box27686_13_gram894_left.bind (run row27686Orientation.signs 39 0xa094a084a983807387a1a0919031a49084a7a38791748193a9839783987387a1874184a791748793819397839873a0739740914087a384939871a3414031974087a39143a471a371437197317031) = box27686_13_gram895_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0xa094a084a983807387a1a0919031a49084a7a38791748193a9839783987387a1874184a791748793819397839873a0739740914087a384939871a3414031974087a39143a471a371437197317031 box27686_13_gram895_run0_eq (box27686_13_gram895_run32_eq)

def box27686_13_gram895 : Tree 12 := .close 39 0xa094a084a983807387a1a0919031a49084a7a38791748193a9839783987387a1874184a791748793819397839873a0739740914087a384939871a3414031974087a39143a471a371437197317031
private theorem box27686_13_gram895_checked : box27686_13_gram895.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram894_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram895_run (by decide +kernel)

private def box27686_13_gram896_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram894_right.bind (run row27686Orientation.signs 32 0xb2a8b398b265b5738273ba3287a1b7819840b398b19852b6b2659174b2a392a381939783b573807387a1ba81b781847187419031a9409840b398b198b7949174b19381939783807387a18471903198409140b3988193807387a18471874190319840917481939783807387a184719840914081938471984084a7807387a1874190318193984080738471879384938193a983987398719740914087a3a2735273a07353719741a34140313270914375a1a471a37143717031))).map Grid.toRows)
private def box27686_13_gram896_run0 : Option (Grid 12) := box27686_13_gram896_run0Rows.map Grid.ofRows
private theorem box27686_13_gram896_run0_eq : (box27686_13_gram894_right.bind (run row27686Orientation.signs 32 0xb2a8b398b265b5738273ba3287a1b7819840b398b19852b6b2659174b2a392a381939783b573807387a1ba81b781847187419031a9409840b398b198b7949174b19381939783807387a18471903198409140b3988193807387a18471874190319840917481939783807387a184719840914081938471984084a7807387a1874190318193984080738471879384938193a983987398719740914087a3a2735273a07353719741a34140313270914375a1a471a37143717031)) = box27686_13_gram896_run0 := by decide +kernel

private def box27686_13_gram896_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram896_run0.bind (run row27686Orientation.signs 32 0xb2a8b398b265b5738273ba3287a1b7819840b398b19852b6b2659174b2a392a381939783b573807387a1ba81b781847187419031a9409840b398b198b7949174b19381939783807387a18471903198409140b3988193807387a18471874190319840917481939783807387a1847198409140819384719840))).map Grid.toRows)
private def box27686_13_gram896_run32 : Option (Grid 12) := box27686_13_gram896_run32Rows.map Grid.ofRows
private theorem box27686_13_gram896_run32_eq : (box27686_13_gram896_run0.bind (run row27686Orientation.signs 32 0xb2a8b398b265b5738273ba3287a1b7819840b398b19852b6b2659174b2a392a381939783b573807387a1ba81b781847187419031a9409840b398b198b7949174b19381939783807387a18471903198409140b3988193807387a18471874190319840917481939783807387a1847198409140819384719840)) = box27686_13_gram896_run32 := by decide +kernel

private def box27686_13_gram896_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram896_run32.bind (run row27686Orientation.signs 28 0xb2a8b398b265b5738273ba3287a1b7819840b398b19852b6b2659174b2a392a381939783b573807387a1ba81b781847187419031a9409840))).map Grid.toRows)
private def box27686_13_gram896_run64 : Option (Grid 12) := box27686_13_gram896_run64Rows.map Grid.ofRows
private theorem box27686_13_gram896_run64_eq : (box27686_13_gram896_run32.bind (run row27686Orientation.signs 28 0xb2a8b398b265b5738273ba3287a1b7819840b398b19852b6b2659174b2a392a381939783b573807387a1ba81b781847187419031a9409840)) = box27686_13_gram896_run64 := by decide +kernel

private theorem box27686_13_gram896_run : box27686_13_gram894_right.bind (run row27686Orientation.signs 92 0xb2a8b398b265b5738273ba3287a1b7819840b398b19852b6b2659174b2a392a381939783b573807387a1ba81b781847187419031a9409840b398b198b7949174b19381939783807387a18471903198409140b3988193807387a18471874190319840917481939783807387a184719840914081938471984084a7807387a1874190318193984080738471879384938193a983987398719740914087a3a2735273a07353719741a34140313270914375a1a471a37143717031) = box27686_13_gram896_run64 :=
  run_from_eq row27686Orientation.signs 32 60 0xb2a8b398b265b5738273ba3287a1b7819840b398b19852b6b2659174b2a392a381939783b573807387a1ba81b781847187419031a9409840b398b198b7949174b19381939783807387a18471903198409140b3988193807387a18471874190319840917481939783807387a184719840914081938471984084a7807387a1874190318193984080738471879384938193a983987398719740914087a3a2735273a07353719741a34140313270914375a1a471a37143717031 box27686_13_gram896_run0_eq (run_from_eq row27686Orientation.signs 32 28 0xb2a8b398b265b5738273ba3287a1b7819840b398b19852b6b2659174b2a392a381939783b573807387a1ba81b781847187419031a9409840b398b198b7949174b19381939783807387a18471903198409140b3988193807387a18471874190319840917481939783807387a1847198409140819384719840 box27686_13_gram896_run32_eq (box27686_13_gram896_run64_eq))

private def box27686_13_gram896_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram896_run64 0 0 1 10 (125100074796425) false).map Grid.toRows)
private def box27686_13_gram896_left : Option (Grid 12) := box27686_13_gram896_leftRows.map Grid.ofRows
private theorem box27686_13_gram896_left_eq : splitChild? row27686Orientation.signs box27686_13_gram896_run64 0 0 1 10 (125100074796425) false = box27686_13_gram896_left := by decide +kernel

private def box27686_13_gram896_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram896_run64 0 0 1 10 (125100074796425) true).map Grid.toRows)
private def box27686_13_gram896_right : Option (Grid 12) := box27686_13_gram896_rightRows.map Grid.ofRows
private theorem box27686_13_gram896_right_eq : splitChild? row27686Orientation.signs box27686_13_gram896_run64 0 0 1 10 (125100074796425) true = box27686_13_gram896_right := by decide +kernel

private def box27686_13_gram897_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram896_left.bind (run row27686Orientation.signs 12 0x52b6b2a3b573a2735273b792ba3275a1a371a34192a09740))).map Grid.toRows)
private def box27686_13_gram897_run0 : Option (Grid 12) := box27686_13_gram897_run0Rows.map Grid.ofRows
private theorem box27686_13_gram897_run0_eq : (box27686_13_gram896_left.bind (run row27686Orientation.signs 12 0x52b6b2a3b573a2735273b792ba3275a1a371a34192a09740)) = box27686_13_gram897_run0 := by decide +kernel

private theorem box27686_13_gram897_run : box27686_13_gram896_left.bind (run row27686Orientation.signs 12 0x52b6b2a3b573a2735273b792ba3275a1a371a34192a09740) = box27686_13_gram897_run0 :=
  box27686_13_gram897_run0_eq

def box27686_13_gram897 : Tree 12 := .close 12 0x52b6b2a3b573a2735273b792ba3275a1a371a34192a09740
private theorem box27686_13_gram897_checked : box27686_13_gram897.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram896_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram897_run (by decide +kernel)

private def box27686_13_gram898_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram896_right.bind (run row27686Orientation.signs 7 0x52b6b2a3b573a273527375a1a341))).map Grid.toRows)
private def box27686_13_gram898_run0 : Option (Grid 12) := box27686_13_gram898_run0Rows.map Grid.ofRows
private theorem box27686_13_gram898_run0_eq : (box27686_13_gram896_right.bind (run row27686Orientation.signs 7 0x52b6b2a3b573a273527375a1a341)) = box27686_13_gram898_run0 := by decide +kernel

private theorem box27686_13_gram898_run : box27686_13_gram896_right.bind (run row27686Orientation.signs 7 0x52b6b2a3b573a273527375a1a341) = box27686_13_gram898_run0 :=
  box27686_13_gram898_run0_eq

def box27686_13_gram898 : Tree 12 := .close 7 0x52b6b2a3b573a273527375a1a341
private theorem box27686_13_gram898_checked : box27686_13_gram898.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram896_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram898_run (by decide +kernel)

def box27686_13_gram896 : Tree 12 := .split 92 0xb2a8b398b265b5738273ba3287a1b7819840b398b19852b6b2659174b2a392a381939783b573807387a1ba81b781847187419031a9409840b398b198b7949174b19381939783807387a18471903198409140b3988193807387a18471874190319840917481939783807387a184719840914081938471984084a7807387a1874190318193984080738471879384938193a983987398719740914087a3a2735273a07353719741a34140313270914375a1a471a37143717031 1 10 (125100074796425) box27686_13_gram897 box27686_13_gram898
private theorem box27686_13_gram896_checked : box27686_13_gram896.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram894_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram896_run box27686_13_gram896_left_eq box27686_13_gram896_right_eq box27686_13_gram897_checked box27686_13_gram898_checked

def box27686_13_gram894 : Tree 12 := .split 4 0x4031923091434371 1 7 (-78657869258932) box27686_13_gram895 box27686_13_gram896
private theorem box27686_13_gram894_checked : box27686_13_gram894.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram893_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram894_run box27686_13_gram894_left_eq box27686_13_gram894_right_eq box27686_13_gram895_checked box27686_13_gram896_checked

private def box27686_13_gram899_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram893_right.bind (run row27686Orientation.signs 4 0x9140403191434371))).map Grid.toRows)
private def box27686_13_gram899_run0 : Option (Grid 12) := box27686_13_gram899_run0Rows.map Grid.ofRows
private theorem box27686_13_gram899_run0_eq : (box27686_13_gram893_right.bind (run row27686Orientation.signs 4 0x9140403191434371)) = box27686_13_gram899_run0 := by decide +kernel

private theorem box27686_13_gram899_run : box27686_13_gram893_right.bind (run row27686Orientation.signs 4 0x9140403191434371) = box27686_13_gram899_run0 :=
  box27686_13_gram899_run0_eq

private def box27686_13_gram899_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram899_run0 0 0 1 7 (-78657869258932) false).map Grid.toRows)
private def box27686_13_gram899_left : Option (Grid 12) := box27686_13_gram899_leftRows.map Grid.ofRows
private theorem box27686_13_gram899_left_eq : splitChild? row27686Orientation.signs box27686_13_gram899_run0 0 0 1 7 (-78657869258932) false = box27686_13_gram899_left := by decide +kernel

private def box27686_13_gram899_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram899_run0 0 0 1 7 (-78657869258932) true).map Grid.toRows)
private def box27686_13_gram899_right : Option (Grid 12) := box27686_13_gram899_rightRows.map Grid.ofRows
private theorem box27686_13_gram899_right_eq : splitChild? row27686Orientation.signs box27686_13_gram899_run0 0 0 1 7 (-78657869258932) true = box27686_13_gram899_right := by decide +kernel

private def box27686_13_gram900_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram899_left.bind (run row27686Orientation.signs 28 0x93a8a387a983987387a1874184a0a940a084849381939873807397409140981087a3a0738073a341403187a39143a471a371437197417031))).map Grid.toRows)
private def box27686_13_gram900_run0 : Option (Grid 12) := box27686_13_gram900_run0Rows.map Grid.ofRows
private theorem box27686_13_gram900_run0_eq : (box27686_13_gram899_left.bind (run row27686Orientation.signs 28 0x93a8a387a983987387a1874184a0a940a084849381939873807397409140981087a3a0738073a341403187a39143a471a371437197417031)) = box27686_13_gram900_run0 := by decide +kernel

private theorem box27686_13_gram900_run : box27686_13_gram899_left.bind (run row27686Orientation.signs 28 0x93a8a387a983987387a1874184a0a940a084849381939873807397409140981087a3a0738073a341403187a39143a471a371437197417031) = box27686_13_gram900_run0 :=
  box27686_13_gram900_run0_eq

def box27686_13_gram900 : Tree 12 := .close 28 0x93a8a387a983987387a1874184a0a940a084849381939873807397409140981087a3a0738073a341403187a39143a471a371437197417031
private theorem box27686_13_gram900_checked : box27686_13_gram900.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram899_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram900_run (by decide +kernel)

private def box27686_13_gram901_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram899_right.bind (run row27686Orientation.signs 32 0xb1626152b281b19882a752b6b265b184917481939783b573b2738273917387a1b78187419840b398b1989174b193819397839173807387a1847190319840b39884a7b794b184917481939783807387a1a48184718741903184a7917481939783987387a187418493819398739843847198a084a0a9409740914087a38493a98352732173a073807398715371a34140313270974087a3914375a1a471a371437197417031))).map Grid.toRows)
private def box27686_13_gram901_run0 : Option (Grid 12) := box27686_13_gram901_run0Rows.map Grid.ofRows
private theorem box27686_13_gram901_run0_eq : (box27686_13_gram899_right.bind (run row27686Orientation.signs 32 0xb1626152b281b19882a752b6b265b184917481939783b573b2738273917387a1b78187419840b398b1989174b193819397839173807387a1847190319840b39884a7b794b184917481939783807387a1a48184718741903184a7917481939783987387a187418493819398739843847198a084a0a9409740914087a38493a98352732173a073807398715371a34140313270974087a3914375a1a471a371437197417031)) = box27686_13_gram901_run0 := by decide +kernel

private def box27686_13_gram901_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram901_run0.bind (run row27686Orientation.signs 32 0xb1626152b281b19882a752b6b265b184917481939783b573b2738273917387a1b78187419840b398b1989174b193819397839173807387a1847190319840b39884a7b794b184917481939783807387a1a48184718741903184a7917481939783987387a1))).map Grid.toRows)
private def box27686_13_gram901_run32 : Option (Grid 12) := box27686_13_gram901_run32Rows.map Grid.ofRows
private theorem box27686_13_gram901_run32_eq : (box27686_13_gram901_run0.bind (run row27686Orientation.signs 32 0xb1626152b281b19882a752b6b265b184917481939783b573b2738273917387a1b78187419840b398b1989174b193819397839173807387a1847190319840b39884a7b794b184917481939783807387a1a48184718741903184a7917481939783987387a1)) = box27686_13_gram901_run32 := by decide +kernel

private def box27686_13_gram901_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram901_run32.bind (run row27686Orientation.signs 18 0xb1626152b281b19882a752b6b265b184917481939783b573b2738273917387a1b7818741))).map Grid.toRows)
private def box27686_13_gram901_run64 : Option (Grid 12) := box27686_13_gram901_run64Rows.map Grid.ofRows
private theorem box27686_13_gram901_run64_eq : (box27686_13_gram901_run32.bind (run row27686Orientation.signs 18 0xb1626152b281b19882a752b6b265b184917481939783b573b2738273917387a1b7818741)) = box27686_13_gram901_run64 := by decide +kernel

private theorem box27686_13_gram901_run : box27686_13_gram899_right.bind (run row27686Orientation.signs 82 0xb1626152b281b19882a752b6b265b184917481939783b573b2738273917387a1b78187419840b398b1989174b193819397839173807387a1847190319840b39884a7b794b184917481939783807387a1a48184718741903184a7917481939783987387a187418493819398739843847198a084a0a9409740914087a38493a98352732173a073807398715371a34140313270974087a3914375a1a471a371437197417031) = box27686_13_gram901_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0xb1626152b281b19882a752b6b265b184917481939783b573b2738273917387a1b78187419840b398b1989174b193819397839173807387a1847190319840b39884a7b794b184917481939783807387a1a48184718741903184a7917481939783987387a187418493819398739843847198a084a0a9409740914087a38493a98352732173a073807398715371a34140313270974087a3914375a1a471a371437197417031 box27686_13_gram901_run0_eq (run_from_eq row27686Orientation.signs 32 18 0xb1626152b281b19882a752b6b265b184917481939783b573b2738273917387a1b78187419840b398b1989174b193819397839173807387a1847190319840b39884a7b794b184917481939783807387a1a48184718741903184a7917481939783987387a1 box27686_13_gram901_run32_eq (box27686_13_gram901_run64_eq))

def box27686_13_gram901 : Tree 12 := .close 82 0xb1626152b281b19882a752b6b265b184917481939783b573b2738273917387a1b78187419840b398b1989174b193819397839173807387a1847190319840b39884a7b794b184917481939783807387a1a48184718741903184a7917481939783987387a187418493819398739843847198a084a0a9409740914087a38493a98352732173a073807398715371a34140313270974087a3914375a1a471a371437197417031
private theorem box27686_13_gram901_checked : box27686_13_gram901.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram899_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram901_run (by decide +kernel)

def box27686_13_gram899 : Tree 12 := .split 4 0x9140403191434371 1 7 (-78657869258932) box27686_13_gram900 box27686_13_gram901
private theorem box27686_13_gram899_checked : box27686_13_gram899.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram893_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram899_run box27686_13_gram899_left_eq box27686_13_gram899_right_eq box27686_13_gram900_checked box27686_13_gram901_checked

def box27686_13_gram893 : Tree 12 := .split 0 0x0 3 7 (50635630354203) box27686_13_gram894 box27686_13_gram899
private theorem box27686_13_gram893_checked : box27686_13_gram893.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram892_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram893_run box27686_13_gram893_left_eq box27686_13_gram893_right_eq box27686_13_gram894_checked box27686_13_gram899_checked

private theorem box27686_13_gram902_run : box27686_13_gram892_right.bind (run row27686Orientation.signs 0 0x0) = box27686_13_gram892_right :=
  run_from_zero row27686Orientation.signs 0 box27686_13_gram892_right

private def box27686_13_gram902_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram892_right 0 0 3 7 (50635630354203) false).map Grid.toRows)
private def box27686_13_gram902_left : Option (Grid 12) := box27686_13_gram902_leftRows.map Grid.ofRows
private theorem box27686_13_gram902_left_eq : splitChild? row27686Orientation.signs box27686_13_gram892_right 0 0 3 7 (50635630354203) false = box27686_13_gram902_left := by decide +kernel

private def box27686_13_gram902_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram892_right 0 0 3 7 (50635630354203) true).map Grid.toRows)
private def box27686_13_gram902_right : Option (Grid 12) := box27686_13_gram902_rightRows.map Grid.ofRows
private theorem box27686_13_gram902_right_eq : splitChild? row27686Orientation.signs box27686_13_gram892_right 0 0 3 7 (50635630354203) true = box27686_13_gram902_right := by decide +kernel

private def box27686_13_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram902_left.bind (run row27686Orientation.signs 5 0x914087a3a34140314371))).map Grid.toRows)
private def box27686_13_gram903_run0 : Option (Grid 12) := box27686_13_gram903_run0Rows.map Grid.ofRows
private theorem box27686_13_gram903_run0_eq : (box27686_13_gram902_left.bind (run row27686Orientation.signs 5 0x914087a3a34140314371)) = box27686_13_gram903_run0 := by decide +kernel

private theorem box27686_13_gram903_run : box27686_13_gram902_left.bind (run row27686Orientation.signs 5 0x914087a3a34140314371) = box27686_13_gram903_run0 :=
  box27686_13_gram903_run0_eq

private def box27686_13_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram903_run0 0 0 1 7 (-78657869258932) false).map Grid.toRows)
private def box27686_13_gram903_left : Option (Grid 12) := box27686_13_gram903_leftRows.map Grid.ofRows
private theorem box27686_13_gram903_left_eq : splitChild? row27686Orientation.signs box27686_13_gram903_run0 0 0 1 7 (-78657869258932) false = box27686_13_gram903_left := by decide +kernel

private def box27686_13_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram903_run0 0 0 1 7 (-78657869258932) true).map Grid.toRows)
private def box27686_13_gram903_right : Option (Grid 12) := box27686_13_gram903_rightRows.map Grid.ofRows
private theorem box27686_13_gram903_right_eq : splitChild? row27686Orientation.signs box27686_13_gram903_run0 0 0 1 7 (-78657869258932) true = box27686_13_gram903_right := by decide +kernel

private def box27686_13_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram903_left.bind (run row27686Orientation.signs 23 0x984084a78793849380739840974084a787a38493927363725371a341403132708073507375a1a471437197417031))).map Grid.toRows)
private def box27686_13_gram904_run0 : Option (Grid 12) := box27686_13_gram904_run0Rows.map Grid.ofRows
private theorem box27686_13_gram904_run0_eq : (box27686_13_gram903_left.bind (run row27686Orientation.signs 23 0x984084a78793849380739840974084a787a38493927363725371a341403132708073507375a1a471437197417031)) = box27686_13_gram904_run0 := by decide +kernel

private theorem box27686_13_gram904_run : box27686_13_gram903_left.bind (run row27686Orientation.signs 23 0x984084a78793849380739840974084a787a38493927363725371a341403132708073507375a1a471437197417031) = box27686_13_gram904_run0 :=
  box27686_13_gram904_run0_eq

private def box27686_13_gram904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram904_run0 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram904_left : Option (Grid 12) := box27686_13_gram904_leftRows.map Grid.ofRows
private theorem box27686_13_gram904_left_eq : splitChild? row27686Orientation.signs box27686_13_gram904_run0 0 0 1 10 (148321177565173) false = box27686_13_gram904_left := by decide +kernel

private def box27686_13_gram904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram904_run0 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram904_right : Option (Grid 12) := box27686_13_gram904_rightRows.map Grid.ofRows
private theorem box27686_13_gram904_right_eq : splitChild? row27686Orientation.signs box27686_13_gram904_run0 0 0 1 10 (148321177565173) true = box27686_13_gram904_right := by decide +kernel

private def box27686_13_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram904_left.bind (run row27686Orientation.signs 20 0x52b6b2a3b573b792b398b79498a397a392a3a9839873a2735273a34192a0a94087a3a073a471a371))).map Grid.toRows)
private def box27686_13_gram905_run0 : Option (Grid 12) := box27686_13_gram905_run0Rows.map Grid.ofRows
private theorem box27686_13_gram905_run0_eq : (box27686_13_gram904_left.bind (run row27686Orientation.signs 20 0x52b6b2a3b573b792b398b79498a397a392a3a9839873a2735273a34192a0a94087a3a073a471a371)) = box27686_13_gram905_run0 := by decide +kernel

private theorem box27686_13_gram905_run : box27686_13_gram904_left.bind (run row27686Orientation.signs 20 0x52b6b2a3b573b792b398b79498a397a392a3a9839873a2735273a34192a0a94087a3a073a471a371) = box27686_13_gram905_run0 :=
  box27686_13_gram905_run0_eq

def box27686_13_gram905 : Tree 12 := .close 20 0x52b6b2a3b573b792b398b79498a397a392a3a9839873a2735273a34192a0a94087a3a073a471a371
private theorem box27686_13_gram905_checked : box27686_13_gram905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram904_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram905_run (by decide +kernel)

private def box27686_13_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram904_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762161a58193987382732173914376a2a62132a09740914061a587a390a38793a983a2732173a65363525371a341403132a0a94043a7a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_13_gram906_run0 : Option (Grid 12) := box27686_13_gram906_run0Rows.map Grid.ofRows
private theorem box27686_13_gram906_run0_eq : (box27686_13_gram904_right.bind (run row27686Orientation.signs 32 0x86b996b898b696718621762161a58193987382732173914376a2a62132a09740914061a587a390a38793a983a2732173a65363525371a341403132a0a94043a7a2735273a07375a1a471a051a341)) = box27686_13_gram906_run0 := by decide +kernel

private def box27686_13_gram906_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram906_run0.bind (run row27686Orientation.signs 7 0x86b996b898b696718621762161a5))).map Grid.toRows)
private def box27686_13_gram906_run32 : Option (Grid 12) := box27686_13_gram906_run32Rows.map Grid.ofRows
private theorem box27686_13_gram906_run32_eq : (box27686_13_gram906_run0.bind (run row27686Orientation.signs 7 0x86b996b898b696718621762161a5)) = box27686_13_gram906_run32 := by decide +kernel

private theorem box27686_13_gram906_run : box27686_13_gram904_right.bind (run row27686Orientation.signs 39 0x86b996b898b696718621762161a58193987382732173914376a2a62132a09740914061a587a390a38793a983a2732173a65363525371a341403132a0a94043a7a2735273a07375a1a471a051a341) = box27686_13_gram906_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x86b996b898b696718621762161a58193987382732173914376a2a62132a09740914061a587a390a38793a983a2732173a65363525371a341403132a0a94043a7a2735273a07375a1a471a051a341 box27686_13_gram906_run0_eq (box27686_13_gram906_run32_eq)

def box27686_13_gram906 : Tree 12 := .close 39 0x86b996b898b696718621762161a58193987382732173914376a2a62132a09740914061a587a390a38793a983a2732173a65363525371a341403132a0a94043a7a2735273a07375a1a471a051a341
private theorem box27686_13_gram906_checked : box27686_13_gram906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram904_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram906_run (by decide +kernel)

def box27686_13_gram904 : Tree 12 := .split 23 0x984084a78793849380739840974084a787a38493927363725371a341403132708073507375a1a471437197417031 1 10 (148321177565173) box27686_13_gram905 box27686_13_gram906
private theorem box27686_13_gram904_checked : box27686_13_gram904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram903_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram904_run box27686_13_gram904_left_eq box27686_13_gram904_right_eq box27686_13_gram905_checked box27686_13_gram906_checked

private def box27686_13_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram903_right.bind (run row27686Orientation.signs 12 0x2173507363725371403132709143a07275a1a47143717031))).map Grid.toRows)
private def box27686_13_gram907_run0 : Option (Grid 12) := box27686_13_gram907_run0Rows.map Grid.ofRows
private theorem box27686_13_gram907_run0_eq : (box27686_13_gram903_right.bind (run row27686Orientation.signs 12 0x2173507363725371403132709143a07275a1a47143717031)) = box27686_13_gram907_run0 := by decide +kernel

private theorem box27686_13_gram907_run : box27686_13_gram903_right.bind (run row27686Orientation.signs 12 0x2173507363725371403132709143a07275a1a47143717031) = box27686_13_gram907_run0 :=
  box27686_13_gram907_run0_eq

private def box27686_13_gram907_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram907_run0 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram907_left : Option (Grid 12) := box27686_13_gram907_leftRows.map Grid.ofRows
private theorem box27686_13_gram907_left_eq : splitChild? row27686Orientation.signs box27686_13_gram907_run0 0 0 1 10 (148321177565173) false = box27686_13_gram907_left := by decide +kernel

private def box27686_13_gram907_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram907_run0 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram907_right : Option (Grid 12) := box27686_13_gram907_rightRows.map Grid.ofRows
private theorem box27686_13_gram907_right_eq : splitChild? row27686Orientation.signs box27686_13_gram907_run0 0 0 1 10 (148321177565173) true = box27686_13_gram907_right := by decide +kernel

private def box27686_13_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram907_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a581939671a6218621762198409740914061a590a381938273807376a28471a621a9409840914061a597a387a390a38493a983a2738073a653635284715371a341a940984084a787a380a35273a073807387a175a182a1a471a371a051a341))).map Grid.toRows)
private def box27686_13_gram908_run0 : Option (Grid 12) := box27686_13_gram908_run0Rows.map Grid.ofRows
private theorem box27686_13_gram908_run0_eq : (box27686_13_gram907_left.bind (run row27686Orientation.signs 32 0x826186b996b898b661a581939671a6218621762198409740914061a590a381938273807376a28471a621a9409840914061a597a387a390a38493a983a2738073a653635284715371a341a940984084a787a380a35273a073807387a175a182a1a471a371a051a341)) = box27686_13_gram908_run0 := by decide +kernel

private def box27686_13_gram908_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram908_run0.bind (run row27686Orientation.signs 20 0x826186b996b898b661a581939671a6218621762198409740914061a590a381938273807376a28471))).map Grid.toRows)
private def box27686_13_gram908_run32 : Option (Grid 12) := box27686_13_gram908_run32Rows.map Grid.ofRows
private theorem box27686_13_gram908_run32_eq : (box27686_13_gram908_run0.bind (run row27686Orientation.signs 20 0x826186b996b898b661a581939671a6218621762198409740914061a590a381938273807376a28471)) = box27686_13_gram908_run32 := by decide +kernel

private theorem box27686_13_gram908_run : box27686_13_gram907_left.bind (run row27686Orientation.signs 52 0x826186b996b898b661a581939671a6218621762198409740914061a590a381938273807376a28471a621a9409840914061a597a387a390a38493a983a2738073a653635284715371a341a940984084a787a380a35273a073807387a175a182a1a471a371a051a341) = box27686_13_gram908_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x826186b996b898b661a581939671a6218621762198409740914061a590a381938273807376a28471a621a9409840914061a597a387a390a38493a983a2738073a653635284715371a341a940984084a787a380a35273a073807387a175a182a1a471a371a051a341 box27686_13_gram908_run0_eq (box27686_13_gram908_run32_eq)

def box27686_13_gram908 : Tree 12 := .close 52 0x826186b996b898b661a581939671a6218621762198409740914061a590a381938273807376a28471a621a9409840914061a597a387a390a38493a983a2738073a653635284715371a341a940984084a787a380a35273a073807387a175a182a1a471a371a051a341
private theorem box27686_13_gram908_checked : box27686_13_gram908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram907_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram908_run (by decide +kernel)

private def box27686_13_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram907_right.bind (run row27686Orientation.signs 32 0x409884a798b68732967182619731862186b998b661a59671a6218621762161a59873a273827321739143a62132a098409740914043a761a587a38493a273a0738073a65376539043635284715371a34197314031984084a743a7a67587a380a3527387a175a182a1a471a051a341))).map Grid.toRows)
private def box27686_13_gram909_run0 : Option (Grid 12) := box27686_13_gram909_run0Rows.map Grid.ofRows
private theorem box27686_13_gram909_run0_eq : (box27686_13_gram907_right.bind (run row27686Orientation.signs 32 0x409884a798b68732967182619731862186b998b661a59671a6218621762161a59873a273827321739143a62132a098409740914043a761a587a38493a273a0738073a65376539043635284715371a34197314031984084a743a7a67587a380a3527387a175a182a1a471a051a341)) = box27686_13_gram909_run0 := by decide +kernel

private def box27686_13_gram909_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram909_run0.bind (run row27686Orientation.signs 23 0x409884a798b68732967182619731862186b998b661a59671a6218621762161a59873a273827321739143a62132a0))).map Grid.toRows)
private def box27686_13_gram909_run32 : Option (Grid 12) := box27686_13_gram909_run32Rows.map Grid.ofRows
private theorem box27686_13_gram909_run32_eq : (box27686_13_gram909_run0.bind (run row27686Orientation.signs 23 0x409884a798b68732967182619731862186b998b661a59671a6218621762161a59873a273827321739143a62132a0)) = box27686_13_gram909_run32 := by decide +kernel

private theorem box27686_13_gram909_run : box27686_13_gram907_right.bind (run row27686Orientation.signs 55 0x409884a798b68732967182619731862186b998b661a59671a6218621762161a59873a273827321739143a62132a098409740914043a761a587a38493a273a0738073a65376539043635284715371a34197314031984084a743a7a67587a380a3527387a175a182a1a471a051a341) = box27686_13_gram909_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x409884a798b68732967182619731862186b998b661a59671a6218621762161a59873a273827321739143a62132a098409740914043a761a587a38493a273a0738073a65376539043635284715371a34197314031984084a743a7a67587a380a3527387a175a182a1a471a051a341 box27686_13_gram909_run0_eq (box27686_13_gram909_run32_eq)

def box27686_13_gram909 : Tree 12 := .close 55 0x409884a798b68732967182619731862186b998b661a59671a6218621762161a59873a273827321739143a62132a098409740914043a761a587a38493a273a0738073a65376539043635284715371a34197314031984084a743a7a67587a380a3527387a175a182a1a471a051a341
private theorem box27686_13_gram909_checked : box27686_13_gram909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram907_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram909_run (by decide +kernel)

def box27686_13_gram907 : Tree 12 := .split 12 0x2173507363725371403132709143a07275a1a47143717031 1 10 (148321177565173) box27686_13_gram908 box27686_13_gram909
private theorem box27686_13_gram907_checked : box27686_13_gram907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram903_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram907_run box27686_13_gram907_left_eq box27686_13_gram907_right_eq box27686_13_gram908_checked box27686_13_gram909_checked

def box27686_13_gram903 : Tree 12 := .split 5 0x914087a3a34140314371 1 7 (-78657869258932) box27686_13_gram904 box27686_13_gram907
private theorem box27686_13_gram903_checked : box27686_13_gram903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram902_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram903_run box27686_13_gram903_left_eq box27686_13_gram903_right_eq box27686_13_gram904_checked box27686_13_gram907_checked

private def box27686_13_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram902_right.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_13_gram910_run0 : Option (Grid 12) := box27686_13_gram910_run0Rows.map Grid.ofRows
private theorem box27686_13_gram910_run0_eq : (box27686_13_gram902_right.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_13_gram910_run0 := by decide +kernel

private theorem box27686_13_gram910_run : box27686_13_gram902_right.bind (run row27686Orientation.signs 2 0x91434371) = box27686_13_gram910_run0 :=
  box27686_13_gram910_run0_eq

private def box27686_13_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram910_run0 0 0 1 7 (-78657869258932) false).map Grid.toRows)
private def box27686_13_gram910_left : Option (Grid 12) := box27686_13_gram910_leftRows.map Grid.ofRows
private theorem box27686_13_gram910_left_eq : splitChild? row27686Orientation.signs box27686_13_gram910_run0 0 0 1 7 (-78657869258932) false = box27686_13_gram910_left := by decide +kernel

private def box27686_13_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram910_run0 0 0 1 7 (-78657869258932) true).map Grid.toRows)
private def box27686_13_gram910_right : Option (Grid 12) := box27686_13_gram910_rightRows.map Grid.ofRows
private theorem box27686_13_gram910_right_eq : splitChild? row27686Orientation.signs box27686_13_gram910_run0 0 0 1 7 (-78657869258932) true = box27686_13_gram910_right := by decide +kernel

private def box27686_13_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram910_left.bind (run row27686Orientation.signs 9 0x92732173403132705073a471437197317031))).map Grid.toRows)
private def box27686_13_gram911_run0 : Option (Grid 12) := box27686_13_gram911_run0Rows.map Grid.ofRows
private theorem box27686_13_gram911_run0_eq : (box27686_13_gram910_left.bind (run row27686Orientation.signs 9 0x92732173403132705073a471437197317031)) = box27686_13_gram911_run0 := by decide +kernel

private theorem box27686_13_gram911_run : box27686_13_gram910_left.bind (run row27686Orientation.signs 9 0x92732173403132705073a471437197317031) = box27686_13_gram911_run0 :=
  box27686_13_gram911_run0_eq

private def box27686_13_gram911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram911_run0 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram911_left : Option (Grid 12) := box27686_13_gram911_leftRows.map Grid.ofRows
private theorem box27686_13_gram911_left_eq : splitChild? row27686Orientation.signs box27686_13_gram911_run0 0 0 1 10 (148321177565173) false = box27686_13_gram911_left := by decide +kernel

private def box27686_13_gram911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram911_run0 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram911_right : Option (Grid 12) := box27686_13_gram911_rightRows.map Grid.ofRows
private theorem box27686_13_gram911_right_eq : splitChild? row27686Orientation.signs box27686_13_gram911_run0 0 0 1 10 (148321177565173) true = box27686_13_gram911_right := by decide +kernel

private def box27686_13_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram911_left.bind (run row27686Orientation.signs 25 0x52b6b2a3b5735273b792b398b79498a397a392a3a9839873a273a341a9409840974084a787a380a3a07375a1a471a051a341))).map Grid.toRows)
private def box27686_13_gram912_run0 : Option (Grid 12) := box27686_13_gram912_run0Rows.map Grid.ofRows
private theorem box27686_13_gram912_run0_eq : (box27686_13_gram911_left.bind (run row27686Orientation.signs 25 0x52b6b2a3b5735273b792b398b79498a397a392a3a9839873a273a341a9409840974084a787a380a3a07375a1a471a051a341)) = box27686_13_gram912_run0 := by decide +kernel

private theorem box27686_13_gram912_run : box27686_13_gram911_left.bind (run row27686Orientation.signs 25 0x52b6b2a3b5735273b792b398b79498a397a392a3a9839873a273a341a9409840974084a787a380a3a07375a1a471a051a341) = box27686_13_gram912_run0 :=
  box27686_13_gram912_run0_eq

def box27686_13_gram912 : Tree 12 := .close 25 0x52b6b2a3b5735273b792b398b79498a397a392a3a9839873a273a341a9409840974084a787a380a3a07375a1a471a051a341
private theorem box27686_13_gram912_checked : box27686_13_gram912.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram911_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram912_run (by decide +kernel)

private def box27686_13_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram911_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b982a796a561a5879381939873957396729571a62192a0a9409740914061a587a390a3a983a27382732173914376a2a3414031a62132a0a940984084a743a761a5a67587a380a3a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_13_gram913_run0 : Option (Grid 12) := box27686_13_gram913_run0Rows.map Grid.ofRows
private theorem box27686_13_gram913_run0_eq : (box27686_13_gram911_right.bind (run row27686Orientation.signs 32 0x98b696718621762186b982a796a561a5879381939873957396729571a62192a0a9409740914061a587a390a3a983a27382732173914376a2a3414031a62132a0a940984084a743a761a5a67587a380a3a273a07375a1a471a051a341)) = box27686_13_gram913_run0 := by decide +kernel

private def box27686_13_gram913_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram913_run0.bind (run row27686Orientation.signs 14 0x98b696718621762186b982a796a561a5879381939873957396729571))).map Grid.toRows)
private def box27686_13_gram913_run32 : Option (Grid 12) := box27686_13_gram913_run32Rows.map Grid.ofRows
private theorem box27686_13_gram913_run32_eq : (box27686_13_gram913_run0.bind (run row27686Orientation.signs 14 0x98b696718621762186b982a796a561a5879381939873957396729571)) = box27686_13_gram913_run32 := by decide +kernel

private theorem box27686_13_gram913_run : box27686_13_gram911_right.bind (run row27686Orientation.signs 46 0x98b696718621762186b982a796a561a5879381939873957396729571a62192a0a9409740914061a587a390a3a983a27382732173914376a2a3414031a62132a0a940984084a743a761a5a67587a380a3a273a07375a1a471a051a341) = box27686_13_gram913_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x98b696718621762186b982a796a561a5879381939873957396729571a62192a0a9409740914061a587a390a3a983a27382732173914376a2a3414031a62132a0a940984084a743a761a5a67587a380a3a273a07375a1a471a051a341 box27686_13_gram913_run0_eq (box27686_13_gram913_run32_eq)

def box27686_13_gram913 : Tree 12 := .close 46 0x98b696718621762186b982a796a561a5879381939873957396729571a62192a0a9409740914061a587a390a3a983a27382732173914376a2a3414031a62132a0a940984084a743a761a5a67587a380a3a273a07375a1a471a051a341
private theorem box27686_13_gram913_checked : box27686_13_gram913.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram911_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram913_run (by decide +kernel)

def box27686_13_gram911 : Tree 12 := .split 9 0x92732173403132705073a471437197317031 1 10 (148321177565173) box27686_13_gram912 box27686_13_gram913
private theorem box27686_13_gram911_checked : box27686_13_gram911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram910_left = true :=
  Tree.checkToFrom_split_eq box27686_13_gram911_run box27686_13_gram911_left_eq box27686_13_gram911_right_eq box27686_13_gram912_checked box27686_13_gram913_checked

private def box27686_13_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram910_right.bind (run row27686Orientation.signs 22 0x849363729840974091402173a07380737653637253714031327084a787a3507375a1a471a371437197317031))).map Grid.toRows)
private def box27686_13_gram914_run0 : Option (Grid 12) := box27686_13_gram914_run0Rows.map Grid.ofRows
private theorem box27686_13_gram914_run0_eq : (box27686_13_gram910_right.bind (run row27686Orientation.signs 22 0x849363729840974091402173a07380737653637253714031327084a787a3507375a1a471a371437197317031)) = box27686_13_gram914_run0 := by decide +kernel

private theorem box27686_13_gram914_run : box27686_13_gram910_right.bind (run row27686Orientation.signs 22 0x849363729840974091402173a07380737653637253714031327084a787a3507375a1a471a371437197317031) = box27686_13_gram914_run0 :=
  box27686_13_gram914_run0_eq

private def box27686_13_gram914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram914_run0 0 0 1 10 (148321177565173) false).map Grid.toRows)
private def box27686_13_gram914_left : Option (Grid 12) := box27686_13_gram914_leftRows.map Grid.ofRows
private theorem box27686_13_gram914_left_eq : splitChild? row27686Orientation.signs box27686_13_gram914_run0 0 0 1 10 (148321177565173) false = box27686_13_gram914_left := by decide +kernel

private def box27686_13_gram914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_13_gram914_run0 0 0 1 10 (148321177565173) true).map Grid.toRows)
private def box27686_13_gram914_right : Option (Grid 12) := box27686_13_gram914_rightRows.map Grid.ofRows
private theorem box27686_13_gram914_right_eq : splitChild? row27686Orientation.signs box27686_13_gram914_run0 0 0 1 10 (148321177565173) true = box27686_13_gram914_right := by decide +kernel

private def box27686_13_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram914_left.bind (run row27686Orientation.signs 32 0x608280726072769160818261862186b996b882a796a561a5819382738073967195718741a6218621a94098409740914061a587a382a390a384938193a98397839873827380738471a0518741a34150314031a621a94043a761a587a3849381939873a273a65376539143635284715371a341984084a743a787a380a3527387a175a1a471a371a051a341))).map Grid.toRows)
private def box27686_13_gram915_run0 : Option (Grid 12) := box27686_13_gram915_run0Rows.map Grid.ofRows
private theorem box27686_13_gram915_run0_eq : (box27686_13_gram914_left.bind (run row27686Orientation.signs 32 0x608280726072769160818261862186b996b882a796a561a5819382738073967195718741a6218621a94098409740914061a587a382a390a384938193a98397839873827380738471a0518741a34150314031a621a94043a761a587a3849381939873a273a65376539143635284715371a341984084a743a787a380a3527387a175a1a471a371a051a341)) = box27686_13_gram915_run0 := by decide +kernel

private def box27686_13_gram915_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram915_run0.bind (run row27686Orientation.signs 32 0x608280726072769160818261862186b996b882a796a561a5819382738073967195718741a6218621a94098409740914061a587a382a390a384938193a98397839873827380738471a051))).map Grid.toRows)
private def box27686_13_gram915_run32 : Option (Grid 12) := box27686_13_gram915_run32Rows.map Grid.ofRows
private theorem box27686_13_gram915_run32_eq : (box27686_13_gram915_run0.bind (run row27686Orientation.signs 32 0x608280726072769160818261862186b996b882a796a561a5819382738073967195718741a6218621a94098409740914061a587a382a390a384938193a98397839873827380738471a051)) = box27686_13_gram915_run32 := by decide +kernel

private def box27686_13_gram915_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram915_run32.bind (run row27686Orientation.signs 5 0x60828072607276916081))).map Grid.toRows)
private def box27686_13_gram915_run64 : Option (Grid 12) := box27686_13_gram915_run64Rows.map Grid.ofRows
private theorem box27686_13_gram915_run64_eq : (box27686_13_gram915_run32.bind (run row27686Orientation.signs 5 0x60828072607276916081)) = box27686_13_gram915_run64 := by decide +kernel

private theorem box27686_13_gram915_run : box27686_13_gram914_left.bind (run row27686Orientation.signs 69 0x608280726072769160818261862186b996b882a796a561a5819382738073967195718741a6218621a94098409740914061a587a382a390a384938193a98397839873827380738471a0518741a34150314031a621a94043a761a587a3849381939873a273a65376539143635284715371a341984084a743a787a380a3527387a175a1a471a371a051a341) = box27686_13_gram915_run64 :=
  run_from_eq row27686Orientation.signs 32 37 0x608280726072769160818261862186b996b882a796a561a5819382738073967195718741a6218621a94098409740914061a587a382a390a384938193a98397839873827380738471a0518741a34150314031a621a94043a761a587a3849381939873a273a65376539143635284715371a341984084a743a787a380a3527387a175a1a471a371a051a341 box27686_13_gram915_run0_eq (run_from_eq row27686Orientation.signs 32 5 0x608280726072769160818261862186b996b882a796a561a5819382738073967195718741a6218621a94098409740914061a587a382a390a384938193a98397839873827380738471a051 box27686_13_gram915_run32_eq (box27686_13_gram915_run64_eq))

def box27686_13_gram915 : Tree 12 := .close 69 0x608280726072769160818261862186b996b882a796a561a5819382738073967195718741a6218621a94098409740914061a587a382a390a384938193a98397839873827380738471a0518741a34150314031a621a94043a761a587a3849381939873a273a65376539143635284715371a341984084a743a787a380a3527387a175a1a471a371a051a341
private theorem box27686_13_gram915_checked : box27686_13_gram915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram914_left = true :=
  Tree.checkToFrom_close_eq box27686_13_gram915_run (by decide +kernel)

private def box27686_13_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram914_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3a3828732967182619741862176219740914086b961a58193987382732173914390439671a621762132a098409740914084a743a761a587a380a38493a2732173a0519741a34150314031a62132a0984084a743a761a5a273a65376539143904363525371a34143a7a675527375a182a1a471a051a341))).map Grid.toRows)
private def box27686_13_gram916_run0 : Option (Grid 12) := box27686_13_gram916_run0Rows.map Grid.ofRows
private theorem box27686_13_gram916_run0_eq : (box27686_13_gram914_right.bind (run row27686Orientation.signs 32 0x409884a798b687a3a3828732967182619741862176219740914086b961a58193987382732173914390439671a621762132a098409740914084a743a761a587a380a38493a2732173a0519741a34150314031a62132a0984084a743a761a5a273a65376539143904363525371a34143a7a675527375a182a1a471a051a341)) = box27686_13_gram916_run0 := by decide +kernel

private def box27686_13_gram916_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_13_gram916_run0.bind (run row27686Orientation.signs 31 0x409884a798b687a3a3828732967182619741862176219740914086b961a58193987382732173914390439671a621762132a098409740914084a743a761a5))).map Grid.toRows)
private def box27686_13_gram916_run32 : Option (Grid 12) := box27686_13_gram916_run32Rows.map Grid.ofRows
private theorem box27686_13_gram916_run32_eq : (box27686_13_gram916_run0.bind (run row27686Orientation.signs 31 0x409884a798b687a3a3828732967182619741862176219740914086b961a58193987382732173914390439671a621762132a098409740914084a743a761a5)) = box27686_13_gram916_run32 := by decide +kernel

private theorem box27686_13_gram916_run : box27686_13_gram914_right.bind (run row27686Orientation.signs 63 0x409884a798b687a3a3828732967182619741862176219740914086b961a58193987382732173914390439671a621762132a098409740914084a743a761a587a380a38493a2732173a0519741a34150314031a62132a0984084a743a761a5a273a65376539143904363525371a34143a7a675527375a182a1a471a051a341) = box27686_13_gram916_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x409884a798b687a3a3828732967182619741862176219740914086b961a58193987382732173914390439671a621762132a098409740914084a743a761a587a380a38493a2732173a0519741a34150314031a62132a0984084a743a761a5a273a65376539143904363525371a34143a7a675527375a182a1a471a051a341 box27686_13_gram916_run0_eq (box27686_13_gram916_run32_eq)

def box27686_13_gram916 : Tree 12 := .close 63 0x409884a798b687a3a3828732967182619741862176219740914086b961a58193987382732173914390439671a621762132a098409740914084a743a761a587a380a38493a2732173a0519741a34150314031a62132a0984084a743a761a5a273a65376539143904363525371a34143a7a675527375a182a1a471a051a341
private theorem box27686_13_gram916_checked : box27686_13_gram916.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram914_right = true :=
  Tree.checkToFrom_close_eq box27686_13_gram916_run (by decide +kernel)

def box27686_13_gram914 : Tree 12 := .split 22 0x849363729840974091402173a07380737653637253714031327084a787a3507375a1a471a371437197317031 1 10 (148321177565173) box27686_13_gram915 box27686_13_gram916
private theorem box27686_13_gram914_checked : box27686_13_gram914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram910_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram914_run box27686_13_gram914_left_eq box27686_13_gram914_right_eq box27686_13_gram915_checked box27686_13_gram916_checked

def box27686_13_gram910 : Tree 12 := .split 2 0x91434371 1 7 (-78657869258932) box27686_13_gram911 box27686_13_gram914
private theorem box27686_13_gram910_checked : box27686_13_gram910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram902_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram910_run box27686_13_gram910_left_eq box27686_13_gram910_right_eq box27686_13_gram911_checked box27686_13_gram914_checked

def box27686_13_gram902 : Tree 12 := .split 0 0x0 3 7 (50635630354203) box27686_13_gram903 box27686_13_gram910
private theorem box27686_13_gram902_checked : box27686_13_gram902.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram892_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram902_run box27686_13_gram902_left_eq box27686_13_gram902_right_eq box27686_13_gram903_checked box27686_13_gram910_checked

def box27686_13_gram892 : Tree 12 := .split 5 0x954143a7a4715471a371 1 10 (136710626180799) box27686_13_gram893 box27686_13_gram902
theorem box27686_13_gram892_checked : box27686_13_gram892.checkToFrom row27686Orientation.signs (fun _ => false) box27686_13_gram878_right = true :=
  Tree.checkToFrom_split_eq box27686_13_gram892_run box27686_13_gram892_left_eq box27686_13_gram892_right_eq box27686_13_gram893_checked box27686_13_gram902_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
