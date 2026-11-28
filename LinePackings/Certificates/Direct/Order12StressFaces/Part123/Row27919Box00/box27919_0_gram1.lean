module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box00.Bounds

/-! # Gram checks for row 27919 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram0_left.bind (run row27919Orientation.signs 1 0x8271))).map Grid.toRows)
private def box27919_0_gram1_run0 : Option (Grid 12) := box27919_0_gram1_run0Rows.map Grid.ofRows
private theorem box27919_0_gram1_run0_eq : (box27919_0_gram0_left.bind (run row27919Orientation.signs 1 0x8271)) = box27919_0_gram1_run0 := by decide +kernel

private theorem box27919_0_gram1_run : box27919_0_gram0_left.bind (run row27919Orientation.signs 1 0x8271) = box27919_0_gram1_run0 :=
  box27919_0_gram1_run0_eq

private def box27919_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram1_run0 0 0 3 7 (82219221017798) false).map Grid.toRows)
private def box27919_0_gram1_left : Option (Grid 12) := box27919_0_gram1_leftRows.map Grid.ofRows
private theorem box27919_0_gram1_left_eq : splitChild? row27919Orientation.signs box27919_0_gram1_run0 0 0 3 7 (82219221017798) false = box27919_0_gram1_left := by decide +kernel

private def box27919_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram1_run0 0 0 3 7 (82219221017798) true).map Grid.toRows)
private def box27919_0_gram1_right : Option (Grid 12) := box27919_0_gram1_rightRows.map Grid.ofRows
private theorem box27919_0_gram1_right_eq : splitChild? row27919Orientation.signs box27919_0_gram1_run0 0 0 3 7 (82219221017798) true = box27919_0_gram1_right := by decide +kernel

private theorem box27919_0_gram2_run : box27919_0_gram1_left.bind (run row27919Orientation.signs 0 0x0) = box27919_0_gram1_left :=
  run_from_zero row27919Orientation.signs 0 box27919_0_gram1_left

private def box27919_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram1_left 0 0 1 7 (-156520458802562) false).map Grid.toRows)
private def box27919_0_gram2_left : Option (Grid 12) := box27919_0_gram2_leftRows.map Grid.ofRows
private theorem box27919_0_gram2_left_eq : splitChild? row27919Orientation.signs box27919_0_gram1_left 0 0 1 7 (-156520458802562) false = box27919_0_gram2_left := by decide +kernel

private def box27919_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram1_left 0 0 1 7 (-156520458802562) true).map Grid.toRows)
private def box27919_0_gram2_right : Option (Grid 12) := box27919_0_gram2_rightRows.map Grid.ofRows
private theorem box27919_0_gram2_right_eq : splitChild? row27919Orientation.signs box27919_0_gram1_left 0 0 1 7 (-156520458802562) true = box27919_0_gram2_right := by decide +kernel

private def box27919_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram2_left.bind (run row27919Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27919_0_gram3_run0 : Option (Grid 12) := box27919_0_gram3_run0Rows.map Grid.ofRows
private theorem box27919_0_gram3_run0_eq : (box27919_0_gram2_left.bind (run row27919Orientation.signs 2 0x31203271)) = box27919_0_gram3_run0 := by decide +kernel

private theorem box27919_0_gram3_run : box27919_0_gram2_left.bind (run row27919Orientation.signs 2 0x31203271) = box27919_0_gram3_run0 :=
  box27919_0_gram3_run0_eq

def box27919_0_gram3 : Tree 12 := .close 2 0x31203271
private theorem box27919_0_gram3_checked : box27919_0_gram3.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box27919_0_gram3_run (by decide +kernel)

private theorem box27919_0_gram4_run : box27919_0_gram2_right.bind (run row27919Orientation.signs 0 0x0) = box27919_0_gram2_right :=
  run_from_zero row27919Orientation.signs 0 box27919_0_gram2_right

private def box27919_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram2_right 0 0 3 7 (47914549545854) false).map Grid.toRows)
private def box27919_0_gram4_left : Option (Grid 12) := box27919_0_gram4_leftRows.map Grid.ofRows
private theorem box27919_0_gram4_left_eq : splitChild? row27919Orientation.signs box27919_0_gram2_right 0 0 3 7 (47914549545854) false = box27919_0_gram4_left := by decide +kernel

private def box27919_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram2_right 0 0 3 7 (47914549545854) true).map Grid.toRows)
private def box27919_0_gram4_right : Option (Grid 12) := box27919_0_gram4_rightRows.map Grid.ofRows
private theorem box27919_0_gram4_right_eq : splitChild? row27919Orientation.signs box27919_0_gram2_right 0 0 3 7 (47914549545854) true = box27919_0_gram4_right := by decide +kernel

private def box27919_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram4_left.bind (run row27919Orientation.signs 1 0x9753))).map Grid.toRows)
private def box27919_0_gram5_run0 : Option (Grid 12) := box27919_0_gram5_run0Rows.map Grid.ofRows
private theorem box27919_0_gram5_run0_eq : (box27919_0_gram4_left.bind (run row27919Orientation.signs 1 0x9753)) = box27919_0_gram5_run0 := by decide +kernel

private theorem box27919_0_gram5_run : box27919_0_gram4_left.bind (run row27919Orientation.signs 1 0x9753) = box27919_0_gram5_run0 :=
  box27919_0_gram5_run0_eq

private def box27919_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram5_run0 0 0 1 7 (-132702028681120) false).map Grid.toRows)
private def box27919_0_gram5_left : Option (Grid 12) := box27919_0_gram5_leftRows.map Grid.ofRows
private theorem box27919_0_gram5_left_eq : splitChild? row27919Orientation.signs box27919_0_gram5_run0 0 0 1 7 (-132702028681120) false = box27919_0_gram5_left := by decide +kernel

private def box27919_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram5_run0 0 0 1 7 (-132702028681120) true).map Grid.toRows)
private def box27919_0_gram5_right : Option (Grid 12) := box27919_0_gram5_rightRows.map Grid.ofRows
private theorem box27919_0_gram5_right_eq : splitChild? row27919Orientation.signs box27919_0_gram5_run0 0 0 1 7 (-132702028681120) true = box27919_0_gram5_right := by decide +kernel

private def box27919_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram5_left.bind (run row27919Orientation.signs 19 0x9450435021303210405150212130321021303210854121303210b287b175b781547182713271))).map Grid.toRows)
private def box27919_0_gram6_run0 : Option (Grid 12) := box27919_0_gram6_run0Rows.map Grid.ofRows
private theorem box27919_0_gram6_run0_eq : (box27919_0_gram5_left.bind (run row27919Orientation.signs 19 0x9450435021303210405150212130321021303210854121303210b287b175b781547182713271)) = box27919_0_gram6_run0 := by decide +kernel

private theorem box27919_0_gram6_run : box27919_0_gram5_left.bind (run row27919Orientation.signs 19 0x9450435021303210405150212130321021303210854121303210b287b175b781547182713271) = box27919_0_gram6_run0 :=
  box27919_0_gram6_run0_eq

private def box27919_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram6_run0 0 0 3 7 (30762213809882) false).map Grid.toRows)
private def box27919_0_gram6_left : Option (Grid 12) := box27919_0_gram6_leftRows.map Grid.ofRows
private theorem box27919_0_gram6_left_eq : splitChild? row27919Orientation.signs box27919_0_gram6_run0 0 0 3 7 (30762213809882) false = box27919_0_gram6_left := by decide +kernel

private def box27919_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram6_run0 0 0 3 7 (30762213809882) true).map Grid.toRows)
private def box27919_0_gram6_right : Option (Grid 12) := box27919_0_gram6_rightRows.map Grid.ofRows
private theorem box27919_0_gram6_right_eq : splitChild? row27919Orientation.signs box27919_0_gram6_run0 0 0 3 7 (30762213809882) true = box27919_0_gram6_right := by decide +kernel

private def box27919_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram6_left.bind (run row27919Orientation.signs 32 0xb6a1ba81ba61a861ba2161a961b5a174a873965365b2a790a3b963b996b76387b2a6a09476b2a062ba21b321a2b992b6b2a66095975365b2b3525341ba21a2b996b792b6b2a6a174a791ba215490a2b992b6b2a6507397539253a2b153419431a031ba2154909540a174a2b1a791a3919175a17452739173907350739753a791534194315490945097409175a19491739073507397535341549094509740917590739753403194509740507343717031))).map Grid.toRows)
private def box27919_0_gram7_run0 : Option (Grid 12) := box27919_0_gram7_run0Rows.map Grid.ofRows
private theorem box27919_0_gram7_run0_eq : (box27919_0_gram6_left.bind (run row27919Orientation.signs 32 0xb6a1ba81ba61a861ba2161a961b5a174a873965365b2a790a3b963b996b76387b2a6a09476b2a062ba21b321a2b992b6b2a66095975365b2b3525341ba21a2b996b792b6b2a6a174a791ba215490a2b992b6b2a6507397539253a2b153419431a031ba2154909540a174a2b1a791a3919175a17452739173907350739753a791534194315490945097409175a19491739073507397535341549094509740917590739753403194509740507343717031)) = box27919_0_gram7_run0 := by decide +kernel

private def box27919_0_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram7_run0.bind (run row27919Orientation.signs 32 0xb6a1ba81ba61a861ba2161a961b5a174a873965365b2a790a3b963b996b76387b2a6a09476b2a062ba21b321a2b992b6b2a66095975365b2b3525341ba21a2b996b792b6b2a6a174a791ba215490a2b992b6b2a6507397539253a2b153419431a031ba2154909540a174a2b1a791a391))).map Grid.toRows)
private def box27919_0_gram7_run32 : Option (Grid 12) := box27919_0_gram7_run32Rows.map Grid.ofRows
private theorem box27919_0_gram7_run32_eq : (box27919_0_gram7_run0.bind (run row27919Orientation.signs 32 0xb6a1ba81ba61a861ba2161a961b5a174a873965365b2a790a3b963b996b76387b2a6a09476b2a062ba21b321a2b992b6b2a66095975365b2b3525341ba21a2b996b792b6b2a6a174a791ba215490a2b992b6b2a6507397539253a2b153419431a031ba2154909540a174a2b1a791a391)) = box27919_0_gram7_run32 := by decide +kernel

private def box27919_0_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram7_run32.bind (run row27919Orientation.signs 24 0xb6a1ba81ba61a861ba2161a961b5a174a873965365b2a790a3b963b996b76387b2a6a09476b2a062ba21b321a2b992b6))).map Grid.toRows)
private def box27919_0_gram7_run64 : Option (Grid 12) := box27919_0_gram7_run64Rows.map Grid.ofRows
private theorem box27919_0_gram7_run64_eq : (box27919_0_gram7_run32.bind (run row27919Orientation.signs 24 0xb6a1ba81ba61a861ba2161a961b5a174a873965365b2a790a3b963b996b76387b2a6a09476b2a062ba21b321a2b992b6)) = box27919_0_gram7_run64 := by decide +kernel

private theorem box27919_0_gram7_run : box27919_0_gram6_left.bind (run row27919Orientation.signs 88 0xb6a1ba81ba61a861ba2161a961b5a174a873965365b2a790a3b963b996b76387b2a6a09476b2a062ba21b321a2b992b6b2a66095975365b2b3525341ba21a2b996b792b6b2a6a174a791ba215490a2b992b6b2a6507397539253a2b153419431a031ba2154909540a174a2b1a791a3919175a17452739173907350739753a791534194315490945097409175a19491739073507397535341549094509740917590739753403194509740507343717031) = box27919_0_gram7_run64 :=
  run_from_eq row27919Orientation.signs 32 56 0xb6a1ba81ba61a861ba2161a961b5a174a873965365b2a790a3b963b996b76387b2a6a09476b2a062ba21b321a2b992b6b2a66095975365b2b3525341ba21a2b996b792b6b2a6a174a791ba215490a2b992b6b2a6507397539253a2b153419431a031ba2154909540a174a2b1a791a3919175a17452739173907350739753a791534194315490945097409175a19491739073507397535341549094509740917590739753403194509740507343717031 box27919_0_gram7_run0_eq (run_from_eq row27919Orientation.signs 32 24 0xb6a1ba81ba61a861ba2161a961b5a174a873965365b2a790a3b963b996b76387b2a6a09476b2a062ba21b321a2b992b6b2a66095975365b2b3525341ba21a2b996b792b6b2a6a174a791ba215490a2b992b6b2a6507397539253a2b153419431a031ba2154909540a174a2b1a791a391 box27919_0_gram7_run32_eq (box27919_0_gram7_run64_eq))

def box27919_0_gram7 : Tree 12 := .close 88 0xb6a1ba81ba61a861ba2161a961b5a174a873965365b2a790a3b963b996b76387b2a6a09476b2a062ba21b321a2b992b6b2a66095975365b2b3525341ba21a2b996b792b6b2a6a174a791ba215490a2b992b6b2a6507397539253a2b153419431a031ba2154909540a174a2b1a791a3919175a17452739173907350739753a791534194315490945097409175a19491739073507397535341549094509740917590739753403194509740507343717031
private theorem box27919_0_gram7_checked : box27919_0_gram7.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box27919_0_gram7_run (by decide +kernel)

private def box27919_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram6_right.bind (run row27919Orientation.signs 32 0xa592a562a5329540a3b9a2b9925365b2a542a2b1b28142514051a541ba21b32153215021549021303210528792b68175a19485738273907370539152b2814031852153219450435097409540213032105287917590735073975392534031852153215021974021303210827352732173437132717031))).map Grid.toRows)
private def box27919_0_gram8_run0 : Option (Grid 12) := box27919_0_gram8_run0Rows.map Grid.ofRows
private theorem box27919_0_gram8_run0_eq : (box27919_0_gram6_right.bind (run row27919Orientation.signs 32 0xa592a562a5329540a3b9a2b9925365b2a542a2b1b28142514051a541ba21b32153215021549021303210528792b68175a19485738273907370539152b2814031852153219450435097409540213032105287917590735073975392534031852153215021974021303210827352732173437132717031)) = box27919_0_gram8_run0 := by decide +kernel

private def box27919_0_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram8_run0.bind (run row27919Orientation.signs 27 0xa592a562a5329540a3b9a2b9925365b2a542a2b1b28142514051a541ba21b32153215021549021303210528792b68175a19485738273))).map Grid.toRows)
private def box27919_0_gram8_run32 : Option (Grid 12) := box27919_0_gram8_run32Rows.map Grid.ofRows
private theorem box27919_0_gram8_run32_eq : (box27919_0_gram8_run0.bind (run row27919Orientation.signs 27 0xa592a562a5329540a3b9a2b9925365b2a542a2b1b28142514051a541ba21b32153215021549021303210528792b68175a19485738273)) = box27919_0_gram8_run32 := by decide +kernel

private theorem box27919_0_gram8_run : box27919_0_gram6_right.bind (run row27919Orientation.signs 59 0xa592a562a5329540a3b9a2b9925365b2a542a2b1b28142514051a541ba21b32153215021549021303210528792b68175a19485738273907370539152b2814031852153219450435097409540213032105287917590735073975392534031852153215021974021303210827352732173437132717031) = box27919_0_gram8_run32 :=
  run_from_eq row27919Orientation.signs 32 27 0xa592a562a5329540a3b9a2b9925365b2a542a2b1b28142514051a541ba21b32153215021549021303210528792b68175a19485738273907370539152b2814031852153219450435097409540213032105287917590735073975392534031852153215021974021303210827352732173437132717031 box27919_0_gram8_run0_eq (box27919_0_gram8_run32_eq)

def box27919_0_gram8 : Tree 12 := .close 59 0xa592a562a5329540a3b9a2b9925365b2a542a2b1b28142514051a541ba21b32153215021549021303210528792b68175a19485738273907370539152b2814031852153219450435097409540213032105287917590735073975392534031852153215021974021303210827352732173437132717031
private theorem box27919_0_gram8_checked : box27919_0_gram8.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram6_right = true :=
  Tree.checkToFrom_close_eq box27919_0_gram8_run (by decide +kernel)

def box27919_0_gram6 : Tree 12 := .split 19 0x9450435021303210405150212130321021303210854121303210b287b175b781547182713271 3 7 (30762213809882) box27919_0_gram7 box27919_0_gram8
private theorem box27919_0_gram6_checked : box27919_0_gram6.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box27919_0_gram6_run box27919_0_gram6_left_eq box27919_0_gram6_right_eq box27919_0_gram7_checked box27919_0_gram8_checked

private def box27919_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram5_right.bind (run row27919Orientation.signs 3 0x945043755471))).map Grid.toRows)
private def box27919_0_gram9_run0 : Option (Grid 12) := box27919_0_gram9_run0Rows.map Grid.ofRows
private theorem box27919_0_gram9_run0_eq : (box27919_0_gram5_right.bind (run row27919Orientation.signs 3 0x945043755471)) = box27919_0_gram9_run0 := by decide +kernel

private theorem box27919_0_gram9_run : box27919_0_gram5_right.bind (run row27919Orientation.signs 3 0x945043755471) = box27919_0_gram9_run0 :=
  box27919_0_gram9_run0_eq

private def box27919_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram9_run0 0 0 3 7 (30762213809882) false).map Grid.toRows)
private def box27919_0_gram9_left : Option (Grid 12) := box27919_0_gram9_leftRows.map Grid.ofRows
private theorem box27919_0_gram9_left_eq : splitChild? row27919Orientation.signs box27919_0_gram9_run0 0 0 3 7 (30762213809882) false = box27919_0_gram9_left := by decide +kernel

private def box27919_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram9_run0 0 0 3 7 (30762213809882) true).map Grid.toRows)
private def box27919_0_gram9_right : Option (Grid 12) := box27919_0_gram9_rightRows.map Grid.ofRows
private theorem box27919_0_gram9_right_eq : splitChild? row27919Orientation.signs box27919_0_gram9_run0 0 0 3 7 (30762213809882) true = box27919_0_gram9_right := by decide +kernel

private def box27919_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram9_left.bind (run row27919Orientation.signs 8 0x43759173975353419740945343717031))).map Grid.toRows)
private def box27919_0_gram10_run0 : Option (Grid 12) := box27919_0_gram10_run0Rows.map Grid.ofRows
private theorem box27919_0_gram10_run0_eq : (box27919_0_gram9_left.bind (run row27919Orientation.signs 8 0x43759173975353419740945343717031)) = box27919_0_gram10_run0 := by decide +kernel

private theorem box27919_0_gram10_run : box27919_0_gram9_left.bind (run row27919Orientation.signs 8 0x43759173975353419740945343717031) = box27919_0_gram10_run0 :=
  box27919_0_gram10_run0_eq

private def box27919_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram10_run0 0 0 1 7 (-120792813620399) false).map Grid.toRows)
private def box27919_0_gram10_left : Option (Grid 12) := box27919_0_gram10_leftRows.map Grid.ofRows
private theorem box27919_0_gram10_left_eq : splitChild? row27919Orientation.signs box27919_0_gram10_run0 0 0 1 7 (-120792813620399) false = box27919_0_gram10_left := by decide +kernel

private def box27919_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram10_run0 0 0 1 7 (-120792813620399) true).map Grid.toRows)
private def box27919_0_gram10_right : Option (Grid 12) := box27919_0_gram10_rightRows.map Grid.ofRows
private theorem box27919_0_gram10_right_eq : splitChild? row27919Orientation.signs box27919_0_gram10_run0 0 0 1 7 (-120792813620399) true = box27919_0_gram10_right := by decide +kernel

private def box27919_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram10_left.bind (run row27919Orientation.signs 27 0x21a9219792a5a295917597a492a4a574a274a174917452739753945392534253a791425153413270a194917494539143547143717031))).map Grid.toRows)
private def box27919_0_gram11_run0 : Option (Grid 12) := box27919_0_gram11_run0Rows.map Grid.ofRows
private theorem box27919_0_gram11_run0_eq : (box27919_0_gram10_left.bind (run row27919Orientation.signs 27 0x21a9219792a5a295917597a492a4a574a274a174917452739753945392534253a791425153413270a194917494539143547143717031)) = box27919_0_gram11_run0 := by decide +kernel

private theorem box27919_0_gram11_run : box27919_0_gram10_left.bind (run row27919Orientation.signs 27 0x21a9219792a5a295917597a492a4a574a274a174917452739753945392534253a791425153413270a194917494539143547143717031) = box27919_0_gram11_run0 :=
  box27919_0_gram11_run0_eq

def box27919_0_gram11 : Tree 12 := .close 27 0x21a9219792a5a295917597a492a4a574a274a174917452739753945392534253a791425153413270a194917494539143547143717031
private theorem box27919_0_gram11_checked : box27919_0_gram11.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box27919_0_gram11_run (by decide +kernel)

private def box27919_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram10_right.bind (run row27919Orientation.signs 16 0x32a5a395a5745273a79153413270a19491749753945391435471437153417031))).map Grid.toRows)
private def box27919_0_gram12_run0 : Option (Grid 12) := box27919_0_gram12_run0Rows.map Grid.ofRows
private theorem box27919_0_gram12_run0_eq : (box27919_0_gram10_right.bind (run row27919Orientation.signs 16 0x32a5a395a5745273a79153413270a19491749753945391435471437153417031)) = box27919_0_gram12_run0 := by decide +kernel

private theorem box27919_0_gram12_run : box27919_0_gram10_right.bind (run row27919Orientation.signs 16 0x32a5a395a5745273a79153413270a19491749753945391435471437153417031) = box27919_0_gram12_run0 :=
  box27919_0_gram12_run0_eq

def box27919_0_gram12 : Tree 12 := .close 16 0x32a5a395a5745273a79153413270a19491749753945391435471437153417031
private theorem box27919_0_gram12_checked : box27919_0_gram12.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram10_right = true :=
  Tree.checkToFrom_close_eq box27919_0_gram12_run (by decide +kernel)

def box27919_0_gram10 : Tree 12 := .split 8 0x43759173975353419740945343717031 1 7 (-120792813620399) box27919_0_gram11 box27919_0_gram12
private theorem box27919_0_gram10_checked : box27919_0_gram10.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box27919_0_gram10_run box27919_0_gram10_left_eq box27919_0_gram10_right_eq box27919_0_gram11_checked box27919_0_gram12_checked

private def box27919_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram9_right.bind (run row27919Orientation.signs 25 0x2173403197403210437591732173907397539453321021735341403197403210437521735341403132102173437170313210))).map Grid.toRows)
private def box27919_0_gram13_run0 : Option (Grid 12) := box27919_0_gram13_run0Rows.map Grid.ofRows
private theorem box27919_0_gram13_run0_eq : (box27919_0_gram9_right.bind (run row27919Orientation.signs 25 0x2173403197403210437591732173907397539453321021735341403197403210437521735341403132102173437170313210)) = box27919_0_gram13_run0 := by decide +kernel

private theorem box27919_0_gram13_run : box27919_0_gram9_right.bind (run row27919Orientation.signs 25 0x2173403197403210437591732173907397539453321021735341403197403210437521735341403132102173437170313210) = box27919_0_gram13_run0 :=
  box27919_0_gram13_run0_eq

private def box27919_0_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram13_run0 0 0 1 7 (-120792813620399) false).map Grid.toRows)
private def box27919_0_gram13_left : Option (Grid 12) := box27919_0_gram13_leftRows.map Grid.ofRows
private theorem box27919_0_gram13_left_eq : splitChild? row27919Orientation.signs box27919_0_gram13_run0 0 0 1 7 (-120792813620399) false = box27919_0_gram13_left := by decide +kernel

private def box27919_0_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram13_run0 0 0 1 7 (-120792813620399) true).map Grid.toRows)
private def box27919_0_gram13_right : Option (Grid 12) := box27919_0_gram13_rightRows.map Grid.ofRows
private theorem box27919_0_gram13_right_eq : splitChild? row27919Orientation.signs box27919_0_gram13_run0 0 0 1 7 (-120792813620399) true = box27919_0_gram13_right := by decide +kernel

private def box27919_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram13_left.bind (run row27919Orientation.signs 32 0xa593a573a372a752a53232a1a231a321a7902130321021a992b6a395a2959175a094a574a17495735273917390739253a543a0626052a791b281974021303210a395a2959175a57452739173907397539453a2539253a543a791a54153415041a031403197402130321092b6b286b175a394a19452732173907394539143b781547143718271327170313210))).map Grid.toRows)
private def box27919_0_gram14_run0 : Option (Grid 12) := box27919_0_gram14_run0Rows.map Grid.ofRows
private theorem box27919_0_gram14_run0_eq : (box27919_0_gram13_left.bind (run row27919Orientation.signs 32 0xa593a573a372a752a53232a1a231a321a7902130321021a992b6a395a2959175a094a574a17495735273917390739253a543a0626052a791b281974021303210a395a2959175a57452739173907397539453a2539253a543a791a54153415041a031403197402130321092b6b286b175a394a19452732173907394539143b781547143718271327170313210)) = box27919_0_gram14_run0 := by decide +kernel

private def box27919_0_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram14_run0.bind (run row27919Orientation.signs 32 0xa593a573a372a752a53232a1a231a321a7902130321021a992b6a395a2959175a094a574a17495735273917390739253a543a0626052a791b281974021303210a395a2959175a57452739173))).map Grid.toRows)
private def box27919_0_gram14_run32 : Option (Grid 12) := box27919_0_gram14_run32Rows.map Grid.ofRows
private theorem box27919_0_gram14_run32_eq : (box27919_0_gram14_run0.bind (run row27919Orientation.signs 32 0xa593a573a372a752a53232a1a231a321a7902130321021a992b6a395a2959175a094a574a17495735273917390739253a543a0626052a791b281974021303210a395a2959175a57452739173)) = box27919_0_gram14_run32 := by decide +kernel

private def box27919_0_gram14_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram14_run32.bind (run row27919Orientation.signs 6 0xa593a573a372a752a53232a1))).map Grid.toRows)
private def box27919_0_gram14_run64 : Option (Grid 12) := box27919_0_gram14_run64Rows.map Grid.ofRows
private theorem box27919_0_gram14_run64_eq : (box27919_0_gram14_run32.bind (run row27919Orientation.signs 6 0xa593a573a372a752a53232a1)) = box27919_0_gram14_run64 := by decide +kernel

private theorem box27919_0_gram14_run : box27919_0_gram13_left.bind (run row27919Orientation.signs 70 0xa593a573a372a752a53232a1a231a321a7902130321021a992b6a395a2959175a094a574a17495735273917390739253a543a0626052a791b281974021303210a395a2959175a57452739173907397539453a2539253a543a791a54153415041a031403197402130321092b6b286b175a394a19452732173907394539143b781547143718271327170313210) = box27919_0_gram14_run64 :=
  run_from_eq row27919Orientation.signs 32 38 0xa593a573a372a752a53232a1a231a321a7902130321021a992b6a395a2959175a094a574a17495735273917390739253a543a0626052a791b281974021303210a395a2959175a57452739173907397539453a2539253a543a791a54153415041a031403197402130321092b6b286b175a394a19452732173907394539143b781547143718271327170313210 box27919_0_gram14_run0_eq (run_from_eq row27919Orientation.signs 32 6 0xa593a573a372a752a53232a1a231a321a7902130321021a992b6a395a2959175a094a574a17495735273917390739253a543a0626052a791b281974021303210a395a2959175a57452739173 box27919_0_gram14_run32_eq (box27919_0_gram14_run64_eq))

def box27919_0_gram14 : Tree 12 := .close 70 0xa593a573a372a752a53232a1a231a321a7902130321021a992b6a395a2959175a094a574a17495735273917390739253a543a0626052a791b281974021303210a395a2959175a57452739173907397539453a2539253a543a791a54153415041a031403197402130321092b6b286b175a394a19452732173907394539143b781547143718271327170313210
private theorem box27919_0_gram14_checked : box27919_0_gram14.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram13_left = true :=
  Tree.checkToFrom_close_eq box27919_0_gram14_run (by decide +kernel)

private def box27919_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram13_right.bind (run row27919Orientation.signs 23 0xa953a372a752a532a571a731a231a321213032a5a395a574a1745273a79153413270a19494539143547143717031))).map Grid.toRows)
private def box27919_0_gram15_run0 : Option (Grid 12) := box27919_0_gram15_run0Rows.map Grid.ofRows
private theorem box27919_0_gram15_run0_eq : (box27919_0_gram13_right.bind (run row27919Orientation.signs 23 0xa953a372a752a532a571a731a231a321213032a5a395a574a1745273a79153413270a19494539143547143717031)) = box27919_0_gram15_run0 := by decide +kernel

private theorem box27919_0_gram15_run : box27919_0_gram13_right.bind (run row27919Orientation.signs 23 0xa953a372a752a532a571a731a231a321213032a5a395a574a1745273a79153413270a19494539143547143717031) = box27919_0_gram15_run0 :=
  box27919_0_gram15_run0_eq

def box27919_0_gram15 : Tree 12 := .close 23 0xa953a372a752a532a571a731a231a321213032a5a395a574a1745273a79153413270a19494539143547143717031
private theorem box27919_0_gram15_checked : box27919_0_gram15.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram13_right = true :=
  Tree.checkToFrom_close_eq box27919_0_gram15_run (by decide +kernel)

def box27919_0_gram13 : Tree 12 := .split 25 0x2173403197403210437591732173907397539453321021735341403197403210437521735341403132102173437170313210 1 7 (-120792813620399) box27919_0_gram14 box27919_0_gram15
private theorem box27919_0_gram13_checked : box27919_0_gram13.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box27919_0_gram13_run box27919_0_gram13_left_eq box27919_0_gram13_right_eq box27919_0_gram14_checked box27919_0_gram15_checked

def box27919_0_gram9 : Tree 12 := .split 3 0x945043755471 3 7 (30762213809882) box27919_0_gram10 box27919_0_gram13
private theorem box27919_0_gram9_checked : box27919_0_gram9.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram5_right = true :=
  Tree.checkToFrom_split_eq box27919_0_gram9_run box27919_0_gram9_left_eq box27919_0_gram9_right_eq box27919_0_gram10_checked box27919_0_gram13_checked

def box27919_0_gram5 : Tree 12 := .split 1 0x9753 1 7 (-132702028681120) box27919_0_gram6 box27919_0_gram9
private theorem box27919_0_gram5_checked : box27919_0_gram5.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box27919_0_gram5_run box27919_0_gram5_left_eq box27919_0_gram5_right_eq box27919_0_gram6_checked box27919_0_gram9_checked

private def box27919_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram4_right.bind (run row27919Orientation.signs 12 0x321082735021213032102130321021303210213097533271))).map Grid.toRows)
private def box27919_0_gram16_run0 : Option (Grid 12) := box27919_0_gram16_run0Rows.map Grid.ofRows
private theorem box27919_0_gram16_run0_eq : (box27919_0_gram4_right.bind (run row27919Orientation.signs 12 0x321082735021213032102130321021303210213097533271)) = box27919_0_gram16_run0 := by decide +kernel

private theorem box27919_0_gram16_run : box27919_0_gram4_right.bind (run row27919Orientation.signs 12 0x321082735021213032102130321021303210213097533271) = box27919_0_gram16_run0 :=
  box27919_0_gram16_run0_eq

private def box27919_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram16_run0 0 0 1 7 (-132702028681120) false).map Grid.toRows)
private def box27919_0_gram16_left : Option (Grid 12) := box27919_0_gram16_leftRows.map Grid.ofRows
private theorem box27919_0_gram16_left_eq : splitChild? row27919Orientation.signs box27919_0_gram16_run0 0 0 1 7 (-132702028681120) false = box27919_0_gram16_left := by decide +kernel

private def box27919_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram16_run0 0 0 1 7 (-132702028681120) true).map Grid.toRows)
private def box27919_0_gram16_right : Option (Grid 12) := box27919_0_gram16_rightRows.map Grid.ofRows
private theorem box27919_0_gram16_right_eq : splitChild? row27919Orientation.signs box27919_0_gram16_run0 0 0 1 7 (-132702028681120) true = box27919_0_gram16_right := by decide +kernel

private def box27919_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram16_left.bind (run row27919Orientation.signs 32 0xb0626032b281213063208120321063b960b9b387b087b785608485738273907380739753965365b263527032b281b0514031b321732153215021435097402130632081203210b2875287b17560848273217380739453437285327032b781428154714371827132717031))).map Grid.toRows)
private def box27919_0_gram17_run0 : Option (Grid 12) := box27919_0_gram17_run0Rows.map Grid.ofRows
private theorem box27919_0_gram17_run0_eq : (box27919_0_gram16_left.bind (run row27919Orientation.signs 32 0xb0626032b281213063208120321063b960b9b387b087b785608485738273907380739753965365b263527032b281b0514031b321732153215021435097402130632081203210b2875287b17560848273217380739453437285327032b781428154714371827132717031)) = box27919_0_gram17_run0 := by decide +kernel

private def box27919_0_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram17_run0.bind (run row27919Orientation.signs 21 0xb0626032b281213063208120321063b960b9b387b087b785608485738273907380739753965365b26352))).map Grid.toRows)
private def box27919_0_gram17_run32 : Option (Grid 12) := box27919_0_gram17_run32Rows.map Grid.ofRows
private theorem box27919_0_gram17_run32_eq : (box27919_0_gram17_run0.bind (run row27919Orientation.signs 21 0xb0626032b281213063208120321063b960b9b387b087b785608485738273907380739753965365b26352)) = box27919_0_gram17_run32 := by decide +kernel

private theorem box27919_0_gram17_run : box27919_0_gram16_left.bind (run row27919Orientation.signs 53 0xb0626032b281213063208120321063b960b9b387b087b785608485738273907380739753965365b263527032b281b0514031b321732153215021435097402130632081203210b2875287b17560848273217380739453437285327032b781428154714371827132717031) = box27919_0_gram17_run32 :=
  run_from_eq row27919Orientation.signs 32 21 0xb0626032b281213063208120321063b960b9b387b087b785608485738273907380739753965365b263527032b281b0514031b321732153215021435097402130632081203210b2875287b17560848273217380739453437285327032b781428154714371827132717031 box27919_0_gram17_run0_eq (box27919_0_gram17_run32_eq)

def box27919_0_gram17 : Tree 12 := .close 53 0xb0626032b281213063208120321063b960b9b387b087b785608485738273907380739753965365b263527032b281b0514031b321732153215021435097402130632081203210b2875287b17560848273217380739453437285327032b781428154714371827132717031
private theorem box27919_0_gram17_checked : box27919_0_gram17.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box27919_0_gram17_run (by decide +kernel)

private def box27919_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram16_right.bind (run row27919Orientation.signs 3 0x435085415471))).map Grid.toRows)
private def box27919_0_gram18_run0 : Option (Grid 12) := box27919_0_gram18_run0Rows.map Grid.ofRows
private theorem box27919_0_gram18_run0_eq : (box27919_0_gram16_right.bind (run row27919Orientation.signs 3 0x435085415471)) = box27919_0_gram18_run0 := by decide +kernel

private theorem box27919_0_gram18_run : box27919_0_gram16_right.bind (run row27919Orientation.signs 3 0x435085415471) = box27919_0_gram18_run0 :=
  box27919_0_gram18_run0_eq

private def box27919_0_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram18_run0 0 0 3 7 (65066885281826) false).map Grid.toRows)
private def box27919_0_gram18_left : Option (Grid 12) := box27919_0_gram18_leftRows.map Grid.ofRows
private theorem box27919_0_gram18_left_eq : splitChild? row27919Orientation.signs box27919_0_gram18_run0 0 0 3 7 (65066885281826) false = box27919_0_gram18_left := by decide +kernel

private def box27919_0_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram18_run0 0 0 3 7 (65066885281826) true).map Grid.toRows)
private def box27919_0_gram18_right : Option (Grid 12) := box27919_0_gram18_rightRows.map Grid.ofRows
private theorem box27919_0_gram18_right_eq : splitChild? row27919Orientation.signs box27919_0_gram18_run0 0 0 3 7 (65066885281826) true = box27919_0_gram18_right := by decide +kernel

private def box27919_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram18_left.bind (run row27919Orientation.signs 4 0x8540827380737031))).map Grid.toRows)
private def box27919_0_gram19_run0 : Option (Grid 12) := box27919_0_gram19_run0Rows.map Grid.ofRows
private theorem box27919_0_gram19_run0_eq : (box27919_0_gram18_left.bind (run row27919Orientation.signs 4 0x8540827380737031)) = box27919_0_gram19_run0 := by decide +kernel

private theorem box27919_0_gram19_run : box27919_0_gram18_left.bind (run row27919Orientation.signs 4 0x8540827380737031) = box27919_0_gram19_run0 :=
  box27919_0_gram19_run0_eq

private def box27919_0_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram19_run0 0 0 1 7 (-120792813620399) false).map Grid.toRows)
private def box27919_0_gram19_left : Option (Grid 12) := box27919_0_gram19_leftRows.map Grid.ofRows
private theorem box27919_0_gram19_left_eq : splitChild? row27919Orientation.signs box27919_0_gram19_run0 0 0 1 7 (-120792813620399) false = box27919_0_gram19_left := by decide +kernel

private def box27919_0_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_0_gram19_run0 0 0 1 7 (-120792813620399) true).map Grid.toRows)
private def box27919_0_gram19_right : Option (Grid 12) := box27919_0_gram19_rightRows.map Grid.ofRows
private theorem box27919_0_gram19_right_eq : splitChild? row27919Orientation.signs box27919_0_gram19_run0 0 0 1 7 (-120792813620399) true = box27919_0_gram19_right := by decide +kernel

private def box27919_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram19_left.bind (run row27919Orientation.signs 32 0x50a9a097a5b6ba9590a49073a753a54365b2a5926592a062b2814051a031967097409540213032105287a395a295817592a4a19460848573827390738073507397539453a25392537053a543b15291527642b28142515321502197402130321052878475a394857394539253a54185414031532121303210528785732173547153714371827132717031))).map Grid.toRows)
private def box27919_0_gram20_run0 : Option (Grid 12) := box27919_0_gram20_run0Rows.map Grid.ofRows
private theorem box27919_0_gram20_run0_eq : (box27919_0_gram19_left.bind (run row27919Orientation.signs 32 0x50a9a097a5b6ba9590a49073a753a54365b2a5926592a062b2814051a031967097409540213032105287a395a295817592a4a19460848573827390738073507397539453a25392537053a543b15291527642b28142515321502197402130321052878475a394857394539253a54185414031532121303210528785732173547153714371827132717031)) = box27919_0_gram20_run0 := by decide +kernel

private def box27919_0_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram20_run0.bind (run row27919Orientation.signs 32 0x50a9a097a5b6ba9590a49073a753a54365b2a5926592a062b2814051a031967097409540213032105287a395a295817592a4a19460848573827390738073507397539453a25392537053))).map Grid.toRows)
private def box27919_0_gram20_run32 : Option (Grid 12) := box27919_0_gram20_run32Rows.map Grid.ofRows
private theorem box27919_0_gram20_run32_eq : (box27919_0_gram20_run0.bind (run row27919Orientation.signs 32 0x50a9a097a5b6ba9590a49073a753a54365b2a5926592a062b2814051a031967097409540213032105287a395a295817592a4a19460848573827390738073507397539453a25392537053)) = box27919_0_gram20_run32 := by decide +kernel

private def box27919_0_gram20_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram20_run32.bind (run row27919Orientation.signs 5 0x50a9a097a5b6ba9590a4))).map Grid.toRows)
private def box27919_0_gram20_run64 : Option (Grid 12) := box27919_0_gram20_run64Rows.map Grid.ofRows
private theorem box27919_0_gram20_run64_eq : (box27919_0_gram20_run32.bind (run row27919Orientation.signs 5 0x50a9a097a5b6ba9590a4)) = box27919_0_gram20_run64 := by decide +kernel

private theorem box27919_0_gram20_run : box27919_0_gram19_left.bind (run row27919Orientation.signs 69 0x50a9a097a5b6ba9590a49073a753a54365b2a5926592a062b2814051a031967097409540213032105287a395a295817592a4a19460848573827390738073507397539453a25392537053a543b15291527642b28142515321502197402130321052878475a394857394539253a54185414031532121303210528785732173547153714371827132717031) = box27919_0_gram20_run64 :=
  run_from_eq row27919Orientation.signs 32 37 0x50a9a097a5b6ba9590a49073a753a54365b2a5926592a062b2814051a031967097409540213032105287a395a295817592a4a19460848573827390738073507397539453a25392537053a543b15291527642b28142515321502197402130321052878475a394857394539253a54185414031532121303210528785732173547153714371827132717031 box27919_0_gram20_run0_eq (run_from_eq row27919Orientation.signs 32 5 0x50a9a097a5b6ba9590a49073a753a54365b2a5926592a062b2814051a031967097409540213032105287a395a295817592a4a19460848573827390738073507397539453a25392537053 box27919_0_gram20_run32_eq (box27919_0_gram20_run64_eq))

def box27919_0_gram20 : Tree 12 := .close 69 0x50a9a097a5b6ba9590a49073a753a54365b2a5926592a062b2814051a031967097409540213032105287a395a295817592a4a19460848573827390738073507397539453a25392537053a543b15291527642b28142515321502197402130321052878475a394857394539253a54185414031532121303210528785732173547153714371827132717031
private theorem box27919_0_gram20_checked : box27919_0_gram20.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram19_left = true :=
  Tree.checkToFrom_close_eq box27919_0_gram20_run (by decide +kernel)

private def box27919_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram19_right.bind (run row27919Orientation.signs 32 0xa9539543a592a372a532a571954194a0a790a740a395a295a09592a490a4a19491739073a2539253a543a0624251a231a03197405287a395a19460848573917397539453a5438471a5418541534140319740a394a19481738073945391435471537143717031))).map Grid.toRows)
private def box27919_0_gram21_run0 : Option (Grid 12) := box27919_0_gram21_run0Rows.map Grid.ofRows
private theorem box27919_0_gram21_run0_eq : (box27919_0_gram19_right.bind (run row27919Orientation.signs 32 0xa9539543a592a372a532a571954194a0a790a740a395a295a09592a490a4a19491739073a2539253a543a0624251a231a03197405287a395a19460848573917397539453a5438471a5418541534140319740a394a19481738073945391435471537143717031)) = box27919_0_gram21_run0 := by decide +kernel

private def box27919_0_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram21_run0.bind (run row27919Orientation.signs 19 0xa9539543a592a372a532a571954194a0a790a740a395a295a09592a490a4a19491739073a253))).map Grid.toRows)
private def box27919_0_gram21_run32 : Option (Grid 12) := box27919_0_gram21_run32Rows.map Grid.ofRows
private theorem box27919_0_gram21_run32_eq : (box27919_0_gram21_run0.bind (run row27919Orientation.signs 19 0xa9539543a592a372a532a571954194a0a790a740a395a295a09592a490a4a19491739073a253)) = box27919_0_gram21_run32 := by decide +kernel

private theorem box27919_0_gram21_run : box27919_0_gram19_right.bind (run row27919Orientation.signs 51 0xa9539543a592a372a532a571954194a0a790a740a395a295a09592a490a4a19491739073a2539253a543a0624251a231a03197405287a395a19460848573917397539453a5438471a5418541534140319740a394a19481738073945391435471537143717031) = box27919_0_gram21_run32 :=
  run_from_eq row27919Orientation.signs 32 19 0xa9539543a592a372a532a571954194a0a790a740a395a295a09592a490a4a19491739073a2539253a543a0624251a231a03197405287a395a19460848573917397539453a5438471a5418541534140319740a394a19481738073945391435471537143717031 box27919_0_gram21_run0_eq (box27919_0_gram21_run32_eq)

def box27919_0_gram21 : Tree 12 := .close 51 0xa9539543a592a372a532a571954194a0a790a740a395a295a09592a490a4a19491739073a2539253a543a0624251a231a03197405287a395a19460848573917397539453a5438471a5418541534140319740a394a19481738073945391435471537143717031
private theorem box27919_0_gram21_checked : box27919_0_gram21.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram19_right = true :=
  Tree.checkToFrom_close_eq box27919_0_gram21_run (by decide +kernel)

def box27919_0_gram19 : Tree 12 := .split 4 0x8540827380737031 1 7 (-120792813620399) box27919_0_gram20 box27919_0_gram21
private theorem box27919_0_gram19_checked : box27919_0_gram19.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram18_left = true :=
  Tree.checkToFrom_split_eq box27919_0_gram19_run box27919_0_gram19_left_eq box27919_0_gram19_right_eq box27919_0_gram20_checked box27919_0_gram21_checked

private def box27919_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram18_right.bind (run row27919Orientation.signs 32 0x92312130321021a992b632959175a1949653925365b265929152973295329132b281532194502130632063b9b387528792b6b785b1756084968398738573827350736352b15291528132b781b28185414031b3215321632032105287b1756084857382739253905365924372b1528132b781b2814251854140315321502121303210528792b6b175857382735073975392534372b1528132b781b28142518541532121303210528785738273b1528132b2815321213032105287b175857382738132b7815321213032105287978385738273532198402130321021738073437132717031))).map Grid.toRows)
private def box27919_0_gram22_run0 : Option (Grid 12) := box27919_0_gram22_run0Rows.map Grid.ofRows
private theorem box27919_0_gram22_run0_eq : (box27919_0_gram18_right.bind (run row27919Orientation.signs 32 0x92312130321021a992b632959175a1949653925365b265929152973295329132b281532194502130632063b9b387528792b6b785b1756084968398738573827350736352b15291528132b781b28185414031b3215321632032105287b1756084857382739253905365924372b1528132b781b2814251854140315321502121303210528792b6b175857382735073975392534372b1528132b781b28142518541532121303210528785738273b1528132b2815321213032105287b175857382738132b7815321213032105287978385738273532198402130321021738073437132717031)) = box27919_0_gram22_run0 := by decide +kernel

private def box27919_0_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram22_run0.bind (run row27919Orientation.signs 32 0x92312130321021a992b632959175a1949653925365b265929152973295329132b281532194502130632063b9b387528792b6b785b1756084968398738573827350736352b15291528132b781b28185414031b3215321632032105287b1756084857382739253905365924372b1528132b781b2814251854140315321502121303210528792b6b175857382735073975392534372b1528132b781b2814251854153212130))).map Grid.toRows)
private def box27919_0_gram22_run32 : Option (Grid 12) := box27919_0_gram22_run32Rows.map Grid.ofRows
private theorem box27919_0_gram22_run32_eq : (box27919_0_gram22_run0.bind (run row27919Orientation.signs 32 0x92312130321021a992b632959175a1949653925365b265929152973295329132b281532194502130632063b9b387528792b6b785b1756084968398738573827350736352b15291528132b781b28185414031b3215321632032105287b1756084857382739253905365924372b1528132b781b2814251854140315321502121303210528792b6b175857382735073975392534372b1528132b781b2814251854153212130)) = box27919_0_gram22_run32 := by decide +kernel

private def box27919_0_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram22_run32.bind (run row27919Orientation.signs 32 0x92312130321021a992b632959175a1949653925365b265929152973295329132b281532194502130632063b9b387528792b6b785b1756084968398738573827350736352b15291528132b781b28185414031b3215321632032105287b175608485738273))).map Grid.toRows)
private def box27919_0_gram22_run64 : Option (Grid 12) := box27919_0_gram22_run64Rows.map Grid.ofRows
private theorem box27919_0_gram22_run64_eq : (box27919_0_gram22_run32.bind (run row27919Orientation.signs 32 0x92312130321021a992b632959175a1949653925365b265929152973295329132b281532194502130632063b9b387528792b6b785b1756084968398738573827350736352b15291528132b781b28185414031b3215321632032105287b175608485738273)) = box27919_0_gram22_run64 := by decide +kernel

private def box27919_0_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram22_run64.bind (run row27919Orientation.signs 18 0x92312130321021a992b632959175a1949653925365b265929152973295329132b2815321))).map Grid.toRows)
private def box27919_0_gram22_run96 : Option (Grid 12) := box27919_0_gram22_run96Rows.map Grid.ofRows
private theorem box27919_0_gram22_run96_eq : (box27919_0_gram22_run64.bind (run row27919Orientation.signs 18 0x92312130321021a992b632959175a1949653925365b265929152973295329132b2815321)) = box27919_0_gram22_run96 := by decide +kernel

private theorem box27919_0_gram22_run : box27919_0_gram18_right.bind (run row27919Orientation.signs 114 0x92312130321021a992b632959175a1949653925365b265929152973295329132b281532194502130632063b9b387528792b6b785b1756084968398738573827350736352b15291528132b781b28185414031b3215321632032105287b1756084857382739253905365924372b1528132b781b2814251854140315321502121303210528792b6b175857382735073975392534372b1528132b781b28142518541532121303210528785738273b1528132b2815321213032105287b175857382738132b7815321213032105287978385738273532198402130321021738073437132717031) = box27919_0_gram22_run96 :=
  run_from_eq row27919Orientation.signs 32 82 0x92312130321021a992b632959175a1949653925365b265929152973295329132b281532194502130632063b9b387528792b6b785b1756084968398738573827350736352b15291528132b781b28185414031b3215321632032105287b1756084857382739253905365924372b1528132b781b2814251854140315321502121303210528792b6b175857382735073975392534372b1528132b781b28142518541532121303210528785738273b1528132b2815321213032105287b175857382738132b7815321213032105287978385738273532198402130321021738073437132717031 box27919_0_gram22_run0_eq (run_from_eq row27919Orientation.signs 32 50 0x92312130321021a992b632959175a1949653925365b265929152973295329132b281532194502130632063b9b387528792b6b785b1756084968398738573827350736352b15291528132b781b28185414031b3215321632032105287b1756084857382739253905365924372b1528132b781b2814251854140315321502121303210528792b6b175857382735073975392534372b1528132b781b2814251854153212130 box27919_0_gram22_run32_eq (run_from_eq row27919Orientation.signs 32 18 0x92312130321021a992b632959175a1949653925365b265929152973295329132b281532194502130632063b9b387528792b6b785b1756084968398738573827350736352b15291528132b781b28185414031b3215321632032105287b175608485738273 box27919_0_gram22_run64_eq (box27919_0_gram22_run96_eq)))

def box27919_0_gram22 : Tree 12 := .close 114 0x92312130321021a992b632959175a1949653925365b265929152973295329132b281532194502130632063b9b387528792b6b785b1756084968398738573827350736352b15291528132b781b28185414031b3215321632032105287b1756084857382739253905365924372b1528132b781b2814251854140315321502121303210528792b6b175857382735073975392534372b1528132b781b28142518541532121303210528785738273b1528132b2815321213032105287b175857382738132b7815321213032105287978385738273532198402130321021738073437132717031
private theorem box27919_0_gram22_checked : box27919_0_gram22.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram18_right = true :=
  Tree.checkToFrom_close_eq box27919_0_gram22_run (by decide +kernel)

def box27919_0_gram18 : Tree 12 := .split 3 0x435085415471 3 7 (65066885281826) box27919_0_gram19 box27919_0_gram22
private theorem box27919_0_gram18_checked : box27919_0_gram18.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram16_right = true :=
  Tree.checkToFrom_split_eq box27919_0_gram18_run box27919_0_gram18_left_eq box27919_0_gram18_right_eq box27919_0_gram19_checked box27919_0_gram22_checked

def box27919_0_gram16 : Tree 12 := .split 12 0x321082735021213032102130321021303210213097533271 1 7 (-132702028681120) box27919_0_gram17 box27919_0_gram18
private theorem box27919_0_gram16_checked : box27919_0_gram16.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box27919_0_gram16_run box27919_0_gram16_left_eq box27919_0_gram16_right_eq box27919_0_gram17_checked box27919_0_gram18_checked

def box27919_0_gram4 : Tree 12 := .split 0 0x0 3 7 (47914549545854) box27919_0_gram5 box27919_0_gram16
private theorem box27919_0_gram4_checked : box27919_0_gram4.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box27919_0_gram4_run box27919_0_gram4_left_eq box27919_0_gram4_right_eq box27919_0_gram5_checked box27919_0_gram16_checked

def box27919_0_gram2 : Tree 12 := .split 0 0x0 1 7 (-156520458802562) box27919_0_gram3 box27919_0_gram4
private theorem box27919_0_gram2_checked : box27919_0_gram2.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box27919_0_gram2_run box27919_0_gram2_left_eq box27919_0_gram2_right_eq box27919_0_gram3_checked box27919_0_gram4_checked

private def box27919_0_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_0_gram1_right.bind (run row27919Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27919_0_gram23_run0 : Option (Grid 12) := box27919_0_gram23_run0Rows.map Grid.ofRows
private theorem box27919_0_gram23_run0_eq : (box27919_0_gram1_right.bind (run row27919Orientation.signs 2 0x31203271)) = box27919_0_gram23_run0 := by decide +kernel

private theorem box27919_0_gram23_run : box27919_0_gram1_right.bind (run row27919Orientation.signs 2 0x31203271) = box27919_0_gram23_run0 :=
  box27919_0_gram23_run0_eq

def box27919_0_gram23 : Tree 12 := .close 2 0x31203271
private theorem box27919_0_gram23_checked : box27919_0_gram23.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box27919_0_gram23_run (by decide +kernel)

def box27919_0_gram1 : Tree 12 := .split 1 0x8271 3 7 (82219221017798) box27919_0_gram2 box27919_0_gram23
theorem box27919_0_gram1_checked : box27919_0_gram1.checkToFrom row27919Orientation.signs (fun _ => false) box27919_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27919_0_gram1_run box27919_0_gram1_left_eq box27919_0_gram1_right_eq box27919_0_gram2_checked box27919_0_gram23_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
