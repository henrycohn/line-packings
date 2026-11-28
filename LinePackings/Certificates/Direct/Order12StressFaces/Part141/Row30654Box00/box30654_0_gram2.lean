module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part141.Row30654Box00.Bounds

/-! # Gram checks for row 30654 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30654_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram1_left.bind (run row30654Orientation.signs 2 0x63b86185))).map Grid.toRows)
private def box30654_0_gram2_run0 : Option (Grid 12) := box30654_0_gram2_run0Rows.map Grid.ofRows
private theorem box30654_0_gram2_run0_eq : (box30654_0_gram1_left.bind (run row30654Orientation.signs 2 0x63b86185)) = box30654_0_gram2_run0 := by decide +kernel

private theorem box30654_0_gram2_run : box30654_0_gram1_left.bind (run row30654Orientation.signs 2 0x63b86185) = box30654_0_gram2_run0 :=
  box30654_0_gram2_run0_eq

private def box30654_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram2_run0 0 0 6 7 (61246738316794) false).map Grid.toRows)
private def box30654_0_gram2_left : Option (Grid 12) := box30654_0_gram2_leftRows.map Grid.ofRows
private theorem box30654_0_gram2_left_eq : splitChild? row30654Orientation.signs box30654_0_gram2_run0 0 0 6 7 (61246738316794) false = box30654_0_gram2_left := by decide +kernel

private def box30654_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram2_run0 0 0 6 7 (61246738316794) true).map Grid.toRows)
private def box30654_0_gram2_right : Option (Grid 12) := box30654_0_gram2_rightRows.map Grid.ofRows
private theorem box30654_0_gram2_right_eq : splitChild? row30654Orientation.signs box30654_0_gram2_run0 0 0 6 7 (61246738316794) true = box30654_0_gram2_right := by decide +kernel

private def box30654_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram2_left.bind (run row30654Orientation.signs 32 0x96baa4b996b863a864a773b6a2b692b6ba76b27686b3986376b2b46296bab3a996b863a864a7ba76b276827686b3986376b2b3a996b863a8ba76b27686b3986376b2b3a996b863a8b27686b3986376b296b863a8ba76b27686b376b2b3a963a8ba76b27686b363a886b363a886b398a376b2b3a963a8a3b6ba76b27686b376b2b3a963a886a7a3b6ba76b27676b263a886a7b276a38476b2ba728476b2766472))).map Grid.toRows)
private def box30654_0_gram3_run0 : Option (Grid 12) := box30654_0_gram3_run0Rows.map Grid.ofRows
private theorem box30654_0_gram3_run0_eq : (box30654_0_gram2_left.bind (run row30654Orientation.signs 32 0x96baa4b996b863a864a773b6a2b692b6ba76b27686b3986376b2b46296bab3a996b863a864a7ba76b276827686b3986376b2b3a996b863a8ba76b27686b3986376b2b3a996b863a8b27686b3986376b296b863a8ba76b27686b376b2b3a963a8ba76b27686b363a886b363a886b398a376b2b3a963a8a3b6ba76b27686b376b2b3a963a886a7a3b6ba76b27676b263a886a7b276a38476b2ba728476b2766472)) = box30654_0_gram3_run0 := by decide +kernel

private def box30654_0_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram3_run0.bind (run row30654Orientation.signs 32 0x96baa4b996b863a864a773b6a2b692b6ba76b27686b3986376b2b46296bab3a996b863a864a7ba76b276827686b3986376b2b3a996b863a8ba76b27686b3986376b2b3a996b863a8b27686b3986376b296b863a8ba76b27686b376b2b3a963a8))).map Grid.toRows)
private def box30654_0_gram3_run32 : Option (Grid 12) := box30654_0_gram3_run32Rows.map Grid.ofRows
private theorem box30654_0_gram3_run32_eq : (box30654_0_gram3_run0.bind (run row30654Orientation.signs 32 0x96baa4b996b863a864a773b6a2b692b6ba76b27686b3986376b2b46296bab3a996b863a864a7ba76b276827686b3986376b2b3a996b863a8ba76b27686b3986376b2b3a996b863a8b27686b3986376b296b863a8ba76b27686b376b2b3a963a8)) = box30654_0_gram3_run32 := by decide +kernel

private def box30654_0_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram3_run32.bind (run row30654Orientation.signs 16 0x96baa4b996b863a864a773b6a2b692b6ba76b27686b3986376b2b46296bab3a9))).map Grid.toRows)
private def box30654_0_gram3_run64 : Option (Grid 12) := box30654_0_gram3_run64Rows.map Grid.ofRows
private theorem box30654_0_gram3_run64_eq : (box30654_0_gram3_run32.bind (run row30654Orientation.signs 16 0x96baa4b996b863a864a773b6a2b692b6ba76b27686b3986376b2b46296bab3a9)) = box30654_0_gram3_run64 := by decide +kernel

private theorem box30654_0_gram3_run : box30654_0_gram2_left.bind (run row30654Orientation.signs 80 0x96baa4b996b863a864a773b6a2b692b6ba76b27686b3986376b2b46296bab3a996b863a864a7ba76b276827686b3986376b2b3a996b863a8ba76b27686b3986376b2b3a996b863a8b27686b3986376b296b863a8ba76b27686b376b2b3a963a8ba76b27686b363a886b363a886b398a376b2b3a963a8a3b6ba76b27686b376b2b3a963a886a7a3b6ba76b27676b263a886a7b276a38476b2ba728476b2766472) = box30654_0_gram3_run64 :=
  run_from_eq row30654Orientation.signs 32 48 0x96baa4b996b863a864a773b6a2b692b6ba76b27686b3986376b2b46296bab3a996b863a864a7ba76b276827686b3986376b2b3a996b863a8ba76b27686b3986376b2b3a996b863a8b27686b3986376b296b863a8ba76b27686b376b2b3a963a8ba76b27686b363a886b363a886b398a376b2b3a963a8a3b6ba76b27686b376b2b3a963a886a7a3b6ba76b27676b263a886a7b276a38476b2ba728476b2766472 box30654_0_gram3_run0_eq (run_from_eq row30654Orientation.signs 32 16 0x96baa4b996b863a864a773b6a2b692b6ba76b27686b3986376b2b46296bab3a996b863a864a7ba76b276827686b3986376b2b3a996b863a8ba76b27686b3986376b2b3a996b863a8b27686b3986376b296b863a8ba76b27686b376b2b3a963a8 box30654_0_gram3_run32_eq (box30654_0_gram3_run64_eq))

private def box30654_0_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram3_run64 0 0 6 8 (-133785224560524) false).map Grid.toRows)
private def box30654_0_gram3_left : Option (Grid 12) := box30654_0_gram3_leftRows.map Grid.ofRows
private theorem box30654_0_gram3_left_eq : splitChild? row30654Orientation.signs box30654_0_gram3_run64 0 0 6 8 (-133785224560524) false = box30654_0_gram3_left := by decide +kernel

private def box30654_0_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram3_run64 0 0 6 8 (-133785224560524) true).map Grid.toRows)
private def box30654_0_gram3_right : Option (Grid 12) := box30654_0_gram3_rightRows.map Grid.ofRows
private theorem box30654_0_gram3_right_eq : splitChild? row30654Orientation.signs box30654_0_gram3_run64 0 0 6 8 (-133785224560524) true = box30654_0_gram3_right := by decide +kernel

private def box30654_0_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram3_left.bind (run row30654Orientation.signs 13 0x98a686b39683986398a296b863b892b863a88276b863986398a2))).map Grid.toRows)
private def box30654_0_gram4_run0 : Option (Grid 12) := box30654_0_gram4_run0Rows.map Grid.ofRows
private theorem box30654_0_gram4_run0_eq : (box30654_0_gram3_left.bind (run row30654Orientation.signs 13 0x98a686b39683986398a296b863b892b863a88276b863986398a2)) = box30654_0_gram4_run0 := by decide +kernel

private theorem box30654_0_gram4_run : box30654_0_gram3_left.bind (run row30654Orientation.signs 13 0x98a686b39683986398a296b863b892b863a88276b863986398a2) = box30654_0_gram4_run0 :=
  box30654_0_gram4_run0_eq

def box30654_0_gram4 : Tree 12 := .close 13 0x98a686b39683986398a296b863b892b863a88276b863986398a2
private theorem box30654_0_gram4_checked : box30654_0_gram4.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram3_left = true :=
  Tree.checkToFrom_close_eq box30654_0_gram4_run (by decide +kernel)

private def box30654_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram3_right.bind (run row30654Orientation.signs 32 0x5142425152415421213032b6527632b531b521a4b194b462b162a152915252412130a4b9b3a963b853b892b895a864a7a2b682b632b6b5a6a7867586ba76b876527632b531b5a1858175b165b174715495b3b8639863756376b298a2b3a996b863a853a873b6a2b692b6b5a675a654a652a6a786a5867386ba76b276827652769863756376b2))).map Grid.toRows)
private def box30654_0_gram5_run0 : Option (Grid 12) := box30654_0_gram5_run0Rows.map Grid.ofRows
private theorem box30654_0_gram5_run0_eq : (box30654_0_gram3_right.bind (run row30654Orientation.signs 32 0x5142425152415421213032b6527632b531b521a4b194b462b162a152915252412130a4b9b3a963b853b892b895a864a7a2b682b632b6b5a6a7867586ba76b876527632b531b5a1858175b165b174715495b3b8639863756376b298a2b3a996b863a853a873b6a2b692b6b5a675a654a652a6a786a5867386ba76b276827652769863756376b2)) = box30654_0_gram5_run0 := by decide +kernel

private def box30654_0_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram5_run0.bind (run row30654Orientation.signs 32 0x5142425152415421213032b6527632b531b521a4b194b462b162a152915252412130a4b9b3a963b853b892b895a864a7a2b682b632b6b5a6a7867586ba76b876527632b531b5))).map Grid.toRows)
private def box30654_0_gram5_run32 : Option (Grid 12) := box30654_0_gram5_run32Rows.map Grid.ofRows
private theorem box30654_0_gram5_run32_eq : (box30654_0_gram5_run0.bind (run row30654Orientation.signs 32 0x5142425152415421213032b6527632b531b521a4b194b462b162a152915252412130a4b9b3a963b853b892b895a864a7a2b682b632b6b5a6a7867586ba76b876527632b531b5)) = box30654_0_gram5_run32 := by decide +kernel

private def box30654_0_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram5_run32.bind (run row30654Orientation.signs 3 0x514242515241))).map Grid.toRows)
private def box30654_0_gram5_run64 : Option (Grid 12) := box30654_0_gram5_run64Rows.map Grid.ofRows
private theorem box30654_0_gram5_run64_eq : (box30654_0_gram5_run32.bind (run row30654Orientation.signs 3 0x514242515241)) = box30654_0_gram5_run64 := by decide +kernel

private theorem box30654_0_gram5_run : box30654_0_gram3_right.bind (run row30654Orientation.signs 67 0x5142425152415421213032b6527632b531b521a4b194b462b162a152915252412130a4b9b3a963b853b892b895a864a7a2b682b632b6b5a6a7867586ba76b876527632b531b5a1858175b165b174715495b3b8639863756376b298a2b3a996b863a853a873b6a2b692b6b5a675a654a652a6a786a5867386ba76b276827652769863756376b2) = box30654_0_gram5_run64 :=
  run_from_eq row30654Orientation.signs 32 35 0x5142425152415421213032b6527632b531b521a4b194b462b162a152915252412130a4b9b3a963b853b892b895a864a7a2b682b632b6b5a6a7867586ba76b876527632b531b5a1858175b165b174715495b3b8639863756376b298a2b3a996b863a853a873b6a2b692b6b5a675a654a652a6a786a5867386ba76b276827652769863756376b2 box30654_0_gram5_run0_eq (run_from_eq row30654Orientation.signs 32 3 0x5142425152415421213032b6527632b531b521a4b194b462b162a152915252412130a4b9b3a963b853b892b895a864a7a2b682b632b6b5a6a7867586ba76b876527632b531b5 box30654_0_gram5_run32_eq (box30654_0_gram5_run64_eq))

def box30654_0_gram5 : Tree 12 := .close 67 0x5142425152415421213032b6527632b531b521a4b194b462b162a152915252412130a4b9b3a963b853b892b895a864a7a2b682b632b6b5a6a7867586ba76b876527632b531b5a1858175b165b174715495b3b8639863756376b298a2b3a996b863a853a873b6a2b692b6b5a675a654a652a6a786a5867386ba76b276827652769863756376b2
private theorem box30654_0_gram5_checked : box30654_0_gram5.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram3_right = true :=
  Tree.checkToFrom_close_eq box30654_0_gram5_run (by decide +kernel)

def box30654_0_gram3 : Tree 12 := .split 80 0x96baa4b996b863a864a773b6a2b692b6ba76b27686b3986376b2b46296bab3a996b863a864a7ba76b276827686b3986376b2b3a996b863a8ba76b27686b3986376b2b3a996b863a8b27686b3986376b296b863a8ba76b27686b376b2b3a963a8ba76b27686b363a886b363a886b398a376b2b3a963a8a3b6ba76b27686b376b2b3a963a886a7a3b6ba76b27676b263a886a7b276a38476b2ba728476b2766472 6 8 (-133785224560524) box30654_0_gram4 box30654_0_gram5
private theorem box30654_0_gram3_checked : box30654_0_gram3.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram2_left = true :=
  Tree.checkToFrom_split_eq box30654_0_gram3_run box30654_0_gram3_left_eq box30654_0_gram3_right_eq box30654_0_gram4_checked box30654_0_gram5_checked

private def box30654_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram2_right.bind (run row30654Orientation.signs 1 0x64a7))).map Grid.toRows)
private def box30654_0_gram6_run0 : Option (Grid 12) := box30654_0_gram6_run0Rows.map Grid.ofRows
private theorem box30654_0_gram6_run0_eq : (box30654_0_gram2_right.bind (run row30654Orientation.signs 1 0x64a7)) = box30654_0_gram6_run0 := by decide +kernel

private theorem box30654_0_gram6_run : box30654_0_gram2_right.bind (run row30654Orientation.signs 1 0x64a7) = box30654_0_gram6_run0 :=
  box30654_0_gram6_run0_eq

private def box30654_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram6_run0 0 0 6 8 (-152404737349042) false).map Grid.toRows)
private def box30654_0_gram6_left : Option (Grid 12) := box30654_0_gram6_leftRows.map Grid.ofRows
private theorem box30654_0_gram6_left_eq : splitChild? row30654Orientation.signs box30654_0_gram6_run0 0 0 6 8 (-152404737349042) false = box30654_0_gram6_left := by decide +kernel

private def box30654_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram6_run0 0 0 6 8 (-152404737349042) true).map Grid.toRows)
private def box30654_0_gram6_right : Option (Grid 12) := box30654_0_gram6_rightRows.map Grid.ofRows
private theorem box30654_0_gram6_right_eq : splitChild? row30654Orientation.signs box30654_0_gram6_run0 0 0 6 8 (-152404737349042) true = box30654_0_gram6_right := by decide +kernel

private def box30654_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram6_left.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_0_gram7_run0 : Option (Grid 12) := box30654_0_gram7_run0Rows.map Grid.ofRows
private theorem box30654_0_gram7_run0_eq : (box30654_0_gram6_left.bind (run row30654Orientation.signs 1 0x8076)) = box30654_0_gram7_run0 := by decide +kernel

private theorem box30654_0_gram7_run : box30654_0_gram6_left.bind (run row30654Orientation.signs 1 0x8076) = box30654_0_gram7_run0 :=
  box30654_0_gram7_run0_eq

def box30654_0_gram7 : Tree 12 := .close 1 0x8076
private theorem box30654_0_gram7_checked : box30654_0_gram7.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box30654_0_gram7_run (by decide +kernel)

private def box30654_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram6_right.bind (run row30654Orientation.signs 11 0x96b8986396b8986396b863a8a3b663a8a3b5ba53a586))).map Grid.toRows)
private def box30654_0_gram8_run0 : Option (Grid 12) := box30654_0_gram8_run0Rows.map Grid.ofRows
private theorem box30654_0_gram8_run0_eq : (box30654_0_gram6_right.bind (run row30654Orientation.signs 11 0x96b8986396b8986396b863a8a3b663a8a3b5ba53a586)) = box30654_0_gram8_run0 := by decide +kernel

private theorem box30654_0_gram8_run : box30654_0_gram6_right.bind (run row30654Orientation.signs 11 0x96b8986396b8986396b863a8a3b663a8a3b5ba53a586) = box30654_0_gram8_run0 :=
  box30654_0_gram8_run0_eq

private def box30654_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram8_run0 0 0 6 7 (85065168438236) false).map Grid.toRows)
private def box30654_0_gram8_left : Option (Grid 12) := box30654_0_gram8_leftRows.map Grid.ofRows
private theorem box30654_0_gram8_left_eq : splitChild? row30654Orientation.signs box30654_0_gram8_run0 0 0 6 7 (85065168438236) false = box30654_0_gram8_left := by decide +kernel

private def box30654_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram8_run0 0 0 6 7 (85065168438236) true).map Grid.toRows)
private def box30654_0_gram8_right : Option (Grid 12) := box30654_0_gram8_rightRows.map Grid.ofRows
private theorem box30654_0_gram8_right_eq : splitChild? row30654Orientation.signs box30654_0_gram8_run0 0 0 6 7 (85065168438236) true = box30654_0_gram8_right := by decide +kernel

private theorem box30654_0_gram9_run : box30654_0_gram8_left.bind (run row30654Orientation.signs 0 0x0) = box30654_0_gram8_left :=
  run_from_zero row30654Orientation.signs 0 box30654_0_gram8_left

private def box30654_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram8_left 0 0 6 8 (-130644167954360) false).map Grid.toRows)
private def box30654_0_gram9_left : Option (Grid 12) := box30654_0_gram9_leftRows.map Grid.ofRows
private theorem box30654_0_gram9_left_eq : splitChild? row30654Orientation.signs box30654_0_gram8_left 0 0 6 8 (-130644167954360) false = box30654_0_gram9_left := by decide +kernel

private def box30654_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram8_left 0 0 6 8 (-130644167954360) true).map Grid.toRows)
private def box30654_0_gram9_right : Option (Grid 12) := box30654_0_gram9_rightRows.map Grid.ofRows
private theorem box30654_0_gram9_right_eq : splitChild? row30654Orientation.signs box30654_0_gram8_left 0 0 6 8 (-130644167954360) true = box30654_0_gram9_right := by decide +kernel

private def box30654_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram9_left.bind (run row30654Orientation.signs 11 0x96a898a686b3986396b863b896a863a898a6b3869863))).map Grid.toRows)
private def box30654_0_gram10_run0 : Option (Grid 12) := box30654_0_gram10_run0Rows.map Grid.ofRows
private theorem box30654_0_gram10_run0_eq : (box30654_0_gram9_left.bind (run row30654Orientation.signs 11 0x96a898a686b3986396b863b896a863a898a6b3869863)) = box30654_0_gram10_run0 := by decide +kernel

private theorem box30654_0_gram10_run : box30654_0_gram9_left.bind (run row30654Orientation.signs 11 0x96a898a686b3986396b863b896a863a898a6b3869863) = box30654_0_gram10_run0 :=
  box30654_0_gram10_run0_eq

def box30654_0_gram10 : Tree 12 := .close 11 0x96a898a686b3986396b863b896a863a898a6b3869863
private theorem box30654_0_gram10_checked : box30654_0_gram10.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram9_left = true :=
  Tree.checkToFrom_close_eq box30654_0_gram10_run (by decide +kernel)

private def box30654_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram9_right.bind (run row30654Orientation.signs 24 0xb3a964b74376ba85b46363b864b7b5a6b863b463ba53b3a94376ba85a36564b7b5a67386ba5363a853a8ba86a586a386))).map Grid.toRows)
private def box30654_0_gram11_run0 : Option (Grid 12) := box30654_0_gram11_run0Rows.map Grid.ofRows
private theorem box30654_0_gram11_run0_eq : (box30654_0_gram9_right.bind (run row30654Orientation.signs 24 0xb3a964b74376ba85b46363b864b7b5a6b863b463ba53b3a94376ba85a36564b7b5a67386ba5363a853a8ba86a586a386)) = box30654_0_gram11_run0 := by decide +kernel

private theorem box30654_0_gram11_run : box30654_0_gram9_right.bind (run row30654Orientation.signs 24 0xb3a964b74376ba85b46363b864b7b5a6b863b463ba53b3a94376ba85a36564b7b5a67386ba5363a853a8ba86a586a386) = box30654_0_gram11_run0 :=
  box30654_0_gram11_run0_eq

private def box30654_0_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram11_run0 0 0 6 7 (73155953377515) false).map Grid.toRows)
private def box30654_0_gram11_left : Option (Grid 12) := box30654_0_gram11_leftRows.map Grid.ofRows
private theorem box30654_0_gram11_left_eq : splitChild? row30654Orientation.signs box30654_0_gram11_run0 0 0 6 7 (73155953377515) false = box30654_0_gram11_left := by decide +kernel

private def box30654_0_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram11_run0 0 0 6 7 (73155953377515) true).map Grid.toRows)
private def box30654_0_gram11_right : Option (Grid 12) := box30654_0_gram11_rightRows.map Grid.ofRows
private theorem box30654_0_gram11_right_eq : splitChild? row30654Orientation.signs box30654_0_gram11_run0 0 0 6 7 (73155953377515) true = box30654_0_gram11_right := by decide +kernel

private def box30654_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram11_left.bind (run row30654Orientation.signs 32 0xb72121303210b1a9217631b5b1a5618591a471a4b174716481a261a2a142213031b5a175b162213031b5a1858153b162213031b5b162213031b5b1747154b1622130312032b654a631b5b17471547563b463a4b963b864b754a64376b165b863b463a4b9b3a964b773b6a2b6b5a675a67386ba764376b276a176b463))).map Grid.toRows)
private def box30654_0_gram12_run0 : Option (Grid 12) := box30654_0_gram12_run0Rows.map Grid.ofRows
private theorem box30654_0_gram12_run0_eq : (box30654_0_gram11_left.bind (run row30654Orientation.signs 32 0xb72121303210b1a9217631b5b1a5618591a471a4b174716481a261a2a142213031b5a175b162213031b5a1858153b162213031b5b162213031b5b1747154b1622130312032b654a631b5b17471547563b463a4b963b864b754a64376b165b863b463a4b9b3a964b773b6a2b6b5a675a67386ba764376b276a176b463)) = box30654_0_gram12_run0 := by decide +kernel

private def box30654_0_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram12_run0.bind (run row30654Orientation.signs 30 0xb72121303210b1a9217631b5b1a5618591a471a4b174716481a261a2a142213031b5a175b162213031b5a1858153b162213031b5b162213031b5b174))).map Grid.toRows)
private def box30654_0_gram12_run32 : Option (Grid 12) := box30654_0_gram12_run32Rows.map Grid.ofRows
private theorem box30654_0_gram12_run32_eq : (box30654_0_gram12_run0.bind (run row30654Orientation.signs 30 0xb72121303210b1a9217631b5b1a5618591a471a4b174716481a261a2a142213031b5a175b162213031b5a1858153b162213031b5b162213031b5b174)) = box30654_0_gram12_run32 := by decide +kernel

private theorem box30654_0_gram12_run : box30654_0_gram11_left.bind (run row30654Orientation.signs 62 0xb72121303210b1a9217631b5b1a5618591a471a4b174716481a261a2a142213031b5a175b162213031b5a1858153b162213031b5b162213031b5b1747154b1622130312032b654a631b5b17471547563b463a4b963b864b754a64376b165b863b463a4b9b3a964b773b6a2b6b5a675a67386ba764376b276a176b463) = box30654_0_gram12_run32 :=
  run_from_eq row30654Orientation.signs 32 30 0xb72121303210b1a9217631b5b1a5618591a471a4b174716481a261a2a142213031b5a175b162213031b5a1858153b162213031b5b162213031b5b1747154b1622130312032b654a631b5b17471547563b463a4b963b864b754a64376b165b863b463a4b9b3a964b773b6a2b6b5a675a67386ba764376b276a176b463 box30654_0_gram12_run0_eq (box30654_0_gram12_run32_eq)

def box30654_0_gram12 : Tree 12 := .close 62 0xb72121303210b1a9217631b5b1a5618591a471a4b174716481a261a2a142213031b5a175b162213031b5a1858153b162213031b5b162213031b5b1747154b1622130312032b654a631b5b17471547563b463a4b963b864b754a64376b165b863b463a4b9b3a964b773b6a2b6b5a675a67386ba764376b276a176b463
private theorem box30654_0_gram12_checked : box30654_0_gram12.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram11_left = true :=
  Tree.checkToFrom_close_eq box30654_0_gram12_run (by decide +kernel)

private def box30654_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram11_right.bind (run row30654Orientation.signs 32 0x321021a4316461a2a1422130a4b964b742b732b64376a17631b5a175b165a165b17471547563b463546361433120b3a964b764a7438773b6a2b632b6b5a675a67386ba768476b276b463))).map Grid.toRows)
private def box30654_0_gram13_run0 : Option (Grid 12) := box30654_0_gram13_run0Rows.map Grid.ofRows
private theorem box30654_0_gram13_run0_eq : (box30654_0_gram11_right.bind (run row30654Orientation.signs 32 0x321021a4316461a2a1422130a4b964b742b732b64376a17631b5a175b165a165b17471547563b463546361433120b3a964b764a7438773b6a2b632b6b5a675a67386ba768476b276b463)) = box30654_0_gram13_run0 := by decide +kernel

private def box30654_0_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram13_run0.bind (run row30654Orientation.signs 5 0x321021a4316461a2a142))).map Grid.toRows)
private def box30654_0_gram13_run32 : Option (Grid 12) := box30654_0_gram13_run32Rows.map Grid.ofRows
private theorem box30654_0_gram13_run32_eq : (box30654_0_gram13_run0.bind (run row30654Orientation.signs 5 0x321021a4316461a2a142)) = box30654_0_gram13_run32 := by decide +kernel

private theorem box30654_0_gram13_run : box30654_0_gram11_right.bind (run row30654Orientation.signs 37 0x321021a4316461a2a1422130a4b964b742b732b64376a17631b5a175b165a165b17471547563b463546361433120b3a964b764a7438773b6a2b632b6b5a675a67386ba768476b276b463) = box30654_0_gram13_run32 :=
  run_from_eq row30654Orientation.signs 32 5 0x321021a4316461a2a1422130a4b964b742b732b64376a17631b5a175b165a165b17471547563b463546361433120b3a964b764a7438773b6a2b632b6b5a675a67386ba768476b276b463 box30654_0_gram13_run0_eq (box30654_0_gram13_run32_eq)

def box30654_0_gram13 : Tree 12 := .close 37 0x321021a4316461a2a1422130a4b964b742b732b64376a17631b5a175b165a165b17471547563b463546361433120b3a964b764a7438773b6a2b632b6b5a675a67386ba768476b276b463
private theorem box30654_0_gram13_checked : box30654_0_gram13.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram11_right = true :=
  Tree.checkToFrom_close_eq box30654_0_gram13_run (by decide +kernel)

def box30654_0_gram11 : Tree 12 := .split 24 0xb3a964b74376ba85b46363b864b7b5a6b863b463ba53b3a94376ba85a36564b7b5a67386ba5363a853a8ba86a586a386 6 7 (73155953377515) box30654_0_gram12 box30654_0_gram13
private theorem box30654_0_gram11_checked : box30654_0_gram11.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram9_right = true :=
  Tree.checkToFrom_split_eq box30654_0_gram11_run box30654_0_gram11_left_eq box30654_0_gram11_right_eq box30654_0_gram12_checked box30654_0_gram13_checked

def box30654_0_gram9 : Tree 12 := .split 0 0x0 6 8 (-130644167954360) box30654_0_gram10 box30654_0_gram11
private theorem box30654_0_gram9_checked : box30654_0_gram9.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram8_left = true :=
  Tree.checkToFrom_split_eq box30654_0_gram9_run box30654_0_gram9_left_eq box30654_0_gram9_right_eq box30654_0_gram10_checked box30654_0_gram11_checked

private def box30654_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram8_right.bind (run row30654Orientation.signs 6 0x64b742b7b46264b764a7b276))).map Grid.toRows)
private def box30654_0_gram14_run0 : Option (Grid 12) := box30654_0_gram14_run0Rows.map Grid.ofRows
private theorem box30654_0_gram14_run0_eq : (box30654_0_gram8_right.bind (run row30654Orientation.signs 6 0x64b742b7b46264b764a7b276)) = box30654_0_gram14_run0 := by decide +kernel

private theorem box30654_0_gram14_run : box30654_0_gram8_right.bind (run row30654Orientation.signs 6 0x64b742b7b46264b764a7b276) = box30654_0_gram14_run0 :=
  box30654_0_gram14_run0_eq

private def box30654_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram14_run0 0 0 6 8 (-130644167954360) false).map Grid.toRows)
private def box30654_0_gram14_left : Option (Grid 12) := box30654_0_gram14_leftRows.map Grid.ofRows
private theorem box30654_0_gram14_left_eq : splitChild? row30654Orientation.signs box30654_0_gram14_run0 0 0 6 8 (-130644167954360) false = box30654_0_gram14_left := by decide +kernel

private def box30654_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30654Orientation.signs box30654_0_gram14_run0 0 0 6 8 (-130644167954360) true).map Grid.toRows)
private def box30654_0_gram14_right : Option (Grid 12) := box30654_0_gram14_rightRows.map Grid.ofRows
private theorem box30654_0_gram14_right_eq : splitChild? row30654Orientation.signs box30654_0_gram14_run0 0 0 6 8 (-130644167954360) true = box30654_0_gram14_right := by decide +kernel

private def box30654_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram14_left.bind (run row30654Orientation.signs 1 0x8076))).map Grid.toRows)
private def box30654_0_gram15_run0 : Option (Grid 12) := box30654_0_gram15_run0Rows.map Grid.ofRows
private theorem box30654_0_gram15_run0_eq : (box30654_0_gram14_left.bind (run row30654Orientation.signs 1 0x8076)) = box30654_0_gram15_run0 := by decide +kernel

private theorem box30654_0_gram15_run : box30654_0_gram14_left.bind (run row30654Orientation.signs 1 0x8076) = box30654_0_gram15_run0 :=
  box30654_0_gram15_run0_eq

def box30654_0_gram15 : Tree 12 := .close 1 0x8076
private theorem box30654_0_gram15_checked : box30654_0_gram15.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box30654_0_gram15_run (by decide +kernel)

private def box30654_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram14_right.bind (run row30654Orientation.signs 32 0x321031a9217691a471a4316461a2a14221303120a4b9a2b632b631b5ba85a175a165b1747154b563b4635463b3a975a863a853a8438775a6ba86a586a38673868476))).map Grid.toRows)
private def box30654_0_gram16_run0 : Option (Grid 12) := box30654_0_gram16_run0Rows.map Grid.ofRows
private theorem box30654_0_gram16_run0_eq : (box30654_0_gram14_right.bind (run row30654Orientation.signs 32 0x321031a9217691a471a4316461a2a14221303120a4b9a2b632b631b5ba85a175a165b1747154b563b4635463b3a975a863a853a8438775a6ba86a586a38673868476)) = box30654_0_gram16_run0 := by decide +kernel

private def box30654_0_gram16_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30654_0_gram16_run0.bind (run row30654Orientation.signs 1 0x3210))).map Grid.toRows)
private def box30654_0_gram16_run32 : Option (Grid 12) := box30654_0_gram16_run32Rows.map Grid.ofRows
private theorem box30654_0_gram16_run32_eq : (box30654_0_gram16_run0.bind (run row30654Orientation.signs 1 0x3210)) = box30654_0_gram16_run32 := by decide +kernel

private theorem box30654_0_gram16_run : box30654_0_gram14_right.bind (run row30654Orientation.signs 33 0x321031a9217691a471a4316461a2a14221303120a4b9a2b632b631b5ba85a175a165b1747154b563b4635463b3a975a863a853a8438775a6ba86a586a38673868476) = box30654_0_gram16_run32 :=
  run_from_eq row30654Orientation.signs 32 1 0x321031a9217691a471a4316461a2a14221303120a4b9a2b632b631b5ba85a175a165b1747154b563b4635463b3a975a863a853a8438775a6ba86a586a38673868476 box30654_0_gram16_run0_eq (box30654_0_gram16_run32_eq)

def box30654_0_gram16 : Tree 12 := .close 33 0x321031a9217691a471a4316461a2a14221303120a4b9a2b632b631b5ba85a175a165b1747154b563b4635463b3a975a863a853a8438775a6ba86a586a38673868476
private theorem box30654_0_gram16_checked : box30654_0_gram16.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram14_right = true :=
  Tree.checkToFrom_close_eq box30654_0_gram16_run (by decide +kernel)

def box30654_0_gram14 : Tree 12 := .split 6 0x64b742b7b46264b764a7b276 6 8 (-130644167954360) box30654_0_gram15 box30654_0_gram16
private theorem box30654_0_gram14_checked : box30654_0_gram14.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram8_right = true :=
  Tree.checkToFrom_split_eq box30654_0_gram14_run box30654_0_gram14_left_eq box30654_0_gram14_right_eq box30654_0_gram15_checked box30654_0_gram16_checked

def box30654_0_gram8 : Tree 12 := .split 11 0x96b8986396b8986396b863a8a3b663a8a3b5ba53a586 6 7 (85065168438236) box30654_0_gram9 box30654_0_gram14
private theorem box30654_0_gram8_checked : box30654_0_gram8.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box30654_0_gram8_run box30654_0_gram8_left_eq box30654_0_gram8_right_eq box30654_0_gram9_checked box30654_0_gram14_checked

def box30654_0_gram6 : Tree 12 := .split 1 0x64a7 6 8 (-152404737349042) box30654_0_gram7 box30654_0_gram8
private theorem box30654_0_gram6_checked : box30654_0_gram6.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box30654_0_gram6_run box30654_0_gram6_left_eq box30654_0_gram6_right_eq box30654_0_gram7_checked box30654_0_gram8_checked

def box30654_0_gram2 : Tree 12 := .split 2 0x63b86185 6 7 (61246738316794) box30654_0_gram3 box30654_0_gram6
theorem box30654_0_gram2_checked : box30654_0_gram2.checkToFrom row30654Orientation.signs (fun _ => false) box30654_0_gram1_left = true :=
  Tree.checkToFrom_split_eq box30654_0_gram2_run box30654_0_gram2_left_eq box30654_0_gram2_right_eq box30654_0_gram3_checked box30654_0_gram6_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
