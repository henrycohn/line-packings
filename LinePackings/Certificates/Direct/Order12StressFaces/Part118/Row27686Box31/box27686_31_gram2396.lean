module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box31.Bounds

/-! # Gram checks for row 27686 on coherence interval 31

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_31_gram2396_run : box27686_31_gram2388_right.bind (run row27686Orientation.signs 0 0x0) = box27686_31_gram2388_right :=
  run_from_zero row27686Orientation.signs 0 box27686_31_gram2388_right

private def box27686_31_gram2396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2388_right 0 0 1 7 (-84797596348971) false).map Grid.toRows)
private def box27686_31_gram2396_left : Option (Grid 12) := box27686_31_gram2396_leftRows.map Grid.ofRows
private theorem box27686_31_gram2396_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2388_right 0 0 1 7 (-84797596348971) false = box27686_31_gram2396_left := by decide +kernel

private def box27686_31_gram2396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2388_right 0 0 1 7 (-84797596348971) true).map Grid.toRows)
private def box27686_31_gram2396_right : Option (Grid 12) := box27686_31_gram2396_rightRows.map Grid.ofRows
private theorem box27686_31_gram2396_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2388_right 0 0 1 7 (-84797596348971) true = box27686_31_gram2396_right := by decide +kernel

private def box27686_31_gram2397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2396_left.bind (run row27686Orientation.signs 14 0x974097a3a940984084a787a380a3a073a341403175a1a47143717031))).map Grid.toRows)
private def box27686_31_gram2397_run0 : Option (Grid 12) := box27686_31_gram2397_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2397_run0_eq : (box27686_31_gram2396_left.bind (run row27686Orientation.signs 14 0x974097a3a940984084a787a380a3a073a341403175a1a47143717031)) = box27686_31_gram2397_run0 := by decide +kernel

private theorem box27686_31_gram2397_run : box27686_31_gram2396_left.bind (run row27686Orientation.signs 14 0x974097a3a940984084a787a380a3a073a341403175a1a47143717031) = box27686_31_gram2397_run0 :=
  box27686_31_gram2397_run0_eq

private def box27686_31_gram2397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2397_run0 0 0 3 7 (39811208868844) false).map Grid.toRows)
private def box27686_31_gram2397_left : Option (Grid 12) := box27686_31_gram2397_leftRows.map Grid.ofRows
private theorem box27686_31_gram2397_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2397_run0 0 0 3 7 (39811208868844) false = box27686_31_gram2397_left := by decide +kernel

private def box27686_31_gram2397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2397_run0 0 0 3 7 (39811208868844) true).map Grid.toRows)
private def box27686_31_gram2397_right : Option (Grid 12) := box27686_31_gram2397_rightRows.map Grid.ofRows
private theorem box27686_31_gram2397_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2397_run0 0 0 3 7 (39811208868844) true = box27686_31_gram2397_right := by decide +kernel

private def box27686_31_gram2398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2397_left.bind (run row27686Orientation.signs 29 0x8793b193a9409740907397409140b398819397839873907332a0974097a387a3a983a07390736372a34140313270849398739143537143717031))).map Grid.toRows)
private def box27686_31_gram2398_run0 : Option (Grid 12) := box27686_31_gram2398_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2398_run0_eq : (box27686_31_gram2397_left.bind (run row27686Orientation.signs 29 0x8793b193a9409740907397409140b398819397839873907332a0974097a387a3a983a07390736372a34140313270849398739143537143717031)) = box27686_31_gram2398_run0 := by decide +kernel

private theorem box27686_31_gram2398_run : box27686_31_gram2397_left.bind (run row27686Orientation.signs 29 0x8793b193a9409740907397409140b398819397839873907332a0974097a387a3a983a07390736372a34140313270849398739143537143717031) = box27686_31_gram2398_run0 :=
  box27686_31_gram2398_run0_eq

private def box27686_31_gram2398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2398_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2398_left : Option (Grid 12) := box27686_31_gram2398_leftRows.map Grid.ofRows
private theorem box27686_31_gram2398_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2398_run0 0 0 1 10 (136869301531349) false = box27686_31_gram2398_left := by decide +kernel

private def box27686_31_gram2398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2398_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2398_right : Option (Grid 12) := box27686_31_gram2398_rightRows.map Grid.ofRows
private theorem box27686_31_gram2398_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2398_run0 0 0 1 10 (136869301531349) true = box27686_31_gram2398_right := by decide +kernel

private def box27686_31_gram2399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2398_left.bind (run row27686Orientation.signs 32 0xb182b1626152b281b26182b9b2a8b19852b661a5b265b184917498a397a3b2a392a38193a9839873b573a2738273527391732173a6536352ba81b78184715371a34192a032a0a9409740b398b198b794917498a397a387a390a38193a98398735273a07375a1a471a341))).map Grid.toRows)
private def box27686_31_gram2399_run0 : Option (Grid 12) := box27686_31_gram2399_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2399_run0_eq : (box27686_31_gram2398_left.bind (run row27686Orientation.signs 32 0xb182b1626152b281b26182b9b2a8b19852b661a5b265b184917498a397a3b2a392a38193a9839873b573a2738273527391732173a6536352ba81b78184715371a34192a032a0a9409740b398b198b794917498a397a387a390a38193a98398735273a07375a1a471a341)) = box27686_31_gram2399_run0 := by decide +kernel

private def box27686_31_gram2399_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2399_run0.bind (run row27686Orientation.signs 21 0xb182b1626152b281b26182b9b2a8b19852b661a5b265b184917498a397a3b2a392a38193a9839873b573))).map Grid.toRows)
private def box27686_31_gram2399_run32 : Option (Grid 12) := box27686_31_gram2399_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2399_run32_eq : (box27686_31_gram2399_run0.bind (run row27686Orientation.signs 21 0xb182b1626152b281b26182b9b2a8b19852b661a5b265b184917498a397a3b2a392a38193a9839873b573)) = box27686_31_gram2399_run32 := by decide +kernel

private theorem box27686_31_gram2399_run : box27686_31_gram2398_left.bind (run row27686Orientation.signs 53 0xb182b1626152b281b26182b9b2a8b19852b661a5b265b184917498a397a3b2a392a38193a9839873b573a2738273527391732173a6536352ba81b78184715371a34192a032a0a9409740b398b198b794917498a397a387a390a38193a98398735273a07375a1a471a341) = box27686_31_gram2399_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xb182b1626152b281b26182b9b2a8b19852b661a5b265b184917498a397a3b2a392a38193a9839873b573a2738273527391732173a6536352ba81b78184715371a34192a032a0a9409740b398b198b794917498a397a387a390a38193a98398735273a07375a1a471a341 box27686_31_gram2399_run0_eq (box27686_31_gram2399_run32_eq)

def box27686_31_gram2399 : Tree 12 := .close 53 0xb182b1626152b281b26182b9b2a8b19852b661a5b265b184917498a397a3b2a392a38193a9839873b573a2738273527391732173a6536352ba81b78184715371a34192a032a0a9409740b398b198b794917498a397a387a390a38193a98398735273a07375a1a471a341
private theorem box27686_31_gram2399_checked : box27686_31_gram2399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2398_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2399_run (by decide +kernel)

private def box27686_31_gram2400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2398_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b7a8b2a8b39852b6b26598a3b2a3b573a27382735273ba81b7815371a34132a0a940b398b198b79498a397a387a3a983a07375a1a471a341))).map Grid.toRows)
private def box27686_31_gram2400_run0 : Option (Grid 12) := box27686_31_gram2400_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2400_run0_eq : (box27686_31_gram2398_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b7a8b2a8b39852b6b26598a3b2a3b573a27382735273ba81b7815371a34132a0a940b398b198b79498a397a387a3a983a07375a1a471a341)) = box27686_31_gram2400_run0 := by decide +kernel

private def box27686_31_gram2400_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2400_run0.bind (run row27686Orientation.signs 2 0xb265b573))).map Grid.toRows)
private def box27686_31_gram2400_run32 : Option (Grid 12) := box27686_31_gram2400_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2400_run32_eq : (box27686_31_gram2400_run0.bind (run row27686Orientation.signs 2 0xb265b573)) = box27686_31_gram2400_run32 := by decide +kernel

private theorem box27686_31_gram2400_run : box27686_31_gram2398_right.bind (run row27686Orientation.signs 34 0xb265b573b273b753b562b732b7a8b2a8b39852b6b26598a3b2a3b573a27382735273ba81b7815371a34132a0a940b398b198b79498a397a387a3a983a07375a1a471a341) = box27686_31_gram2400_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xb265b573b273b753b562b732b7a8b2a8b39852b6b26598a3b2a3b573a27382735273ba81b7815371a34132a0a940b398b198b79498a397a387a3a983a07375a1a471a341 box27686_31_gram2400_run0_eq (box27686_31_gram2400_run32_eq)

def box27686_31_gram2400 : Tree 12 := .close 34 0xb265b573b273b753b562b732b7a8b2a8b39852b6b26598a3b2a3b573a27382735273ba81b7815371a34132a0a940b398b198b79498a397a387a3a983a07375a1a471a341
private theorem box27686_31_gram2400_checked : box27686_31_gram2400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2398_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2400_run (by decide +kernel)

def box27686_31_gram2398 : Tree 12 := .split 29 0x8793b193a9409740907397409140b398819397839873907332a0974097a387a3a983a07390736372a34140313270849398739143537143717031 1 10 (136869301531349) box27686_31_gram2399 box27686_31_gram2400
private theorem box27686_31_gram2398_checked : box27686_31_gram2398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2397_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2398_run box27686_31_gram2398_left_eq box27686_31_gram2398_right_eq box27686_31_gram2399_checked box27686_31_gram2400_checked

private def box27686_31_gram2401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2397_right.bind (run row27686Orientation.signs 32 0xb183a940907397409140b3988793819397839873907332a09740914097a387a3a9832173a07390736372a34140313270974084939783987391436371537143717031))).map Grid.toRows)
private def box27686_31_gram2401_run0 : Option (Grid 12) := box27686_31_gram2401_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2401_run0_eq : (box27686_31_gram2397_right.bind (run row27686Orientation.signs 32 0xb183a940907397409140b3988793819397839873907332a09740914097a387a3a9832173a07390736372a34140313270974084939783987391436371537143717031)) = box27686_31_gram2401_run0 := by decide +kernel

private def box27686_31_gram2401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2401_run0.bind (run row27686Orientation.signs 1 0xb183))).map Grid.toRows)
private def box27686_31_gram2401_run32 : Option (Grid 12) := box27686_31_gram2401_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2401_run32_eq : (box27686_31_gram2401_run0.bind (run row27686Orientation.signs 1 0xb183)) = box27686_31_gram2401_run32 := by decide +kernel

private theorem box27686_31_gram2401_run : box27686_31_gram2397_right.bind (run row27686Orientation.signs 33 0xb183a940907397409140b3988793819397839873907332a09740914097a387a3a9832173a07390736372a34140313270974084939783987391436371537143717031) = box27686_31_gram2401_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb183a940907397409140b3988793819397839873907332a09740914097a387a3a9832173a07390736372a34140313270974084939783987391436371537143717031 box27686_31_gram2401_run0_eq (box27686_31_gram2401_run32_eq)

private def box27686_31_gram2401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2401_run32 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2401_left : Option (Grid 12) := box27686_31_gram2401_leftRows.map Grid.ofRows
private theorem box27686_31_gram2401_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2401_run32 0 0 1 10 (136869301531349) false = box27686_31_gram2401_left := by decide +kernel

private def box27686_31_gram2401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2401_run32 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2401_right : Option (Grid 12) := box27686_31_gram2401_rightRows.map Grid.ofRows
private theorem box27686_31_gram2401_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2401_run32 0 0 1 10 (136869301531349) true = box27686_31_gram2401_right := by decide +kernel

private def box27686_31_gram2402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2401_left.bind (run row27686Orientation.signs 32 0xb182b1626152b281b261826186b9b19852b661a5b265b184917498a397a396a3b2a38193a9839873b573a273827352739173a6536352ba81b78184715371a34132a0a9409740b398b198a675b794917498a397a387a390a38193a9835273a07375a1a471a341))).map Grid.toRows)
private def box27686_31_gram2402_run0 : Option (Grid 12) := box27686_31_gram2402_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2402_run0_eq : (box27686_31_gram2401_left.bind (run row27686Orientation.signs 32 0xb182b1626152b281b261826186b9b19852b661a5b265b184917498a397a396a3b2a38193a9839873b573a273827352739173a6536352ba81b78184715371a34132a0a9409740b398b198a675b794917498a397a387a390a38193a9835273a07375a1a471a341)) = box27686_31_gram2402_run0 := by decide +kernel

private def box27686_31_gram2402_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2402_run0.bind (run row27686Orientation.signs 19 0xb182b1626152b281b261826186b9b19852b661a5b265b184917498a397a396a3b2a38193a983))).map Grid.toRows)
private def box27686_31_gram2402_run32 : Option (Grid 12) := box27686_31_gram2402_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2402_run32_eq : (box27686_31_gram2402_run0.bind (run row27686Orientation.signs 19 0xb182b1626152b281b261826186b9b19852b661a5b265b184917498a397a396a3b2a38193a983)) = box27686_31_gram2402_run32 := by decide +kernel

private theorem box27686_31_gram2402_run : box27686_31_gram2401_left.bind (run row27686Orientation.signs 51 0xb182b1626152b281b261826186b9b19852b661a5b265b184917498a397a396a3b2a38193a9839873b573a273827352739173a6536352ba81b78184715371a34132a0a9409740b398b198a675b794917498a397a387a390a38193a9835273a07375a1a471a341) = box27686_31_gram2402_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xb182b1626152b281b261826186b9b19852b661a5b265b184917498a397a396a3b2a38193a9839873b573a273827352739173a6536352ba81b78184715371a34132a0a9409740b398b198a675b794917498a397a387a390a38193a9835273a07375a1a471a341 box27686_31_gram2402_run0_eq (box27686_31_gram2402_run32_eq)

def box27686_31_gram2402 : Tree 12 := .close 51 0xb182b1626152b281b261826186b9b19852b661a5b265b184917498a397a396a3b2a38193a9839873b573a273827352739173a6536352ba81b78184715371a34132a0a9409740b398b198a675b794917498a397a387a390a38193a9835273a07375a1a471a341
private theorem box27686_31_gram2402_checked : box27686_31_gram2402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2401_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2402_run (by decide +kernel)

private def box27686_31_gram2403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2401_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b7a8b2a8b39852b6b26598a387a3b2a3b573a2738273ba81b781a34132a0a940b7a8b398b19898a387a390a3ba835273a07375a1a471a341))).map Grid.toRows)
private def box27686_31_gram2403_run0 : Option (Grid 12) := box27686_31_gram2403_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2403_run0_eq : (box27686_31_gram2401_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b7a8b2a8b39852b6b26598a387a3b2a3b573a2738273ba81b781a34132a0a940b7a8b398b19898a387a390a3ba835273a07375a1a471a341)) = box27686_31_gram2403_run0 := by decide +kernel

private def box27686_31_gram2403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2403_run0.bind (run row27686Orientation.signs 2 0xb265b573))).map Grid.toRows)
private def box27686_31_gram2403_run32 : Option (Grid 12) := box27686_31_gram2403_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2403_run32_eq : (box27686_31_gram2403_run0.bind (run row27686Orientation.signs 2 0xb265b573)) = box27686_31_gram2403_run32 := by decide +kernel

private theorem box27686_31_gram2403_run : box27686_31_gram2401_right.bind (run row27686Orientation.signs 34 0xb265b573b273b753b562b732b7a8b2a8b39852b6b26598a387a3b2a3b573a2738273ba81b781a34132a0a940b7a8b398b19898a387a390a3ba835273a07375a1a471a341) = box27686_31_gram2403_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xb265b573b273b753b562b732b7a8b2a8b39852b6b26598a387a3b2a3b573a2738273ba81b781a34132a0a940b7a8b398b19898a387a390a3ba835273a07375a1a471a341 box27686_31_gram2403_run0_eq (box27686_31_gram2403_run32_eq)

def box27686_31_gram2403 : Tree 12 := .close 34 0xb265b573b273b753b562b732b7a8b2a8b39852b6b26598a387a3b2a3b573a2738273ba81b781a34132a0a940b7a8b398b19898a387a390a3ba835273a07375a1a471a341
private theorem box27686_31_gram2403_checked : box27686_31_gram2403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2401_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2403_run (by decide +kernel)

def box27686_31_gram2401 : Tree 12 := .split 33 0xb183a940907397409140b3988793819397839873907332a09740914097a387a3a9832173a07390736372a34140313270974084939783987391436371537143717031 1 10 (136869301531349) box27686_31_gram2402 box27686_31_gram2403
private theorem box27686_31_gram2401_checked : box27686_31_gram2401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2397_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2401_run box27686_31_gram2401_left_eq box27686_31_gram2401_right_eq box27686_31_gram2402_checked box27686_31_gram2403_checked

def box27686_31_gram2397 : Tree 12 := .split 14 0x974097a3a940984084a787a380a3a073a341403175a1a47143717031 3 7 (39811208868844) box27686_31_gram2398 box27686_31_gram2401
private theorem box27686_31_gram2397_checked : box27686_31_gram2397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2396_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2397_run box27686_31_gram2397_left_eq box27686_31_gram2397_right_eq box27686_31_gram2398_checked box27686_31_gram2401_checked

private def box27686_31_gram2404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2396_right.bind (run row27686Orientation.signs 4 0x87a375a1a471a371))).map Grid.toRows)
private def box27686_31_gram2404_run0 : Option (Grid 12) := box27686_31_gram2404_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2404_run0_eq : (box27686_31_gram2396_right.bind (run row27686Orientation.signs 4 0x87a375a1a471a371)) = box27686_31_gram2404_run0 := by decide +kernel

private theorem box27686_31_gram2404_run : box27686_31_gram2396_right.bind (run row27686Orientation.signs 4 0x87a375a1a471a371) = box27686_31_gram2404_run0 :=
  box27686_31_gram2404_run0_eq

private def box27686_31_gram2404_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2404_run0 0 0 3 7 (39811208868844) false).map Grid.toRows)
private def box27686_31_gram2404_left : Option (Grid 12) := box27686_31_gram2404_leftRows.map Grid.ofRows
private theorem box27686_31_gram2404_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2404_run0 0 0 3 7 (39811208868844) false = box27686_31_gram2404_left := by decide +kernel

private def box27686_31_gram2404_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2404_run0 0 0 3 7 (39811208868844) true).map Grid.toRows)
private def box27686_31_gram2404_right : Option (Grid 12) := box27686_31_gram2404_rightRows.map Grid.ofRows
private theorem box27686_31_gram2404_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2404_run0 0 0 3 7 (39811208868844) true = box27686_31_gram2404_right := by decide +kernel

private def box27686_31_gram2405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2404_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a576a2a62161a5a62161a5a62161a5a62161a5a62161a5a65363529731a940a27352732173a0736372a341403132709143a371537143717031))).map Grid.toRows)
private def box27686_31_gram2405_run0 : Option (Grid 12) := box27686_31_gram2405_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2405_run0_eq : (box27686_31_gram2404_left.bind (run row27686Orientation.signs 32 0x61a5a62161a5a62161a576a2a62161a5a62161a5a62161a5a62161a5a62161a5a65363529731a940a27352732173a0736372a341403132709143a371537143717031)) = box27686_31_gram2405_run0 := by decide +kernel

private def box27686_31_gram2405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2405_run0.bind (run row27686Orientation.signs 1 0x61a5))).map Grid.toRows)
private def box27686_31_gram2405_run32 : Option (Grid 12) := box27686_31_gram2405_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2405_run32_eq : (box27686_31_gram2405_run0.bind (run row27686Orientation.signs 1 0x61a5)) = box27686_31_gram2405_run32 := by decide +kernel

private theorem box27686_31_gram2405_run : box27686_31_gram2404_left.bind (run row27686Orientation.signs 33 0x61a5a62161a5a62161a576a2a62161a5a62161a5a62161a5a62161a5a62161a5a65363529731a940a27352732173a0736372a341403132709143a371537143717031) = box27686_31_gram2405_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x61a5a62161a5a62161a576a2a62161a5a62161a5a62161a5a62161a5a62161a5a65363529731a940a27352732173a0736372a341403132709143a371537143717031 box27686_31_gram2405_run0_eq (box27686_31_gram2405_run32_eq)

private def box27686_31_gram2405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2405_run32 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2405_left : Option (Grid 12) := box27686_31_gram2405_leftRows.map Grid.ofRows
private theorem box27686_31_gram2405_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2405_run32 0 0 1 10 (136869301531349) false = box27686_31_gram2405_left := by decide +kernel

private def box27686_31_gram2405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2405_run32 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2405_right : Option (Grid 12) := box27686_31_gram2405_rightRows.map Grid.ofRows
private theorem box27686_31_gram2405_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2405_run32 0 0 1 10 (136869301531349) true = box27686_31_gram2405_right := by decide +kernel

private def box27686_31_gram2406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2405_left.bind (run row27686Orientation.signs 31 0x98b698739671862176219740914086b961a587a390a38193a983978398738273a0739671a341a6219840974084a761a587a390a380a3a471a371a6217621))).map Grid.toRows)
private def box27686_31_gram2406_run0 : Option (Grid 12) := box27686_31_gram2406_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2406_run0_eq : (box27686_31_gram2405_left.bind (run row27686Orientation.signs 31 0x98b698739671862176219740914086b961a587a390a38193a983978398738273a0739671a341a6219840974084a761a587a390a380a3a471a371a6217621)) = box27686_31_gram2406_run0 := by decide +kernel

private theorem box27686_31_gram2406_run : box27686_31_gram2405_left.bind (run row27686Orientation.signs 31 0x98b698739671862176219740914086b961a587a390a38193a983978398738273a0739671a341a6219840974084a761a587a390a380a3a471a371a6217621) = box27686_31_gram2406_run0 :=
  box27686_31_gram2406_run0_eq

def box27686_31_gram2406 : Tree 12 := .close 31 0x98b698739671862176219740914086b961a587a390a38193a983978398738273a0739671a341a6219840974084a761a587a390a380a3a471a371a6217621
private theorem box27686_31_gram2406_checked : box27686_31_gram2406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2405_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2406_run (by decide +kernel)

private def box27686_31_gram2407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2405_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6987396718621762163219740914086b961a587a390a38193a98398738273a07391439671a3414031a6217621a94098409740914084a743a761a587a390a380a3a27382a1a471a341a621))).map Grid.toRows)
private def box27686_31_gram2407_run0 : Option (Grid 12) := box27686_31_gram2407_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2407_run0_eq : (box27686_31_gram2405_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b6987396718621762163219740914086b961a587a390a38193a98398738273a07391439671a3414031a6217621a94098409740914084a743a761a587a390a380a3a27382a1a471a341a621)) = box27686_31_gram2407_run0 := by decide +kernel

private def box27686_31_gram2407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2407_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b698739671862176216321))).map Grid.toRows)
private def box27686_31_gram2407_run32 : Option (Grid 12) := box27686_31_gram2407_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2407_run32_eq : (box27686_31_gram2407_run0.bind (run row27686Orientation.signs 9 0x63b996b8b39898b698739671862176216321)) = box27686_31_gram2407_run32 := by decide +kernel

private theorem box27686_31_gram2407_run : box27686_31_gram2405_right.bind (run row27686Orientation.signs 41 0x63b996b8b39898b6987396718621762163219740914086b961a587a390a38193a98398738273a07391439671a3414031a6217621a94098409740914084a743a761a587a390a380a3a27382a1a471a341a621) = box27686_31_gram2407_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63b996b8b39898b6987396718621762163219740914086b961a587a390a38193a98398738273a07391439671a3414031a6217621a94098409740914084a743a761a587a390a380a3a27382a1a471a341a621 box27686_31_gram2407_run0_eq (box27686_31_gram2407_run32_eq)

def box27686_31_gram2407 : Tree 12 := .close 41 0x63b996b8b39898b6987396718621762163219740914086b961a587a390a38193a98398738273a07391439671a3414031a6217621a94098409740914084a743a761a587a390a380a3a27382a1a471a341a621
private theorem box27686_31_gram2407_checked : box27686_31_gram2407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2405_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2407_run (by decide +kernel)

def box27686_31_gram2405 : Tree 12 := .split 33 0x61a5a62161a5a62161a576a2a62161a5a62161a5a62161a5a62161a5a62161a5a65363529731a940a27352732173a0736372a341403132709143a371537143717031 1 10 (136869301531349) box27686_31_gram2406 box27686_31_gram2407
private theorem box27686_31_gram2405_checked : box27686_31_gram2405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2404_left = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2405_run box27686_31_gram2405_left_eq box27686_31_gram2405_right_eq box27686_31_gram2406_checked box27686_31_gram2407_checked

private def box27686_31_gram2408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2404_right.bind (run row27686Orientation.signs 20 0x98408493217380739043637240313270a940984084a787a3a07380739143a3716371537143717031))).map Grid.toRows)
private def box27686_31_gram2408_run0 : Option (Grid 12) := box27686_31_gram2408_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2408_run0_eq : (box27686_31_gram2404_right.bind (run row27686Orientation.signs 20 0x98408493217380739043637240313270a940984084a787a3a07380739143a3716371537143717031)) = box27686_31_gram2408_run0 := by decide +kernel

private theorem box27686_31_gram2408_run : box27686_31_gram2404_right.bind (run row27686Orientation.signs 20 0x98408493217380739043637240313270a940984084a787a3a07380739143a3716371537143717031) = box27686_31_gram2408_run0 :=
  box27686_31_gram2408_run0_eq

private def box27686_31_gram2408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2408_run0 0 0 1 10 (136869301531349) false).map Grid.toRows)
private def box27686_31_gram2408_left : Option (Grid 12) := box27686_31_gram2408_leftRows.map Grid.ofRows
private theorem box27686_31_gram2408_left_eq : splitChild? row27686Orientation.signs box27686_31_gram2408_run0 0 0 1 10 (136869301531349) false = box27686_31_gram2408_left := by decide +kernel

private def box27686_31_gram2408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_31_gram2408_run0 0 0 1 10 (136869301531349) true).map Grid.toRows)
private def box27686_31_gram2408_right : Option (Grid 12) := box27686_31_gram2408_rightRows.map Grid.ofRows
private theorem box27686_31_gram2408_right_eq : splitChild? row27686Orientation.signs box27686_31_gram2408_run0 0 0 1 10 (136869301531349) true = box27686_31_gram2408_right := by decide +kernel

private def box27686_31_gram2409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2408_left.bind (run row27686Orientation.signs 32 0x8162826186b996b861a598a396a3819382736352a621862132a0a940914086b961a598a387a396a390a38193a9839873a27382735273a073a65363525371a341a94097409140a67597a387a3527375a182a1a471a371))).map Grid.toRows)
private def box27686_31_gram2409_run0 : Option (Grid 12) := box27686_31_gram2409_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2409_run0_eq : (box27686_31_gram2408_left.bind (run row27686Orientation.signs 32 0x8162826186b996b861a598a396a3819382736352a621862132a0a940914086b961a598a387a396a390a38193a9839873a27382735273a073a65363525371a341a94097409140a67597a387a3527375a182a1a471a371)) = box27686_31_gram2409_run0 := by decide +kernel

private def box27686_31_gram2409_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2409_run0.bind (run row27686Orientation.signs 11 0x8162826186b996b861a598a396a3819382736352a621))).map Grid.toRows)
private def box27686_31_gram2409_run32 : Option (Grid 12) := box27686_31_gram2409_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2409_run32_eq : (box27686_31_gram2409_run0.bind (run row27686Orientation.signs 11 0x8162826186b996b861a598a396a3819382736352a621)) = box27686_31_gram2409_run32 := by decide +kernel

private theorem box27686_31_gram2409_run : box27686_31_gram2408_left.bind (run row27686Orientation.signs 43 0x8162826186b996b861a598a396a3819382736352a621862132a0a940914086b961a598a387a396a390a38193a9839873a27382735273a073a65363525371a341a94097409140a67597a387a3527375a182a1a471a371) = box27686_31_gram2409_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x8162826186b996b861a598a396a3819382736352a621862132a0a940914086b961a598a387a396a390a38193a9839873a27382735273a073a65363525371a341a94097409140a67597a387a3527375a182a1a471a371 box27686_31_gram2409_run0_eq (box27686_31_gram2409_run32_eq)

def box27686_31_gram2409 : Tree 12 := .close 43 0x8162826186b996b861a598a396a3819382736352a621862132a0a940914086b961a598a387a396a390a38193a9839873a27382735273a073a65363525371a341a94097409140a67597a387a3527375a182a1a471a371
private theorem box27686_31_gram2409_checked : box27686_31_gram2409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2408_left = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2409_run (by decide +kernel)

private def box27686_31_gram2410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2408_right.bind (run row27686Orientation.signs 32 0x409898b680739671847186217621974086b996b861a596a381939783987382734031a62186219740914086b943a761a587a396a390a38193a9839873a2738273a6537653914363525371a3414031a9409740914043a7a67597a387a35273a07375a182a1a471a341))).map Grid.toRows)
private def box27686_31_gram2410_run0 : Option (Grid 12) := box27686_31_gram2410_run0Rows.map Grid.ofRows
private theorem box27686_31_gram2410_run0_eq : (box27686_31_gram2408_right.bind (run row27686Orientation.signs 32 0x409898b680739671847186217621974086b996b861a596a381939783987382734031a62186219740914086b943a761a587a396a390a38193a9839873a2738273a6537653914363525371a3414031a9409740914043a7a67597a387a35273a07375a182a1a471a341)) = box27686_31_gram2410_run0 := by decide +kernel

private def box27686_31_gram2410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_31_gram2410_run0.bind (run row27686Orientation.signs 20 0x409898b680739671847186217621974086b996b861a596a381939783987382734031a62186219740))).map Grid.toRows)
private def box27686_31_gram2410_run32 : Option (Grid 12) := box27686_31_gram2410_run32Rows.map Grid.ofRows
private theorem box27686_31_gram2410_run32_eq : (box27686_31_gram2410_run0.bind (run row27686Orientation.signs 20 0x409898b680739671847186217621974086b996b861a596a381939783987382734031a62186219740)) = box27686_31_gram2410_run32 := by decide +kernel

private theorem box27686_31_gram2410_run : box27686_31_gram2408_right.bind (run row27686Orientation.signs 52 0x409898b680739671847186217621974086b996b861a596a381939783987382734031a62186219740914086b943a761a587a396a390a38193a9839873a2738273a6537653914363525371a3414031a9409740914043a7a67597a387a35273a07375a182a1a471a341) = box27686_31_gram2410_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x409898b680739671847186217621974086b996b861a596a381939783987382734031a62186219740914086b943a761a587a396a390a38193a9839873a2738273a6537653914363525371a3414031a9409740914043a7a67597a387a35273a07375a182a1a471a341 box27686_31_gram2410_run0_eq (box27686_31_gram2410_run32_eq)

def box27686_31_gram2410 : Tree 12 := .close 52 0x409898b680739671847186217621974086b996b861a596a381939783987382734031a62186219740914086b943a761a587a396a390a38193a9839873a2738273a6537653914363525371a3414031a9409740914043a7a67597a387a35273a07375a182a1a471a341
private theorem box27686_31_gram2410_checked : box27686_31_gram2410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2408_right = true :=
  Tree.checkToFrom_close_eq box27686_31_gram2410_run (by decide +kernel)

def box27686_31_gram2408 : Tree 12 := .split 20 0x98408493217380739043637240313270a940984084a787a3a07380739143a3716371537143717031 1 10 (136869301531349) box27686_31_gram2409 box27686_31_gram2410
private theorem box27686_31_gram2408_checked : box27686_31_gram2408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2404_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2408_run box27686_31_gram2408_left_eq box27686_31_gram2408_right_eq box27686_31_gram2409_checked box27686_31_gram2410_checked

def box27686_31_gram2404 : Tree 12 := .split 4 0x87a375a1a471a371 3 7 (39811208868844) box27686_31_gram2405 box27686_31_gram2408
private theorem box27686_31_gram2404_checked : box27686_31_gram2404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2396_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2404_run box27686_31_gram2404_left_eq box27686_31_gram2404_right_eq box27686_31_gram2405_checked box27686_31_gram2408_checked

def box27686_31_gram2396 : Tree 12 := .split 0 0x0 1 7 (-84797596348971) box27686_31_gram2397 box27686_31_gram2404
theorem box27686_31_gram2396_checked : box27686_31_gram2396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_31_gram2388_right = true :=
  Tree.checkToFrom_split_eq box27686_31_gram2396_run box27686_31_gram2396_left_eq box27686_31_gram2396_right_eq box27686_31_gram2397_checked box27686_31_gram2404_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
