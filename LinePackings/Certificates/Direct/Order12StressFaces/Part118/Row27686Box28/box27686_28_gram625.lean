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
private theorem box27686_28_gram625_run : box27686_28_gram624_left.bind (run row27686Orientation.signs 0 0x0) = box27686_28_gram624_left :=
  run_from_zero row27686Orientation.signs 0 box27686_28_gram624_left

private def box27686_28_gram625_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram624_left 0 0 1 7 (-107688636678230) false).map Grid.toRows)
private def box27686_28_gram625_left : Option (Grid 12) := box27686_28_gram625_leftRows.map Grid.ofRows
private theorem box27686_28_gram625_left_eq : splitChild? row27686Orientation.signs box27686_28_gram624_left 0 0 1 7 (-107688636678230) false = box27686_28_gram625_left := by decide +kernel

private def box27686_28_gram625_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram624_left 0 0 1 7 (-107688636678230) true).map Grid.toRows)
private def box27686_28_gram625_right : Option (Grid 12) := box27686_28_gram625_rightRows.map Grid.ofRows
private theorem box27686_28_gram625_right_eq : splitChild? row27686Orientation.signs box27686_28_gram624_left 0 0 1 7 (-107688636678230) true = box27686_28_gram625_right := by decide +kernel

private def box27686_28_gram626_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram625_left.bind (run row27686Orientation.signs 14 0x849380739871847184314031974087a3a073a471a371437197417031))).map Grid.toRows)
private def box27686_28_gram626_run0 : Option (Grid 12) := box27686_28_gram626_run0Rows.map Grid.ofRows
private theorem box27686_28_gram626_run0_eq : (box27686_28_gram625_left.bind (run row27686Orientation.signs 14 0x849380739871847184314031974087a3a073a471a371437197417031)) = box27686_28_gram626_run0 := by decide +kernel

private theorem box27686_28_gram626_run : box27686_28_gram625_left.bind (run row27686Orientation.signs 14 0x849380739871847184314031974087a3a073a471a371437197417031) = box27686_28_gram626_run0 :=
  box27686_28_gram626_run0_eq

private def box27686_28_gram626_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram626_run0 0 0 1 10 (129970111187522) false).map Grid.toRows)
private def box27686_28_gram626_left : Option (Grid 12) := box27686_28_gram626_leftRows.map Grid.ofRows
private theorem box27686_28_gram626_left_eq : splitChild? row27686Orientation.signs box27686_28_gram626_run0 0 0 1 10 (129970111187522) false = box27686_28_gram626_left := by decide +kernel

private def box27686_28_gram626_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram626_run0 0 0 1 10 (129970111187522) true).map Grid.toRows)
private def box27686_28_gram626_right : Option (Grid 12) := box27686_28_gram626_rightRows.map Grid.ofRows
private theorem box27686_28_gram626_right_eq : splitChild? row27686Orientation.signs box27686_28_gram626_run0 0 0 1 10 (129970111187522) true = box27686_28_gram626_right := by decide +kernel

private def box27686_28_gram627_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram626_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9b7a887a38793a983b5735273ba81b781a341a4903270a9409740b198b794a094917497a390a3b193a983a341a490b39890a38793a98398735371a341a041a9409840974087a375a1a471a371a041))).map Grid.toRows)
private def box27686_28_gram627_run0 : Option (Grid 12) := box27686_28_gram627_run0Rows.map Grid.ofRows
private theorem box27686_28_gram627_run0_eq : (box27686_28_gram626_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b3a9b7a887a38793a983b5735273ba81b781a341a4903270a9409740b198b794a094917497a390a3b193a983a341a490b39890a38793a98398735371a341a041a9409840974087a375a1a471a371a041)) = box27686_28_gram627_run0 := by decide +kernel

private def box27686_28_gram627_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram627_run0.bind (run row27686Orientation.signs 13 0x52b6b265b573b273b753b3a9b7a887a38793a983b5735273ba81))).map Grid.toRows)
private def box27686_28_gram627_run32 : Option (Grid 12) := box27686_28_gram627_run32Rows.map Grid.ofRows
private theorem box27686_28_gram627_run32_eq : (box27686_28_gram627_run0.bind (run row27686Orientation.signs 13 0x52b6b265b573b273b753b3a9b7a887a38793a983b5735273ba81)) = box27686_28_gram627_run32 := by decide +kernel

private theorem box27686_28_gram627_run : box27686_28_gram626_left.bind (run row27686Orientation.signs 45 0x52b6b265b573b273b753b3a9b7a887a38793a983b5735273ba81b781a341a4903270a9409740b198b794a094917497a390a3b193a983a341a490b39890a38793a98398735371a341a041a9409840974087a375a1a471a371a041) = box27686_28_gram627_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x52b6b265b573b273b753b3a9b7a887a38793a983b5735273ba81b781a341a4903270a9409740b198b794a094917497a390a3b193a983a341a490b39890a38793a98398735371a341a041a9409840974087a375a1a471a371a041 box27686_28_gram627_run0_eq (box27686_28_gram627_run32_eq)

def box27686_28_gram627 : Tree 12 := .close 45 0x52b6b265b573b273b753b3a9b7a887a38793a983b5735273ba81b781a341a4903270a9409740b198b794a094917497a390a3b193a983a341a490b39890a38793a98398735371a341a041a9409840974087a375a1a471a371a041
private theorem box27686_28_gram627_checked : box27686_28_gram627.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram626_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram627_run (by decide +kernel)

private def box27686_28_gram628_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram626_right.bind (run row27686Orientation.signs 13 0x974097a387a38793a983a341a041a940984080a375a1a471a041))).map Grid.toRows)
private def box27686_28_gram628_run0 : Option (Grid 12) := box27686_28_gram628_run0Rows.map Grid.ofRows
private theorem box27686_28_gram628_run0_eq : (box27686_28_gram626_right.bind (run row27686Orientation.signs 13 0x974097a387a38793a983a341a041a940984080a375a1a471a041)) = box27686_28_gram628_run0 := by decide +kernel

private theorem box27686_28_gram628_run : box27686_28_gram626_right.bind (run row27686Orientation.signs 13 0x974097a387a38793a983a341a041a940984080a375a1a471a041) = box27686_28_gram628_run0 :=
  box27686_28_gram628_run0_eq

private def box27686_28_gram628_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram628_run0 0 0 3 7 (-20210692644388) false).map Grid.toRows)
private def box27686_28_gram628_left : Option (Grid 12) := box27686_28_gram628_leftRows.map Grid.ofRows
private theorem box27686_28_gram628_left_eq : splitChild? row27686Orientation.signs box27686_28_gram628_run0 0 0 3 7 (-20210692644388) false = box27686_28_gram628_left := by decide +kernel

private def box27686_28_gram628_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram628_run0 0 0 3 7 (-20210692644388) true).map Grid.toRows)
private def box27686_28_gram628_right : Option (Grid 12) := box27686_28_gram628_rightRows.map Grid.ofRows
private theorem box27686_28_gram628_right_eq : splitChild? row27686Orientation.signs box27686_28_gram628_run0 0 0 3 7 (-20210692644388) true = box27686_28_gram628_right := by decide +kernel

private def box27686_28_gram629_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram628_left.bind (run row27686Orientation.signs 32 0xb753b791b3a9a9b8a3b8b7a8ba98b1a5b375b573b173ba32b732a9409140b26590a3b573b3a9a9b8b7a8ba81b781a9409740b398b1988793b19390839873a2735273917381738073a051a0415031403132709740b39887a390a3879398735073a371537143717031))).map Grid.toRows)
private def box27686_28_gram629_run0 : Option (Grid 12) := box27686_28_gram629_run0Rows.map Grid.ofRows
private theorem box27686_28_gram629_run0_eq : (box27686_28_gram628_left.bind (run row27686Orientation.signs 32 0xb753b791b3a9a9b8a3b8b7a8ba98b1a5b375b573b173ba32b732a9409140b26590a3b573b3a9a9b8b7a8ba81b781a9409740b398b1988793b19390839873a2735273917381738073a051a0415031403132709740b39887a390a3879398735073a371537143717031)) = box27686_28_gram629_run0 := by decide +kernel

private def box27686_28_gram629_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram629_run0.bind (run row27686Orientation.signs 20 0xb753b791b3a9a9b8a3b8b7a8ba98b1a5b375b573b173ba32b732a9409140b26590a3b573b3a9a9b8))).map Grid.toRows)
private def box27686_28_gram629_run32 : Option (Grid 12) := box27686_28_gram629_run32Rows.map Grid.ofRows
private theorem box27686_28_gram629_run32_eq : (box27686_28_gram629_run0.bind (run row27686Orientation.signs 20 0xb753b791b3a9a9b8a3b8b7a8ba98b1a5b375b573b173ba32b732a9409140b26590a3b573b3a9a9b8)) = box27686_28_gram629_run32 := by decide +kernel

private theorem box27686_28_gram629_run : box27686_28_gram628_left.bind (run row27686Orientation.signs 52 0xb753b791b3a9a9b8a3b8b7a8ba98b1a5b375b573b173ba32b732a9409140b26590a3b573b3a9a9b8b7a8ba81b781a9409740b398b1988793b19390839873a2735273917381738073a051a0415031403132709740b39887a390a3879398735073a371537143717031) = box27686_28_gram629_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xb753b791b3a9a9b8a3b8b7a8ba98b1a5b375b573b173ba32b732a9409140b26590a3b573b3a9a9b8b7a8ba81b781a9409740b398b1988793b19390839873a2735273917381738073a051a0415031403132709740b39887a390a3879398735073a371537143717031 box27686_28_gram629_run0_eq (box27686_28_gram629_run32_eq)

def box27686_28_gram629 : Tree 12 := .close 52 0xb753b791b3a9a9b8a3b8b7a8ba98b1a5b375b573b173ba32b732a9409140b26590a3b573b3a9a9b8b7a8ba81b781a9409740b398b1988793b19390839873a2735273917381738073a051a0415031403132709740b39887a390a3879398735073a371537143717031
private theorem box27686_28_gram629_checked : box27686_28_gram629.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram628_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram629_run (by decide +kernel)

private def box27686_28_gram630_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram628_right.bind (run row27686Orientation.signs 32 0xb7a3ba93b793ba83a3b9b3a9a9b8a3b8ba98b375ba93b793b375b732b265b573b792b7a8b265b573ba81b781b7a8b1988173ba8192a0a940b398b19892a38793b1939873a2735273917381739073327097409140b39897a387a390a38793a9839873a37153717031))).map Grid.toRows)
private def box27686_28_gram630_run0 : Option (Grid 12) := box27686_28_gram630_run0Rows.map Grid.ofRows
private theorem box27686_28_gram630_run0_eq : (box27686_28_gram628_right.bind (run row27686Orientation.signs 32 0xb7a3ba93b793ba83a3b9b3a9a9b8a3b8ba98b375ba93b793b375b732b265b573b792b7a8b265b573ba81b781b7a8b1988173ba8192a0a940b398b19892a38793b1939873a2735273917381739073327097409140b39897a387a390a38793a9839873a37153717031)) = box27686_28_gram630_run0 := by decide +kernel

private def box27686_28_gram630_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram630_run0.bind (run row27686Orientation.signs 20 0xb7a3ba93b793ba83a3b9b3a9a9b8a3b8ba98b375ba93b793b375b732b265b573b792b7a8b265b573))).map Grid.toRows)
private def box27686_28_gram630_run32 : Option (Grid 12) := box27686_28_gram630_run32Rows.map Grid.ofRows
private theorem box27686_28_gram630_run32_eq : (box27686_28_gram630_run0.bind (run row27686Orientation.signs 20 0xb7a3ba93b793ba83a3b9b3a9a9b8a3b8ba98b375ba93b793b375b732b265b573b792b7a8b265b573)) = box27686_28_gram630_run32 := by decide +kernel

private theorem box27686_28_gram630_run : box27686_28_gram628_right.bind (run row27686Orientation.signs 52 0xb7a3ba93b793ba83a3b9b3a9a9b8a3b8ba98b375ba93b793b375b732b265b573b792b7a8b265b573ba81b781b7a8b1988173ba8192a0a940b398b19892a38793b1939873a2735273917381739073327097409140b39897a387a390a38793a9839873a37153717031) = box27686_28_gram630_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0xb7a3ba93b793ba83a3b9b3a9a9b8a3b8ba98b375ba93b793b375b732b265b573b792b7a8b265b573ba81b781b7a8b1988173ba8192a0a940b398b19892a38793b1939873a2735273917381739073327097409140b39897a387a390a38793a9839873a37153717031 box27686_28_gram630_run0_eq (box27686_28_gram630_run32_eq)

def box27686_28_gram630 : Tree 12 := .close 52 0xb7a3ba93b793ba83a3b9b3a9a9b8a3b8ba98b375ba93b793b375b732b265b573b792b7a8b265b573ba81b781b7a8b1988173ba8192a0a940b398b19892a38793b1939873a2735273917381739073327097409140b39897a387a390a38793a9839873a37153717031
private theorem box27686_28_gram630_checked : box27686_28_gram630.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram628_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram630_run (by decide +kernel)

def box27686_28_gram628 : Tree 12 := .split 13 0x974097a387a38793a983a341a041a940984080a375a1a471a041 3 7 (-20210692644388) box27686_28_gram629 box27686_28_gram630
private theorem box27686_28_gram628_checked : box27686_28_gram628.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram626_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram628_run box27686_28_gram628_left_eq box27686_28_gram628_right_eq box27686_28_gram629_checked box27686_28_gram630_checked

def box27686_28_gram626 : Tree 12 := .split 14 0x849380739871847184314031974087a3a073a471a371437197417031 1 10 (129970111187522) box27686_28_gram627 box27686_28_gram628
private theorem box27686_28_gram626_checked : box27686_28_gram626.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram625_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram626_run box27686_28_gram626_left_eq box27686_28_gram626_right_eq box27686_28_gram627_checked box27686_28_gram628_checked

private def box27686_28_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram625_right.bind (run row27686Orientation.signs 13 0x8073847198318431403187a39143a072a471a371437197417031))).map Grid.toRows)
private def box27686_28_gram631_run0 : Option (Grid 12) := box27686_28_gram631_run0Rows.map Grid.ofRows
private theorem box27686_28_gram631_run0_eq : (box27686_28_gram625_right.bind (run row27686Orientation.signs 13 0x8073847198318431403187a39143a072a471a371437197417031)) = box27686_28_gram631_run0 := by decide +kernel

private theorem box27686_28_gram631_run : box27686_28_gram625_right.bind (run row27686Orientation.signs 13 0x8073847198318431403187a39143a072a471a371437197417031) = box27686_28_gram631_run0 :=
  box27686_28_gram631_run0_eq

private def box27686_28_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram631_run0 0 0 1 10 (129970111187522) false).map Grid.toRows)
private def box27686_28_gram631_left : Option (Grid 12) := box27686_28_gram631_leftRows.map Grid.ofRows
private theorem box27686_28_gram631_left_eq : splitChild? row27686Orientation.signs box27686_28_gram631_run0 0 0 1 10 (129970111187522) false = box27686_28_gram631_left := by decide +kernel

private def box27686_28_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram631_run0 0 0 1 10 (129970111187522) true).map Grid.toRows)
private def box27686_28_gram631_right : Option (Grid 12) := box27686_28_gram631_rightRows.map Grid.ofRows
private theorem box27686_28_gram631_right_eq : splitChild? row27686Orientation.signs box27686_28_gram631_run0 0 0 1 10 (129970111187522) true = box27686_28_gram631_right := by decide +kernel

private def box27686_28_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram631_left.bind (run row27686Orientation.signs 18 0x974070515041503197a38793a98354715371a9409840974087a380a3849375a1a371a041))).map Grid.toRows)
private def box27686_28_gram632_run0 : Option (Grid 12) := box27686_28_gram632_run0Rows.map Grid.ofRows
private theorem box27686_28_gram632_run0_eq : (box27686_28_gram631_left.bind (run row27686Orientation.signs 18 0x974070515041503197a38793a98354715371a9409840974087a380a3849375a1a371a041)) = box27686_28_gram632_run0 := by decide +kernel

private theorem box27686_28_gram632_run : box27686_28_gram631_left.bind (run row27686Orientation.signs 18 0x974070515041503197a38793a98354715371a9409840974087a380a3849375a1a371a041) = box27686_28_gram632_run0 :=
  box27686_28_gram632_run0_eq

private def box27686_28_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram632_run0 0 0 3 7 (-20210692644388) false).map Grid.toRows)
private def box27686_28_gram632_left : Option (Grid 12) := box27686_28_gram632_leftRows.map Grid.ofRows
private theorem box27686_28_gram632_left_eq : splitChild? row27686Orientation.signs box27686_28_gram632_run0 0 0 3 7 (-20210692644388) false = box27686_28_gram632_left := by decide +kernel

private def box27686_28_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram632_run0 0 0 3 7 (-20210692644388) true).map Grid.toRows)
private def box27686_28_gram632_right : Option (Grid 12) := box27686_28_gram632_rightRows.map Grid.ofRows
private theorem box27686_28_gram632_right_eq : splitChild? row27686Orientation.signs box27686_28_gram632_run0 0 0 3 7 (-20210692644388) true = box27686_28_gram632_right := by decide +kernel

private def box27686_28_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram632_left.bind (run row27686Orientation.signs 32 0xb253b382b56282b1b281825185b995b8b1a5b2659873b573957385738273ba81b78185719740b398b198b7948793b193978398735273917381732173403132709740b39887a390a387939873a371537143717031))).map Grid.toRows)
private def box27686_28_gram633_run0 : Option (Grid 12) := box27686_28_gram633_run0Rows.map Grid.ofRows
private theorem box27686_28_gram633_run0_eq : (box27686_28_gram632_left.bind (run row27686Orientation.signs 32 0xb253b382b56282b1b281825185b995b8b1a5b2659873b573957385738273ba81b78185719740b398b198b7948793b193978398735273917381732173403132709740b39887a390a387939873a371537143717031)) = box27686_28_gram633_run0 := by decide +kernel

private def box27686_28_gram633_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram633_run0.bind (run row27686Orientation.signs 10 0xb253b382b56282b1b281825185b995b8b1a5b265))).map Grid.toRows)
private def box27686_28_gram633_run32 : Option (Grid 12) := box27686_28_gram633_run32Rows.map Grid.ofRows
private theorem box27686_28_gram633_run32_eq : (box27686_28_gram633_run0.bind (run row27686Orientation.signs 10 0xb253b382b56282b1b281825185b995b8b1a5b265)) = box27686_28_gram633_run32 := by decide +kernel

private theorem box27686_28_gram633_run : box27686_28_gram632_left.bind (run row27686Orientation.signs 42 0xb253b382b56282b1b281825185b995b8b1a5b2659873b573957385738273ba81b78185719740b398b198b7948793b193978398735273917381732173403132709740b39887a390a387939873a371537143717031) = box27686_28_gram633_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xb253b382b56282b1b281825185b995b8b1a5b2659873b573957385738273ba81b78185719740b398b198b7948793b193978398735273917381732173403132709740b39887a390a387939873a371537143717031 box27686_28_gram633_run0_eq (box27686_28_gram633_run32_eq)

def box27686_28_gram633 : Tree 12 := .close 42 0xb253b382b56282b1b281825185b995b8b1a5b2659873b573957385738273ba81b78185719740b398b198b7948793b193978398735273917381732173403132709740b39887a390a387939873a371537143717031
private theorem box27686_28_gram633_checked : box27686_28_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram632_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram633_run (by decide +kernel)

private def box27686_28_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram632_right.bind (run row27686Orientation.signs 29 0xb253b382b56282b1b281b1a5b265b5738173ba81b781b398b198b79491748793b1939783987382735273817321733270b39887a39873a3717031))).map Grid.toRows)
private def box27686_28_gram634_run0 : Option (Grid 12) := box27686_28_gram634_run0Rows.map Grid.ofRows
private theorem box27686_28_gram634_run0_eq : (box27686_28_gram632_right.bind (run row27686Orientation.signs 29 0xb253b382b56282b1b281b1a5b265b5738173ba81b781b398b198b79491748793b1939783987382735273817321733270b39887a39873a3717031)) = box27686_28_gram634_run0 := by decide +kernel

private theorem box27686_28_gram634_run : box27686_28_gram632_right.bind (run row27686Orientation.signs 29 0xb253b382b56282b1b281b1a5b265b5738173ba81b781b398b198b79491748793b1939783987382735273817321733270b39887a39873a3717031) = box27686_28_gram634_run0 :=
  box27686_28_gram634_run0_eq

def box27686_28_gram634 : Tree 12 := .close 29 0xb253b382b56282b1b281b1a5b265b5738173ba81b781b398b198b79491748793b1939783987382735273817321733270b39887a39873a3717031
private theorem box27686_28_gram634_checked : box27686_28_gram634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram632_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram634_run (by decide +kernel)

def box27686_28_gram632 : Tree 12 := .split 18 0x974070515041503197a38793a98354715371a9409840974087a380a3849375a1a371a041 3 7 (-20210692644388) box27686_28_gram633 box27686_28_gram634
private theorem box27686_28_gram632_checked : box27686_28_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram631_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram632_run box27686_28_gram632_left_eq box27686_28_gram632_right_eq box27686_28_gram633_checked box27686_28_gram634_checked

private def box27686_28_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram631_right.bind (run row27686Orientation.signs 8 0x984080a384935371a0419840849375a1))).map Grid.toRows)
private def box27686_28_gram635_run0 : Option (Grid 12) := box27686_28_gram635_run0Rows.map Grid.ofRows
private theorem box27686_28_gram635_run0_eq : (box27686_28_gram631_right.bind (run row27686Orientation.signs 8 0x984080a384935371a0419840849375a1)) = box27686_28_gram635_run0 := by decide +kernel

private theorem box27686_28_gram635_run : box27686_28_gram631_right.bind (run row27686Orientation.signs 8 0x984080a384935371a0419840849375a1) = box27686_28_gram635_run0 :=
  box27686_28_gram635_run0_eq

private def box27686_28_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram635_run0 0 0 3 7 (-20210692644388) false).map Grid.toRows)
private def box27686_28_gram635_left : Option (Grid 12) := box27686_28_gram635_leftRows.map Grid.ofRows
private theorem box27686_28_gram635_left_eq : splitChild? row27686Orientation.signs box27686_28_gram635_run0 0 0 3 7 (-20210692644388) false = box27686_28_gram635_left := by decide +kernel

private def box27686_28_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram635_run0 0 0 3 7 (-20210692644388) true).map Grid.toRows)
private def box27686_28_gram635_right : Option (Grid 12) := box27686_28_gram635_rightRows.map Grid.ofRows
private theorem box27686_28_gram635_right_eq : splitChild? row27686Orientation.signs box27686_28_gram635_run0 0 0 3 7 (-20210692644388) true = box27686_28_gram635_right := by decide +kernel

private def box27686_28_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram635_left.bind (run row27686Orientation.signs 16 0xb3988793b783987363208793605250313270a940974087a35273a37170313270))).map Grid.toRows)
private def box27686_28_gram636_run0 : Option (Grid 12) := box27686_28_gram636_run0Rows.map Grid.ofRows
private theorem box27686_28_gram636_run0_eq : (box27686_28_gram635_left.bind (run row27686Orientation.signs 16 0xb3988793b783987363208793605250313270a940974087a35273a37170313270)) = box27686_28_gram636_run0 := by decide +kernel

private theorem box27686_28_gram636_run : box27686_28_gram635_left.bind (run row27686Orientation.signs 16 0xb3988793b783987363208793605250313270a940974087a35273a37170313270) = box27686_28_gram636_run0 :=
  box27686_28_gram636_run0_eq

private def box27686_28_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram636_run0 0 0 1 7 (-102052188505407) false).map Grid.toRows)
private def box27686_28_gram636_left : Option (Grid 12) := box27686_28_gram636_leftRows.map Grid.ofRows
private theorem box27686_28_gram636_left_eq : splitChild? row27686Orientation.signs box27686_28_gram636_run0 0 0 1 7 (-102052188505407) false = box27686_28_gram636_left := by decide +kernel

private def box27686_28_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram636_run0 0 0 1 7 (-102052188505407) true).map Grid.toRows)
private def box27686_28_gram636_right : Option (Grid 12) := box27686_28_gram636_rightRows.map Grid.ofRows
private theorem box27686_28_gram636_right_eq : splitChild? row27686Orientation.signs box27686_28_gram636_run0 0 0 1 7 (-102052188505407) true = box27686_28_gram636_right := by decide +kernel

private def box27686_28_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram636_left.bind (run row27686Orientation.signs 32 0x85b9b59895b698739673b57395738573769296726352763285715371632192a03270a9409740b79497a387a392a390a3a983a27352732173a073635275a1a37153717031))).map Grid.toRows)
private def box27686_28_gram637_run0 : Option (Grid 12) := box27686_28_gram637_run0Rows.map Grid.ofRows
private theorem box27686_28_gram637_run0_eq : (box27686_28_gram636_left.bind (run row27686Orientation.signs 32 0x85b9b59895b698739673b57395738573769296726352763285715371632192a03270a9409740b79497a387a392a390a3a983a27352732173a073635275a1a37153717031)) = box27686_28_gram637_run0 := by decide +kernel

private def box27686_28_gram637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram637_run0.bind (run row27686Orientation.signs 2 0x85b9b598))).map Grid.toRows)
private def box27686_28_gram637_run32 : Option (Grid 12) := box27686_28_gram637_run32Rows.map Grid.ofRows
private theorem box27686_28_gram637_run32_eq : (box27686_28_gram637_run0.bind (run row27686Orientation.signs 2 0x85b9b598)) = box27686_28_gram637_run32 := by decide +kernel

private theorem box27686_28_gram637_run : box27686_28_gram636_left.bind (run row27686Orientation.signs 34 0x85b9b59895b698739673b57395738573769296726352763285715371632192a03270a9409740b79497a387a392a390a3a983a27352732173a073635275a1a37153717031) = box27686_28_gram637_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x85b9b59895b698739673b57395738573769296726352763285715371632192a03270a9409740b79497a387a392a390a3a983a27352732173a073635275a1a37153717031 box27686_28_gram637_run0_eq (box27686_28_gram637_run32_eq)

def box27686_28_gram637 : Tree 12 := .close 34 0x85b9b59895b698739673b57395738573769296726352763285715371632192a03270a9409740b79497a387a392a390a3a983a27352732173a073635275a1a37153717031
private theorem box27686_28_gram637_checked : box27686_28_gram637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram636_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram637_run (by decide +kernel)

private def box27686_28_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram636_right.bind (run row27686Orientation.signs 32 0x85b995b698739673b5739573857376926352b781632197409610b398b19861a5b79492a390a38793b1939873a2735273917381732173a653635260525371a0415031403132709740914097a387a3a98375a18571a471a371537143717031))).map Grid.toRows)
private def box27686_28_gram638_run0 : Option (Grid 12) := box27686_28_gram638_run0Rows.map Grid.ofRows
private theorem box27686_28_gram638_run0_eq : (box27686_28_gram636_right.bind (run row27686Orientation.signs 32 0x85b995b698739673b5739573857376926352b781632197409610b398b19861a5b79492a390a38793b1939873a2735273917381732173a653635260525371a0415031403132709740914097a387a3a98375a18571a471a371537143717031)) = box27686_28_gram638_run0 := by decide +kernel

private def box27686_28_gram638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram638_run0.bind (run row27686Orientation.signs 15 0x85b995b698739673b5739573857376926352b781632197409610b398b198))).map Grid.toRows)
private def box27686_28_gram638_run32 : Option (Grid 12) := box27686_28_gram638_run32Rows.map Grid.ofRows
private theorem box27686_28_gram638_run32_eq : (box27686_28_gram638_run0.bind (run row27686Orientation.signs 15 0x85b995b698739673b5739573857376926352b781632197409610b398b198)) = box27686_28_gram638_run32 := by decide +kernel

private theorem box27686_28_gram638_run : box27686_28_gram636_right.bind (run row27686Orientation.signs 47 0x85b995b698739673b5739573857376926352b781632197409610b398b19861a5b79492a390a38793b1939873a2735273917381732173a653635260525371a0415031403132709740914097a387a3a98375a18571a471a371537143717031) = box27686_28_gram638_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x85b995b698739673b5739573857376926352b781632197409610b398b19861a5b79492a390a38793b1939873a2735273917381732173a653635260525371a0415031403132709740914097a387a3a98375a18571a471a371537143717031 box27686_28_gram638_run0_eq (box27686_28_gram638_run32_eq)

def box27686_28_gram638 : Tree 12 := .close 47 0x85b995b698739673b5739573857376926352b781632197409610b398b19861a5b79492a390a38793b1939873a2735273917381732173a653635260525371a0415031403132709740914097a387a3a98375a18571a471a371537143717031
private theorem box27686_28_gram638_checked : box27686_28_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram636_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram638_run (by decide +kernel)

def box27686_28_gram636 : Tree 12 := .split 16 0xb3988793b783987363208793605250313270a940974087a35273a37170313270 1 7 (-102052188505407) box27686_28_gram637 box27686_28_gram638
private theorem box27686_28_gram636_checked : box27686_28_gram636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram635_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram636_run box27686_28_gram636_left_eq box27686_28_gram636_right_eq box27686_28_gram637_checked box27686_28_gram638_checked

private def box27686_28_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram635_right.bind (run row27686Orientation.signs 15 0xb7836320b3988793987360523270a940974087a352735073a37170313270))).map Grid.toRows)
private def box27686_28_gram639_run0 : Option (Grid 12) := box27686_28_gram639_run0Rows.map Grid.ofRows
private theorem box27686_28_gram639_run0_eq : (box27686_28_gram635_right.bind (run row27686Orientation.signs 15 0xb7836320b3988793987360523270a940974087a352735073a37170313270)) = box27686_28_gram639_run0 := by decide +kernel

private theorem box27686_28_gram639_run : box27686_28_gram635_right.bind (run row27686Orientation.signs 15 0xb7836320b3988793987360523270a940974087a352735073a37170313270) = box27686_28_gram639_run0 :=
  box27686_28_gram639_run0_eq

private def box27686_28_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram639_run0 0 0 1 7 (-102052188505407) false).map Grid.toRows)
private def box27686_28_gram639_left : Option (Grid 12) := box27686_28_gram639_leftRows.map Grid.ofRows
private theorem box27686_28_gram639_left_eq : splitChild? row27686Orientation.signs box27686_28_gram639_run0 0 0 1 7 (-102052188505407) false = box27686_28_gram639_left := by decide +kernel

private def box27686_28_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram639_run0 0 0 1 7 (-102052188505407) true).map Grid.toRows)
private def box27686_28_gram639_right : Option (Grid 12) := box27686_28_gram639_rightRows.map Grid.ofRows
private theorem box27686_28_gram639_right_eq : splitChild? row27686Orientation.signs box27686_28_gram639_run0 0 0 1 7 (-102052188505407) true = box27686_28_gram639_right := by decide +kernel

private def box27686_28_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram639_left.bind (run row27686Orientation.signs 31 0x85b995b8b59895b698739673b57395738573769296a192a09740a62061a5b79497a387a392a3a983a273a073a653914363528571a3716371537143717031))).map Grid.toRows)
private def box27686_28_gram640_run0 : Option (Grid 12) := box27686_28_gram640_run0Rows.map Grid.ofRows
private theorem box27686_28_gram640_run0_eq : (box27686_28_gram639_left.bind (run row27686Orientation.signs 31 0x85b995b8b59895b698739673b57395738573769296a192a09740a62061a5b79497a387a392a3a983a273a073a653914363528571a3716371537143717031)) = box27686_28_gram640_run0 := by decide +kernel

private theorem box27686_28_gram640_run : box27686_28_gram639_left.bind (run row27686Orientation.signs 31 0x85b995b8b59895b698739673b57395738573769296a192a09740a62061a5b79497a387a392a3a983a273a073a653914363528571a3716371537143717031) = box27686_28_gram640_run0 :=
  box27686_28_gram640_run0_eq

def box27686_28_gram640 : Tree 12 := .close 31 0x85b995b8b59895b698739673b57395738573769296a192a09740a62061a5b79497a387a392a3a983a273a073a653914363528571a3716371537143717031
private theorem box27686_28_gram640_checked : box27686_28_gram640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram639_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram640_run (by decide +kernel)

private def box27686_28_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram639_right.bind (run row27686Orientation.signs 32 0xb5a8ba9898b685b686b59673b5738573b792769263527632857153718621632192a0ba909670a940b39861a5b265b06592a38793b0839873b573a27382735273817321738073a65360726352605232709740b79497a387a390a3a9835273a0735073765375a1a471a371637153717031))).map Grid.toRows)
private def box27686_28_gram641_run0 : Option (Grid 12) := box27686_28_gram641_run0Rows.map Grid.ofRows
private theorem box27686_28_gram641_run0_eq : (box27686_28_gram639_right.bind (run row27686Orientation.signs 32 0xb5a8ba9898b685b686b59673b5738573b792769263527632857153718621632192a0ba909670a940b39861a5b265b06592a38793b0839873b573a27382735273817321738073a65360726352605232709740b79497a387a390a3a9835273a0735073765375a1a471a371637153717031)) = box27686_28_gram641_run0 := by decide +kernel

private def box27686_28_gram641_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram641_run0.bind (run row27686Orientation.signs 24 0xb5a8ba9898b685b686b59673b5738573b792769263527632857153718621632192a0ba909670a940b39861a5b265b065))).map Grid.toRows)
private def box27686_28_gram641_run32 : Option (Grid 12) := box27686_28_gram641_run32Rows.map Grid.ofRows
private theorem box27686_28_gram641_run32_eq : (box27686_28_gram641_run0.bind (run row27686Orientation.signs 24 0xb5a8ba9898b685b686b59673b5738573b792769263527632857153718621632192a0ba909670a940b39861a5b265b065)) = box27686_28_gram641_run32 := by decide +kernel

private theorem box27686_28_gram641_run : box27686_28_gram639_right.bind (run row27686Orientation.signs 56 0xb5a8ba9898b685b686b59673b5738573b792769263527632857153718621632192a0ba909670a940b39861a5b265b06592a38793b0839873b573a27382735273817321738073a65360726352605232709740b79497a387a390a3a9835273a0735073765375a1a471a371637153717031) = box27686_28_gram641_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0xb5a8ba9898b685b686b59673b5738573b792769263527632857153718621632192a0ba909670a940b39861a5b265b06592a38793b0839873b573a27382735273817321738073a65360726352605232709740b79497a387a390a3a9835273a0735073765375a1a471a371637153717031 box27686_28_gram641_run0_eq (box27686_28_gram641_run32_eq)

def box27686_28_gram641 : Tree 12 := .close 56 0xb5a8ba9898b685b686b59673b5738573b792769263527632857153718621632192a0ba909670a940b39861a5b265b06592a38793b0839873b573a27382735273817321738073a65360726352605232709740b79497a387a390a3a9835273a0735073765375a1a471a371637153717031
private theorem box27686_28_gram641_checked : box27686_28_gram641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram639_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram641_run (by decide +kernel)

def box27686_28_gram639 : Tree 12 := .split 15 0xb7836320b3988793987360523270a940974087a352735073a37170313270 1 7 (-102052188505407) box27686_28_gram640 box27686_28_gram641
private theorem box27686_28_gram639_checked : box27686_28_gram639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram635_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram639_run box27686_28_gram639_left_eq box27686_28_gram639_right_eq box27686_28_gram640_checked box27686_28_gram641_checked

def box27686_28_gram635 : Tree 12 := .split 8 0x984080a384935371a0419840849375a1 3 7 (-20210692644388) box27686_28_gram636 box27686_28_gram639
private theorem box27686_28_gram635_checked : box27686_28_gram635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram631_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram635_run box27686_28_gram635_left_eq box27686_28_gram635_right_eq box27686_28_gram636_checked box27686_28_gram639_checked

def box27686_28_gram631 : Tree 12 := .split 13 0x8073847198318431403187a39143a072a471a371437197417031 1 10 (129970111187522) box27686_28_gram632 box27686_28_gram635
private theorem box27686_28_gram631_checked : box27686_28_gram631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram625_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram631_run box27686_28_gram631_left_eq box27686_28_gram631_right_eq box27686_28_gram632_checked box27686_28_gram635_checked

def box27686_28_gram625 : Tree 12 := .split 0 0x0 1 7 (-107688636678230) box27686_28_gram626 box27686_28_gram631
theorem box27686_28_gram625_checked : box27686_28_gram625.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram624_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram625_run box27686_28_gram625_left_eq box27686_28_gram625_right_eq box27686_28_gram626_checked box27686_28_gram631_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
