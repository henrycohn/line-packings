module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box14.Bounds

/-! # Gram checks for row 27686 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_14_gram903_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram902_left.bind (run row27686Orientation.signs 9 0x5041403143714351a94197419173a4715471))).map Grid.toRows)
private def box27686_14_gram903_run0 : Option (Grid 12) := box27686_14_gram903_run0Rows.map Grid.ofRows
private theorem box27686_14_gram903_run0_eq : (box27686_14_gram902_left.bind (run row27686Orientation.signs 9 0x5041403143714351a94197419173a4715471)) = box27686_14_gram903_run0 := by decide +kernel

private theorem box27686_14_gram903_run : box27686_14_gram902_left.bind (run row27686Orientation.signs 9 0x5041403143714351a94197419173a4715471) = box27686_14_gram903_run0 :=
  box27686_14_gram903_run0_eq

private def box27686_14_gram903_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram903_run0 0 0 1 10 (137029133327610) false).map Grid.toRows)
private def box27686_14_gram903_left : Option (Grid 12) := box27686_14_gram903_leftRows.map Grid.ofRows
private theorem box27686_14_gram903_left_eq : splitChild? row27686Orientation.signs box27686_14_gram903_run0 0 0 1 10 (137029133327610) false = box27686_14_gram903_left := by decide +kernel

private def box27686_14_gram903_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram903_run0 0 0 1 10 (137029133327610) true).map Grid.toRows)
private def box27686_14_gram903_right : Option (Grid 12) := box27686_14_gram903_rightRows.map Grid.ofRows
private theorem box27686_14_gram903_right_eq : splitChild? row27686Orientation.signs box27686_14_gram903_run0 0 0 1 10 (137029133327610) true = box27686_14_gram903_right := by decide +kernel

private def box27686_14_gram904_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram903_left.bind (run row27686Orientation.signs 4 0xa34175a1a471a051))).map Grid.toRows)
private def box27686_14_gram904_run0 : Option (Grid 12) := box27686_14_gram904_run0Rows.map Grid.ofRows
private theorem box27686_14_gram904_run0_eq : (box27686_14_gram903_left.bind (run row27686Orientation.signs 4 0xa34175a1a471a051)) = box27686_14_gram904_run0 := by decide +kernel

private theorem box27686_14_gram904_run : box27686_14_gram903_left.bind (run row27686Orientation.signs 4 0xa34175a1a471a051) = box27686_14_gram904_run0 :=
  box27686_14_gram904_run0_eq

private def box27686_14_gram904_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram904_run0 0 0 3 7 (51003243083561) false).map Grid.toRows)
private def box27686_14_gram904_left : Option (Grid 12) := box27686_14_gram904_leftRows.map Grid.ofRows
private theorem box27686_14_gram904_left_eq : splitChild? row27686Orientation.signs box27686_14_gram904_run0 0 0 3 7 (51003243083561) false = box27686_14_gram904_left := by decide +kernel

private def box27686_14_gram904_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram904_run0 0 0 3 7 (51003243083561) true).map Grid.toRows)
private def box27686_14_gram904_right : Option (Grid 12) := box27686_14_gram904_rightRows.map Grid.ofRows
private theorem box27686_14_gram904_right_eq : splitChild? row27686Orientation.signs box27686_14_gram904_run0 0 0 3 7 (51003243083561) true = box27686_14_gram904_right := by decide +kernel

private def box27686_14_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram904_left.bind (run row27686Orientation.signs 21 0x97319174978387a18193917391749783987398a080739871a940974087a3a983a073a341403143717031))).map Grid.toRows)
private def box27686_14_gram905_run0 : Option (Grid 12) := box27686_14_gram905_run0Rows.map Grid.ofRows
private theorem box27686_14_gram905_run0_eq : (box27686_14_gram904_left.bind (run row27686Orientation.signs 21 0x97319174978387a18193917391749783987398a080739871a940974087a3a983a073a341403143717031)) = box27686_14_gram905_run0 := by decide +kernel

private theorem box27686_14_gram905_run : box27686_14_gram904_left.bind (run row27686Orientation.signs 21 0x97319174978387a18193917391749783987398a080739871a940974087a3a983a073a341403143717031) = box27686_14_gram905_run0 :=
  box27686_14_gram905_run0_eq

def box27686_14_gram905 : Tree 12 := .close 21 0x97319174978387a18193917391749783987398a080739871a940974087a3a983a073a341403143717031
private theorem box27686_14_gram905_checked : box27686_14_gram905.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram904_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram905_run (by decide +kernel)

private def box27686_14_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram904_right.bind (run row27686Orientation.signs 7 0x91739740403187a3507343717031))).map Grid.toRows)
private def box27686_14_gram906_run0 : Option (Grid 12) := box27686_14_gram906_run0Rows.map Grid.ofRows
private theorem box27686_14_gram906_run0_eq : (box27686_14_gram904_right.bind (run row27686Orientation.signs 7 0x91739740403187a3507343717031)) = box27686_14_gram906_run0 := by decide +kernel

private theorem box27686_14_gram906_run : box27686_14_gram904_right.bind (run row27686Orientation.signs 7 0x91739740403187a3507343717031) = box27686_14_gram906_run0 :=
  box27686_14_gram906_run0_eq

private def box27686_14_gram906_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram906_run0 0 0 1 7 (-102264373771162) false).map Grid.toRows)
private def box27686_14_gram906_left : Option (Grid 12) := box27686_14_gram906_leftRows.map Grid.ofRows
private theorem box27686_14_gram906_left_eq : splitChild? row27686Orientation.signs box27686_14_gram906_run0 0 0 1 7 (-102264373771162) false = box27686_14_gram906_left := by decide +kernel

private def box27686_14_gram906_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram906_run0 0 0 1 7 (-102264373771162) true).map Grid.toRows)
private def box27686_14_gram906_right : Option (Grid 12) := box27686_14_gram906_rightRows.map Grid.ofRows
private theorem box27686_14_gram906_right_eq : splitChild? row27686Orientation.signs box27686_14_gram906_run0 0 0 1 7 (-102264373771162) true = box27686_14_gram906_right := by decide +kernel

private def box27686_14_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram906_left.bind (run row27686Orientation.signs 20 0xa094a983a34198a09870a9409740a37587a3a983a0738073a471a371537143717051873175317031))).map Grid.toRows)
private def box27686_14_gram907_run0 : Option (Grid 12) := box27686_14_gram907_run0Rows.map Grid.ofRows
private theorem box27686_14_gram907_run0_eq : (box27686_14_gram906_left.bind (run row27686Orientation.signs 20 0xa094a983a34198a09870a9409740a37587a3a983a0738073a471a371537143717051873175317031)) = box27686_14_gram907_run0 := by decide +kernel

private theorem box27686_14_gram907_run : box27686_14_gram906_left.bind (run row27686Orientation.signs 20 0xa094a983a34198a09870a9409740a37587a3a983a0738073a471a371537143717051873175317031) = box27686_14_gram907_run0 :=
  box27686_14_gram907_run0_eq

def box27686_14_gram907 : Tree 12 := .close 20 0xa094a983a34198a09870a9409740a37587a3a983a0738073a471a371537143717051873175317031
private theorem box27686_14_gram907_checked : box27686_14_gram907.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram906_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram907_run (by decide +kernel)

private def box27686_14_gram908_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram906_right.bind (run row27686Orientation.signs 19 0x93a8a39898a3a9839873a34198a09870a940974087a380a3a983a0739871a471a37143717031))).map Grid.toRows)
private def box27686_14_gram908_run0 : Option (Grid 12) := box27686_14_gram908_run0Rows.map Grid.ofRows
private theorem box27686_14_gram908_run0_eq : (box27686_14_gram906_right.bind (run row27686Orientation.signs 19 0x93a8a39898a3a9839873a34198a09870a940974087a380a3a983a0739871a471a37143717031)) = box27686_14_gram908_run0 := by decide +kernel

private theorem box27686_14_gram908_run : box27686_14_gram906_right.bind (run row27686Orientation.signs 19 0x93a8a39898a3a9839873a34198a09870a940974087a380a3a983a0739871a471a37143717031) = box27686_14_gram908_run0 :=
  box27686_14_gram908_run0_eq

def box27686_14_gram908 : Tree 12 := .close 19 0x93a8a39898a3a9839873a34198a09870a940974087a380a3a983a0739871a471a37143717031
private theorem box27686_14_gram908_checked : box27686_14_gram908.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram906_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram908_run (by decide +kernel)

def box27686_14_gram906 : Tree 12 := .split 7 0x91739740403187a3507343717031 1 7 (-102264373771162) box27686_14_gram907 box27686_14_gram908
private theorem box27686_14_gram906_checked : box27686_14_gram906.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram904_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram906_run box27686_14_gram906_left_eq box27686_14_gram906_right_eq box27686_14_gram907_checked box27686_14_gram908_checked

def box27686_14_gram904 : Tree 12 := .split 4 0xa34175a1a471a051 3 7 (51003243083561) box27686_14_gram905 box27686_14_gram906
private theorem box27686_14_gram904_checked : box27686_14_gram904.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram903_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram904_run box27686_14_gram904_left_eq box27686_14_gram904_right_eq box27686_14_gram905_checked box27686_14_gram906_checked

private def box27686_14_gram909_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram903_right.bind (run row27686Orientation.signs 3 0xa471a051a341))).map Grid.toRows)
private def box27686_14_gram909_run0 : Option (Grid 12) := box27686_14_gram909_run0Rows.map Grid.ofRows
private theorem box27686_14_gram909_run0_eq : (box27686_14_gram903_right.bind (run row27686Orientation.signs 3 0xa471a051a341)) = box27686_14_gram909_run0 := by decide +kernel

private theorem box27686_14_gram909_run : box27686_14_gram903_right.bind (run row27686Orientation.signs 3 0xa471a051a341) = box27686_14_gram909_run0 :=
  box27686_14_gram909_run0_eq

private def box27686_14_gram909_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram909_run0 0 0 3 7 (51003243083561) false).map Grid.toRows)
private def box27686_14_gram909_left : Option (Grid 12) := box27686_14_gram909_leftRows.map Grid.ofRows
private theorem box27686_14_gram909_left_eq : splitChild? row27686Orientation.signs box27686_14_gram909_run0 0 0 3 7 (51003243083561) false = box27686_14_gram909_left := by decide +kernel

private def box27686_14_gram909_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram909_run0 0 0 3 7 (51003243083561) true).map Grid.toRows)
private def box27686_14_gram909_right : Option (Grid 12) := box27686_14_gram909_rightRows.map Grid.ofRows
private theorem box27686_14_gram909_right_eq : splitChild? row27686Orientation.signs box27686_14_gram909_run0 0 0 3 7 (51003243083561) true = box27686_14_gram909_right := by decide +kernel

private def box27686_14_gram910_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram909_left.bind (run row27686Orientation.signs 12 0x84938073974084a798a387a3a3414031a940a07343717031))).map Grid.toRows)
private def box27686_14_gram910_run0 : Option (Grid 12) := box27686_14_gram910_run0Rows.map Grid.ofRows
private theorem box27686_14_gram910_run0_eq : (box27686_14_gram909_left.bind (run row27686Orientation.signs 12 0x84938073974084a798a387a3a3414031a940a07343717031)) = box27686_14_gram910_run0 := by decide +kernel

private theorem box27686_14_gram910_run : box27686_14_gram909_left.bind (run row27686Orientation.signs 12 0x84938073974084a798a387a3a3414031a940a07343717031) = box27686_14_gram910_run0 :=
  box27686_14_gram910_run0_eq

private def box27686_14_gram910_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram910_run0 0 0 1 7 (-102264373771162) false).map Grid.toRows)
private def box27686_14_gram910_left : Option (Grid 12) := box27686_14_gram910_leftRows.map Grid.ofRows
private theorem box27686_14_gram910_left_eq : splitChild? row27686Orientation.signs box27686_14_gram910_run0 0 0 1 7 (-102264373771162) false = box27686_14_gram910_left := by decide +kernel

private def box27686_14_gram910_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram910_run0 0 0 1 7 (-102264373771162) true).map Grid.toRows)
private def box27686_14_gram910_right : Option (Grid 12) := box27686_14_gram910_rightRows.map Grid.ofRows
private theorem box27686_14_gram910_right_eq : splitChild? row27686Orientation.signs box27686_14_gram910_run0 0 0 1 7 (-102264373771162) true = box27686_14_gram910_right := by decide +kernel

private def box27686_14_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram910_left.bind (run row27686Orientation.signs 32 0x705252b675a3b2a3ba83b573a27352735371503132a0b3a9b398b79497a375a3a983b7839873a27332a0a9409740b398a37587a375a387939873a273a073907353717051a341403132709840974084a7879384938073507375a1a47143713271753170319840))).map Grid.toRows)
private def box27686_14_gram911_run0 : Option (Grid 12) := box27686_14_gram911_run0Rows.map Grid.ofRows
private theorem box27686_14_gram911_run0_eq : (box27686_14_gram910_left.bind (run row27686Orientation.signs 32 0x705252b675a3b2a3ba83b573a27352735371503132a0b3a9b398b79497a375a3a983b7839873a27332a0a9409740b398a37587a375a387939873a273a073907353717051a341403132709840974084a7879384938073507375a1a47143713271753170319840)) = box27686_14_gram911_run0 := by decide +kernel

private def box27686_14_gram911_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram911_run0.bind (run row27686Orientation.signs 19 0x705252b675a3b2a3ba83b573a27352735371503132a0b3a9b398b79497a375a3a983b7839873))).map Grid.toRows)
private def box27686_14_gram911_run32 : Option (Grid 12) := box27686_14_gram911_run32Rows.map Grid.ofRows
private theorem box27686_14_gram911_run32_eq : (box27686_14_gram911_run0.bind (run row27686Orientation.signs 19 0x705252b675a3b2a3ba83b573a27352735371503132a0b3a9b398b79497a375a3a983b7839873)) = box27686_14_gram911_run32 := by decide +kernel

private theorem box27686_14_gram911_run : box27686_14_gram910_left.bind (run row27686Orientation.signs 51 0x705252b675a3b2a3ba83b573a27352735371503132a0b3a9b398b79497a375a3a983b7839873a27332a0a9409740b398a37587a375a387939873a273a073907353717051a341403132709840974084a7879384938073507375a1a47143713271753170319840) = box27686_14_gram911_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x705252b675a3b2a3ba83b573a27352735371503132a0b3a9b398b79497a375a3a983b7839873a27332a0a9409740b398a37587a375a387939873a273a073907353717051a341403132709840974084a7879384938073507375a1a47143713271753170319840 box27686_14_gram911_run0_eq (box27686_14_gram911_run32_eq)

def box27686_14_gram911 : Tree 12 := .close 51 0x705252b675a3b2a3ba83b573a27352735371503132a0b3a9b398b79497a375a3a983b7839873a27332a0a9409740b398a37587a375a387939873a273a073907353717051a341403132709840974084a7879384938073507375a1a47143713271753170319840
private theorem box27686_14_gram911_checked : box27686_14_gram911.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram910_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram911_run (by decide +kernel)

private def box27686_14_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram910_right.bind (run row27686Orientation.signs 18 0x9873a940974087a3879384932173a34140313270984084a787938493a471437170319840))).map Grid.toRows)
private def box27686_14_gram912_run0 : Option (Grid 12) := box27686_14_gram912_run0Rows.map Grid.ofRows
private theorem box27686_14_gram912_run0_eq : (box27686_14_gram910_right.bind (run row27686Orientation.signs 18 0x9873a940974087a3879384932173a34140313270984084a787938493a471437170319840)) = box27686_14_gram912_run0 := by decide +kernel

private theorem box27686_14_gram912_run : box27686_14_gram910_right.bind (run row27686Orientation.signs 18 0x9873a940974087a3879384932173a34140313270984084a787938493a471437170319840) = box27686_14_gram912_run0 :=
  box27686_14_gram912_run0_eq

private def box27686_14_gram912_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram912_run0 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram912_left : Option (Grid 12) := box27686_14_gram912_leftRows.map Grid.ofRows
private theorem box27686_14_gram912_left_eq : splitChild? row27686Orientation.signs box27686_14_gram912_run0 0 0 1 10 (148617386513093) false = box27686_14_gram912_left := by decide +kernel

private def box27686_14_gram912_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram912_run0 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram912_right : Option (Grid 12) := box27686_14_gram912_rightRows.map Grid.ofRows
private theorem box27686_14_gram912_right_eq : splitChild? row27686Orientation.signs box27686_14_gram912_run0 0 0 1 10 (148617386513093) true = box27686_14_gram912_right := by decide +kernel

private def box27686_14_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram912_left.bind (run row27686Orientation.signs 13 0x941040a991a490a4917497a390a3a493a983a073a471a051a341))).map Grid.toRows)
private def box27686_14_gram913_run0 : Option (Grid 12) := box27686_14_gram913_run0Rows.map Grid.ofRows
private theorem box27686_14_gram913_run0_eq : (box27686_14_gram912_left.bind (run row27686Orientation.signs 13 0x941040a991a490a4917497a390a3a493a983a073a471a051a341)) = box27686_14_gram913_run0 := by decide +kernel

private theorem box27686_14_gram913_run : box27686_14_gram912_left.bind (run row27686Orientation.signs 13 0x941040a991a490a4917497a390a3a493a983a073a471a051a341) = box27686_14_gram913_run0 :=
  box27686_14_gram913_run0_eq

def box27686_14_gram913 : Tree 12 := .close 13 0x941040a991a490a4917497a390a3a493a983a073a471a051a341
private theorem box27686_14_gram913_checked : box27686_14_gram913.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram912_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram913_run (by decide +kernel)

private def box27686_14_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram912_right.bind (run row27686Orientation.signs 32 0x21b661a5b184b2a3ba83b483b183a273a62132a0b3a9b39884a761a58193a9839873a27391732173a341a62132a021a0a94061a5a67597a387a375a390a3a983a273a073a471a051a341))).map Grid.toRows)
private def box27686_14_gram914_run0 : Option (Grid 12) := box27686_14_gram914_run0Rows.map Grid.ofRows
private theorem box27686_14_gram914_run0_eq : (box27686_14_gram912_right.bind (run row27686Orientation.signs 32 0x21b661a5b184b2a3ba83b483b183a273a62132a0b3a9b39884a761a58193a9839873a27391732173a341a62132a021a0a94061a5a67597a387a375a390a3a983a273a073a471a051a341)) = box27686_14_gram914_run0 := by decide +kernel

private def box27686_14_gram914_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram914_run0.bind (run row27686Orientation.signs 5 0x21b661a5b184b2a3ba83))).map Grid.toRows)
private def box27686_14_gram914_run32 : Option (Grid 12) := box27686_14_gram914_run32Rows.map Grid.ofRows
private theorem box27686_14_gram914_run32_eq : (box27686_14_gram914_run0.bind (run row27686Orientation.signs 5 0x21b661a5b184b2a3ba83)) = box27686_14_gram914_run32 := by decide +kernel

private theorem box27686_14_gram914_run : box27686_14_gram912_right.bind (run row27686Orientation.signs 37 0x21b661a5b184b2a3ba83b483b183a273a62132a0b3a9b39884a761a58193a9839873a27391732173a341a62132a021a0a94061a5a67597a387a375a390a3a983a273a073a471a051a341) = box27686_14_gram914_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x21b661a5b184b2a3ba83b483b183a273a62132a0b3a9b39884a761a58193a9839873a27391732173a341a62132a021a0a94061a5a67597a387a375a390a3a983a273a073a471a051a341 box27686_14_gram914_run0_eq (box27686_14_gram914_run32_eq)

def box27686_14_gram914 : Tree 12 := .close 37 0x21b661a5b184b2a3ba83b483b183a273a62132a0b3a9b39884a761a58193a9839873a27391732173a341a62132a021a0a94061a5a67597a387a375a390a3a983a273a073a471a051a341
private theorem box27686_14_gram914_checked : box27686_14_gram914.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram912_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram914_run (by decide +kernel)

def box27686_14_gram912 : Tree 12 := .split 18 0x9873a940974087a3879384932173a34140313270984084a787938493a471437170319840 1 10 (148617386513093) box27686_14_gram913 box27686_14_gram914
private theorem box27686_14_gram912_checked : box27686_14_gram912.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram910_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram912_run box27686_14_gram912_left_eq box27686_14_gram912_right_eq box27686_14_gram913_checked box27686_14_gram914_checked

def box27686_14_gram910 : Tree 12 := .split 12 0x84938073974084a798a387a3a3414031a940a07343717031 1 7 (-102264373771162) box27686_14_gram911 box27686_14_gram912
private theorem box27686_14_gram910_checked : box27686_14_gram910.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram909_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram910_run box27686_14_gram910_left_eq box27686_14_gram910_right_eq box27686_14_gram911_checked box27686_14_gram912_checked

private def box27686_14_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram909_right.bind (run row27686Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27686_14_gram915_run0 : Option (Grid 12) := box27686_14_gram915_run0Rows.map Grid.ofRows
private theorem box27686_14_gram915_run0_eq : (box27686_14_gram909_right.bind (run row27686Orientation.signs 1 0x7531)) = box27686_14_gram915_run0 := by decide +kernel

private theorem box27686_14_gram915_run : box27686_14_gram909_right.bind (run row27686Orientation.signs 1 0x7531) = box27686_14_gram915_run0 :=
  box27686_14_gram915_run0_eq

private def box27686_14_gram915_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram915_run0 0 0 1 7 (-102264373771162) false).map Grid.toRows)
private def box27686_14_gram915_left : Option (Grid 12) := box27686_14_gram915_leftRows.map Grid.ofRows
private theorem box27686_14_gram915_left_eq : splitChild? row27686Orientation.signs box27686_14_gram915_run0 0 0 1 7 (-102264373771162) false = box27686_14_gram915_left := by decide +kernel

private def box27686_14_gram915_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram915_run0 0 0 1 7 (-102264373771162) true).map Grid.toRows)
private def box27686_14_gram915_right : Option (Grid 12) := box27686_14_gram915_rightRows.map Grid.ofRows
private theorem box27686_14_gram915_right_eq : splitChild? row27686Orientation.signs box27686_14_gram915_run0 0 0 1 7 (-102264373771162) true = box27686_14_gram915_right := by decide +kernel

private def box27686_14_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram915_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_14_gram916_run0 : Option (Grid 12) := box27686_14_gram916_run0Rows.map Grid.ofRows
private theorem box27686_14_gram916_run0_eq : (box27686_14_gram915_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_14_gram916_run0 := by decide +kernel

private theorem box27686_14_gram916_run : box27686_14_gram915_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_14_gram916_run0 :=
  box27686_14_gram916_run0_eq

def box27686_14_gram916 : Tree 12 := .close 2 0x71a57531
private theorem box27686_14_gram916_checked : box27686_14_gram916.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram915_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram916_run (by decide +kernel)

private def box27686_14_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram915_right.bind (run row27686Orientation.signs 15 0x637232708073765363725371705140313270507375a1a471637143717031))).map Grid.toRows)
private def box27686_14_gram917_run0 : Option (Grid 12) := box27686_14_gram917_run0Rows.map Grid.ofRows
private theorem box27686_14_gram917_run0_eq : (box27686_14_gram915_right.bind (run row27686Orientation.signs 15 0x637232708073765363725371705140313270507375a1a471637143717031)) = box27686_14_gram917_run0 := by decide +kernel

private theorem box27686_14_gram917_run : box27686_14_gram915_right.bind (run row27686Orientation.signs 15 0x637232708073765363725371705140313270507375a1a471637143717031) = box27686_14_gram917_run0 :=
  box27686_14_gram917_run0_eq

private def box27686_14_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram917_run0 0 0 1 10 (148617386513093) false).map Grid.toRows)
private def box27686_14_gram917_left : Option (Grid 12) := box27686_14_gram917_leftRows.map Grid.ofRows
private theorem box27686_14_gram917_left_eq : splitChild? row27686Orientation.signs box27686_14_gram917_run0 0 0 1 10 (148617386513093) false = box27686_14_gram917_left := by decide +kernel

private def box27686_14_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_14_gram917_run0 0 0 1 10 (148617386513093) true).map Grid.toRows)
private def box27686_14_gram917_right : Option (Grid 12) := box27686_14_gram917_rightRows.map Grid.ofRows
private theorem box27686_14_gram917_right_eq : splitChild? row27686Orientation.signs box27686_14_gram917_run0 0 0 1 10 (148617386513093) true = box27686_14_gram917_right := by decide +kernel

private def box27686_14_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram917_left.bind (run row27686Orientation.signs 12 0xa09490a3a983a341a940984084a787a380a3a471a051a341))).map Grid.toRows)
private def box27686_14_gram918_run0 : Option (Grid 12) := box27686_14_gram918_run0Rows.map Grid.ofRows
private theorem box27686_14_gram918_run0_eq : (box27686_14_gram917_left.bind (run row27686Orientation.signs 12 0xa09490a3a983a341a940984084a787a380a3a471a051a341)) = box27686_14_gram918_run0 := by decide +kernel

private theorem box27686_14_gram918_run : box27686_14_gram917_left.bind (run row27686Orientation.signs 12 0xa09490a3a983a341a940984084a787a380a3a471a051a341) = box27686_14_gram918_run0 :=
  box27686_14_gram918_run0_eq

def box27686_14_gram918 : Tree 12 := .close 12 0xa09490a3a983a341a940984084a787a380a3a471a051a341
private theorem box27686_14_gram918_checked : box27686_14_gram918.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram917_left = true :=
  Tree.checkToFrom_close_eq box27686_14_gram918_run (by decide +kernel)

private def box27686_14_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram917_right.bind (run row27686Orientation.signs 32 0x98b6967597a395a375a3a9839873957153718621762182a0914086b982a761a5a37587a396a395a375a390a380a38793a98398732173a653765363525371a34132a0a9409840974084a7a67587a3a2735273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_14_gram919_run0 : Option (Grid 12) := box27686_14_gram919_run0Rows.map Grid.ofRows
private theorem box27686_14_gram919_run0_eq : (box27686_14_gram917_right.bind (run row27686Orientation.signs 32 0x98b6967597a395a375a3a9839873957153718621762182a0914086b982a761a5a37587a396a395a375a390a380a38793a98398732173a653765363525371a34132a0a9409840974084a7a67587a3a2735273a07375a1a471a051a341)) = box27686_14_gram919_run0 := by decide +kernel

private def box27686_14_gram919_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_14_gram919_run0.bind (run row27686Orientation.signs 14 0x98b6967597a395a375a3a9839873957153718621762182a0914086b9))).map Grid.toRows)
private def box27686_14_gram919_run32 : Option (Grid 12) := box27686_14_gram919_run32Rows.map Grid.ofRows
private theorem box27686_14_gram919_run32_eq : (box27686_14_gram919_run0.bind (run row27686Orientation.signs 14 0x98b6967597a395a375a3a9839873957153718621762182a0914086b9)) = box27686_14_gram919_run32 := by decide +kernel

private theorem box27686_14_gram919_run : box27686_14_gram917_right.bind (run row27686Orientation.signs 46 0x98b6967597a395a375a3a9839873957153718621762182a0914086b982a761a5a37587a396a395a375a390a380a38793a98398732173a653765363525371a34132a0a9409840974084a7a67587a3a2735273a07375a1a471a051a341) = box27686_14_gram919_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x98b6967597a395a375a3a9839873957153718621762182a0914086b982a761a5a37587a396a395a375a390a380a38793a98398732173a653765363525371a34132a0a9409840974084a7a67587a3a2735273a07375a1a471a051a341 box27686_14_gram919_run0_eq (box27686_14_gram919_run32_eq)

def box27686_14_gram919 : Tree 12 := .close 46 0x98b6967597a395a375a3a9839873957153718621762182a0914086b982a761a5a37587a396a395a375a390a380a38793a98398732173a653765363525371a34132a0a9409840974084a7a67587a3a2735273a07375a1a471a051a341
private theorem box27686_14_gram919_checked : box27686_14_gram919.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram917_right = true :=
  Tree.checkToFrom_close_eq box27686_14_gram919_run (by decide +kernel)

def box27686_14_gram917 : Tree 12 := .split 15 0x637232708073765363725371705140313270507375a1a471637143717031 1 10 (148617386513093) box27686_14_gram918 box27686_14_gram919
private theorem box27686_14_gram917_checked : box27686_14_gram917.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram915_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram917_run box27686_14_gram917_left_eq box27686_14_gram917_right_eq box27686_14_gram918_checked box27686_14_gram919_checked

def box27686_14_gram915 : Tree 12 := .split 1 0x7531 1 7 (-102264373771162) box27686_14_gram916 box27686_14_gram917
private theorem box27686_14_gram915_checked : box27686_14_gram915.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram909_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram915_run box27686_14_gram915_left_eq box27686_14_gram915_right_eq box27686_14_gram916_checked box27686_14_gram917_checked

def box27686_14_gram909 : Tree 12 := .split 3 0xa471a051a341 3 7 (51003243083561) box27686_14_gram910 box27686_14_gram915
private theorem box27686_14_gram909_checked : box27686_14_gram909.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram903_right = true :=
  Tree.checkToFrom_split_eq box27686_14_gram909_run box27686_14_gram909_left_eq box27686_14_gram909_right_eq box27686_14_gram910_checked box27686_14_gram915_checked

def box27686_14_gram903 : Tree 12 := .split 9 0x5041403143714351a94197419173a4715471 1 10 (137029133327610) box27686_14_gram904 box27686_14_gram909
theorem box27686_14_gram903_checked : box27686_14_gram903.checkToFrom row27686Orientation.signs (fun _ => false) box27686_14_gram902_left = true :=
  Tree.checkToFrom_split_eq box27686_14_gram903_run box27686_14_gram903_left_eq box27686_14_gram903_right_eq box27686_14_gram904_checked box27686_14_gram909_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
