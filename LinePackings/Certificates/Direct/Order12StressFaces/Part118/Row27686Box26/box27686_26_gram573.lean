module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_26_gram573_run : box27686_26_gram572_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram572_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram572_left

private def box27686_26_gram573_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram572_left 0 0 1 7 (-106910469005981) false).map Grid.toRows)
private def box27686_26_gram573_left : Option (Grid 12) := box27686_26_gram573_leftRows.map Grid.ofRows
private theorem box27686_26_gram573_left_eq : splitChild? row27686Orientation.signs box27686_26_gram572_left 0 0 1 7 (-106910469005981) false = box27686_26_gram573_left := by decide +kernel

private def box27686_26_gram573_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram572_left 0 0 1 7 (-106910469005981) true).map Grid.toRows)
private def box27686_26_gram573_right : Option (Grid 12) := box27686_26_gram573_rightRows.map Grid.ofRows
private theorem box27686_26_gram573_right_eq : splitChild? row27686Orientation.signs box27686_26_gram572_left 0 0 1 7 (-106910469005981) true = box27686_26_gram573_right := by decide +kernel

private def box27686_26_gram574_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram573_left.bind (run row27686Orientation.signs 20 0x84939073984097408493807380919871847184314031974087a3a0739143a471a371437197417031))).map Grid.toRows)
private def box27686_26_gram574_run0 : Option (Grid 12) := box27686_26_gram574_run0Rows.map Grid.ofRows
private theorem box27686_26_gram574_run0_eq : (box27686_26_gram573_left.bind (run row27686Orientation.signs 20 0x84939073984097408493807380919871847184314031974087a3a0739143a471a371437197417031)) = box27686_26_gram574_run0 := by decide +kernel

private theorem box27686_26_gram574_run : box27686_26_gram573_left.bind (run row27686Orientation.signs 20 0x84939073984097408493807380919871847184314031974087a3a0739143a471a371437197417031) = box27686_26_gram574_run0 :=
  box27686_26_gram574_run0_eq

private def box27686_26_gram574_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram574_run0 0 0 1 10 (129440497827532) false).map Grid.toRows)
private def box27686_26_gram574_left : Option (Grid 12) := box27686_26_gram574_leftRows.map Grid.ofRows
private theorem box27686_26_gram574_left_eq : splitChild? row27686Orientation.signs box27686_26_gram574_run0 0 0 1 10 (129440497827532) false = box27686_26_gram574_left := by decide +kernel

private def box27686_26_gram574_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram574_run0 0 0 1 10 (129440497827532) true).map Grid.toRows)
private def box27686_26_gram574_right : Option (Grid 12) := box27686_26_gram574_rightRows.map Grid.ofRows
private theorem box27686_26_gram574_right_eq : splitChild? row27686Orientation.signs box27686_26_gram574_run0 0 0 1 10 (129440497827532) true = box27686_26_gram574_right := by decide +kernel

private def box27686_26_gram575_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram574_left.bind (run row27686Orientation.signs 28 0xa094a084a9838073a371a3417031a490a94073a884a780a4a09487a390a38793a983a341a041a490a94098409740a094a983a471a371a041))).map Grid.toRows)
private def box27686_26_gram575_run0 : Option (Grid 12) := box27686_26_gram575_run0Rows.map Grid.ofRows
private theorem box27686_26_gram575_run0_eq : (box27686_26_gram574_left.bind (run row27686Orientation.signs 28 0xa094a084a9838073a371a3417031a490a94073a884a780a4a09487a390a38793a983a341a041a490a94098409740a094a983a471a371a041)) = box27686_26_gram575_run0 := by decide +kernel

private theorem box27686_26_gram575_run : box27686_26_gram574_left.bind (run row27686Orientation.signs 28 0xa094a084a9838073a371a3417031a490a94073a884a780a4a09487a390a38793a983a341a041a490a94098409740a094a983a471a371a041) = box27686_26_gram575_run0 :=
  box27686_26_gram575_run0_eq

def box27686_26_gram575 : Tree 12 := .close 28 0xa094a084a9838073a371a3417031a490a94073a884a780a4a09487a390a38793a983a341a041a490a94098409740a094a983a471a371a041
private theorem box27686_26_gram575_checked : box27686_26_gram575.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram574_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram575_run (by decide +kernel)

private def box27686_26_gram576_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram574_right.bind (run row27686Orientation.signs 12 0xa940974087a390a38793a341a041a940a98375a1a471a371))).map Grid.toRows)
private def box27686_26_gram576_run0 : Option (Grid 12) := box27686_26_gram576_run0Rows.map Grid.ofRows
private theorem box27686_26_gram576_run0_eq : (box27686_26_gram574_right.bind (run row27686Orientation.signs 12 0xa940974087a390a38793a341a041a940a98375a1a471a371)) = box27686_26_gram576_run0 := by decide +kernel

private theorem box27686_26_gram576_run : box27686_26_gram574_right.bind (run row27686Orientation.signs 12 0xa940974087a390a38793a341a041a940a98375a1a471a371) = box27686_26_gram576_run0 :=
  box27686_26_gram576_run0_eq

private def box27686_26_gram576_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram576_run0 0 0 3 7 (-21164083243294) false).map Grid.toRows)
private def box27686_26_gram576_left : Option (Grid 12) := box27686_26_gram576_leftRows.map Grid.ofRows
private theorem box27686_26_gram576_left_eq : splitChild? row27686Orientation.signs box27686_26_gram576_run0 0 0 3 7 (-21164083243294) false = box27686_26_gram576_left := by decide +kernel

private def box27686_26_gram576_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram576_run0 0 0 3 7 (-21164083243294) true).map Grid.toRows)
private def box27686_26_gram576_right : Option (Grid 12) := box27686_26_gram576_rightRows.map Grid.ofRows
private theorem box27686_26_gram576_right_eq : splitChild? row27686Orientation.signs box27686_26_gram576_run0 0 0 3 7 (-21164083243294) true = box27686_26_gram576_right := by decide +kernel

private def box27686_26_gram577_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram576_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9a9b8b7a8b2658793b573ba81b3a9b398b198b193b78398735273917381733270a9409740b398b79497a387a390a38793a9839873a073a37153717031))).map Grid.toRows)
private def box27686_26_gram577_run0 : Option (Grid 12) := box27686_26_gram577_run0Rows.map Grid.ofRows
private theorem box27686_26_gram577_run0_eq : (box27686_26_gram576_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9a9b8b7a8b2658793b573ba81b3a9b398b198b193b78398735273917381733270a9409740b398b79497a387a390a38793a9839873a073a37153717031)) = box27686_26_gram577_run0 := by decide +kernel

private def box27686_26_gram577_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram577_run0.bind (run row27686Orientation.signs 4 0x52b6b265b573b273))).map Grid.toRows)
private def box27686_26_gram577_run32 : Option (Grid 12) := box27686_26_gram577_run32Rows.map Grid.ofRows
private theorem box27686_26_gram577_run32_eq : (box27686_26_gram577_run0.bind (run row27686Orientation.signs 4 0x52b6b265b573b273)) = box27686_26_gram577_run32 := by decide +kernel

private theorem box27686_26_gram577_run : box27686_26_gram576_left.bind (run row27686Orientation.signs 36 0x52b6b265b573b273b732b3a9a9b8b7a8b2658793b573ba81b3a9b398b198b193b78398735273917381733270a9409740b398b79497a387a390a38793a9839873a073a37153717031) = box27686_26_gram577_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x52b6b265b573b273b732b3a9a9b8b7a8b2658793b573ba81b3a9b398b198b193b78398735273917381733270a9409740b398b79497a387a390a38793a9839873a073a37153717031 box27686_26_gram577_run0_eq (box27686_26_gram577_run32_eq)

def box27686_26_gram577 : Tree 12 := .close 36 0x52b6b265b573b273b732b3a9a9b8b7a8b2658793b573ba81b3a9b398b198b193b78398735273917381733270a9409740b398b79497a387a390a38793a9839873a073a37153717031
private theorem box27686_26_gram577_checked : box27686_26_gram577.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram576_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram577_run (by decide +kernel)

private def box27686_26_gram578_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram576_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9a9b8b7a8b265b573ba32b732b3a9b375b2658793b7839873b573a27352733270a9409740b3a9b398b79497a387a390a38793a983b7839873a37153717031))).map Grid.toRows)
private def box27686_26_gram578_run0 : Option (Grid 12) := box27686_26_gram578_run0Rows.map Grid.ofRows
private theorem box27686_26_gram578_run0_eq : (box27686_26_gram576_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b3a9a9b8b7a8b265b573ba32b732b3a9b375b2658793b7839873b573a27352733270a9409740b3a9b398b79497a387a390a38793a983b7839873a37153717031)) = box27686_26_gram578_run0 := by decide +kernel

private def box27686_26_gram578_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram578_run0.bind (run row27686Orientation.signs 5 0x52b6b265b573b273b732))).map Grid.toRows)
private def box27686_26_gram578_run32 : Option (Grid 12) := box27686_26_gram578_run32Rows.map Grid.ofRows
private theorem box27686_26_gram578_run32_eq : (box27686_26_gram578_run0.bind (run row27686Orientation.signs 5 0x52b6b265b573b273b732)) = box27686_26_gram578_run32 := by decide +kernel

private theorem box27686_26_gram578_run : box27686_26_gram576_right.bind (run row27686Orientation.signs 37 0x52b6b265b573b273b732b3a9a9b8b7a8b265b573ba32b732b3a9b375b2658793b7839873b573a27352733270a9409740b3a9b398b79497a387a390a38793a983b7839873a37153717031) = box27686_26_gram578_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52b6b265b573b273b732b3a9a9b8b7a8b265b573ba32b732b3a9b375b2658793b7839873b573a27352733270a9409740b3a9b398b79497a387a390a38793a983b7839873a37153717031 box27686_26_gram578_run0_eq (box27686_26_gram578_run32_eq)

def box27686_26_gram578 : Tree 12 := .close 37 0x52b6b265b573b273b732b3a9a9b8b7a8b265b573ba32b732b3a9b375b2658793b7839873b573a27352733270a9409740b3a9b398b79497a387a390a38793a983b7839873a37153717031
private theorem box27686_26_gram578_checked : box27686_26_gram578.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram576_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram578_run (by decide +kernel)

def box27686_26_gram576 : Tree 12 := .split 12 0xa940974087a390a38793a341a041a940a98375a1a471a371 3 7 (-21164083243294) box27686_26_gram577 box27686_26_gram578
private theorem box27686_26_gram576_checked : box27686_26_gram576.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram574_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram576_run box27686_26_gram576_left_eq box27686_26_gram576_right_eq box27686_26_gram577_checked box27686_26_gram578_checked

def box27686_26_gram574 : Tree 12 := .split 20 0x84939073984097408493807380919871847184314031974087a3a0739143a471a371437197417031 1 10 (129440497827532) box27686_26_gram575 box27686_26_gram576
private theorem box27686_26_gram574_checked : box27686_26_gram574.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram573_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram574_run box27686_26_gram574_left_eq box27686_26_gram574_right_eq box27686_26_gram575_checked box27686_26_gram576_checked

private def box27686_26_gram579_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram573_right.bind (run row27686Orientation.signs 14 0x849380738471974198318431403187a39143a072a471a37143717031))).map Grid.toRows)
private def box27686_26_gram579_run0 : Option (Grid 12) := box27686_26_gram579_run0Rows.map Grid.ofRows
private theorem box27686_26_gram579_run0_eq : (box27686_26_gram573_right.bind (run row27686Orientation.signs 14 0x849380738471974198318431403187a39143a072a471a37143717031)) = box27686_26_gram579_run0 := by decide +kernel

private theorem box27686_26_gram579_run : box27686_26_gram573_right.bind (run row27686Orientation.signs 14 0x849380738471974198318431403187a39143a072a471a37143717031) = box27686_26_gram579_run0 :=
  box27686_26_gram579_run0_eq

private def box27686_26_gram579_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram579_run0 0 0 1 10 (129440497827532) false).map Grid.toRows)
private def box27686_26_gram579_left : Option (Grid 12) := box27686_26_gram579_leftRows.map Grid.ofRows
private theorem box27686_26_gram579_left_eq : splitChild? row27686Orientation.signs box27686_26_gram579_run0 0 0 1 10 (129440497827532) false = box27686_26_gram579_left := by decide +kernel

private def box27686_26_gram579_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram579_run0 0 0 1 10 (129440497827532) true).map Grid.toRows)
private def box27686_26_gram579_right : Option (Grid 12) := box27686_26_gram579_rightRows.map Grid.ofRows
private theorem box27686_26_gram579_right_eq : splitChild? row27686Orientation.signs box27686_26_gram579_run0 0 0 1 10 (129440497827532) true = box27686_26_gram579_right := by decide +kernel

private def box27686_26_gram580_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram579_left.bind (run row27686Orientation.signs 32 0xb265b573b792b7a8b265b573ba81b781b398b19892a38793b1939873a273527391733270974070515041503192a0a9409140b398b79497a3a983987354715371a041a9409840974087a380a3a983a27375a1a471a371a0419840))).map Grid.toRows)
private def box27686_26_gram580_run0 : Option (Grid 12) := box27686_26_gram580_run0Rows.map Grid.ofRows
private theorem box27686_26_gram580_run0_eq : (box27686_26_gram579_left.bind (run row27686Orientation.signs 32 0xb265b573b792b7a8b265b573ba81b781b398b19892a38793b1939873a273527391733270974070515041503192a0a9409140b398b79497a3a983987354715371a041a9409840974087a380a3a983a27375a1a471a371a0419840)) = box27686_26_gram580_run0 := by decide +kernel

private def box27686_26_gram580_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram580_run0.bind (run row27686Orientation.signs 13 0xb265b573b792b7a8b265b573ba81b781b398b19892a38793b193))).map Grid.toRows)
private def box27686_26_gram580_run32 : Option (Grid 12) := box27686_26_gram580_run32Rows.map Grid.ofRows
private theorem box27686_26_gram580_run32_eq : (box27686_26_gram580_run0.bind (run row27686Orientation.signs 13 0xb265b573b792b7a8b265b573ba81b781b398b19892a38793b193)) = box27686_26_gram580_run32 := by decide +kernel

private theorem box27686_26_gram580_run : box27686_26_gram579_left.bind (run row27686Orientation.signs 45 0xb265b573b792b7a8b265b573ba81b781b398b19892a38793b1939873a273527391733270974070515041503192a0a9409140b398b79497a3a983987354715371a041a9409840974087a380a3a983a27375a1a471a371a0419840) = box27686_26_gram580_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xb265b573b792b7a8b265b573ba81b781b398b19892a38793b1939873a273527391733270974070515041503192a0a9409140b398b79497a3a983987354715371a041a9409840974087a380a3a983a27375a1a471a371a0419840 box27686_26_gram580_run0_eq (box27686_26_gram580_run32_eq)

private def box27686_26_gram580_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram580_run32 0 0 3 7 (-21164083243294) false).map Grid.toRows)
private def box27686_26_gram580_left : Option (Grid 12) := box27686_26_gram580_leftRows.map Grid.ofRows
private theorem box27686_26_gram580_left_eq : splitChild? row27686Orientation.signs box27686_26_gram580_run32 0 0 3 7 (-21164083243294) false = box27686_26_gram580_left := by decide +kernel

private def box27686_26_gram580_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram580_run32 0 0 3 7 (-21164083243294) true).map Grid.toRows)
private def box27686_26_gram580_right : Option (Grid 12) := box27686_26_gram580_rightRows.map Grid.ofRows
private theorem box27686_26_gram580_right_eq : splitChild? row27686Orientation.signs box27686_26_gram580_run32 0 0 3 7 (-21164083243294) true = box27686_26_gram580_right := by decide +kernel

private def box27686_26_gram581_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram580_left.bind (run row27686Orientation.signs 25 0x85b995b89873b57395738573b732857132709740b3a9b7a8b26587a390a38793a983b5735273b792b352a371537170313270))).map Grid.toRows)
private def box27686_26_gram581_run0 : Option (Grid 12) := box27686_26_gram581_run0Rows.map Grid.ofRows
private theorem box27686_26_gram581_run0_eq : (box27686_26_gram580_left.bind (run row27686Orientation.signs 25 0x85b995b89873b57395738573b732857132709740b3a9b7a8b26587a390a38793a983b5735273b792b352a371537170313270)) = box27686_26_gram581_run0 := by decide +kernel

private theorem box27686_26_gram581_run : box27686_26_gram580_left.bind (run row27686Orientation.signs 25 0x85b995b89873b57395738573b732857132709740b3a9b7a8b26587a390a38793a983b5735273b792b352a371537170313270) = box27686_26_gram581_run0 :=
  box27686_26_gram581_run0_eq

def box27686_26_gram581 : Tree 12 := .close 25 0x85b995b89873b57395738573b732857132709740b3a9b7a8b26587a390a38793a983b5735273b792b352a371537170313270
private theorem box27686_26_gram581_checked : box27686_26_gram581.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram580_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram581_run (by decide +kernel)

private def box27686_26_gram582_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram580_right.bind (run row27686Orientation.signs 25 0x21b8b175b265b57382735273b17381732173b352b7323270b7a8b398b26587a387939873b5735273b792b352a37170313270))).map Grid.toRows)
private def box27686_26_gram582_run0 : Option (Grid 12) := box27686_26_gram582_run0Rows.map Grid.ofRows
private theorem box27686_26_gram582_run0_eq : (box27686_26_gram580_right.bind (run row27686Orientation.signs 25 0x21b8b175b265b57382735273b17381732173b352b7323270b7a8b398b26587a387939873b5735273b792b352a37170313270)) = box27686_26_gram582_run0 := by decide +kernel

private theorem box27686_26_gram582_run : box27686_26_gram580_right.bind (run row27686Orientation.signs 25 0x21b8b175b265b57382735273b17381732173b352b7323270b7a8b398b26587a387939873b5735273b792b352a37170313270) = box27686_26_gram582_run0 :=
  box27686_26_gram582_run0_eq

def box27686_26_gram582 : Tree 12 := .close 25 0x21b8b175b265b57382735273b17381732173b352b7323270b7a8b398b26587a387939873b5735273b792b352a37170313270
private theorem box27686_26_gram582_checked : box27686_26_gram582.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram580_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram582_run (by decide +kernel)

def box27686_26_gram580 : Tree 12 := .split 45 0xb265b573b792b7a8b265b573ba81b781b398b19892a38793b1939873a273527391733270974070515041503192a0a9409140b398b79497a3a983987354715371a041a9409840974087a380a3a983a27375a1a471a371a0419840 3 7 (-21164083243294) box27686_26_gram581 box27686_26_gram582
private theorem box27686_26_gram580_checked : box27686_26_gram580.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram579_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram580_run box27686_26_gram580_left_eq box27686_26_gram580_right_eq box27686_26_gram581_checked box27686_26_gram582_checked

private def box27686_26_gram583_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram579_right.bind (run row27686Orientation.signs 7 0x5371984080a3849375a1a0419840))).map Grid.toRows)
private def box27686_26_gram583_run0 : Option (Grid 12) := box27686_26_gram583_run0Rows.map Grid.ofRows
private theorem box27686_26_gram583_run0_eq : (box27686_26_gram579_right.bind (run row27686Orientation.signs 7 0x5371984080a3849375a1a0419840)) = box27686_26_gram583_run0 := by decide +kernel

private theorem box27686_26_gram583_run : box27686_26_gram579_right.bind (run row27686Orientation.signs 7 0x5371984080a3849375a1a0419840) = box27686_26_gram583_run0 :=
  box27686_26_gram583_run0_eq

private def box27686_26_gram583_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram583_run0 0 0 3 7 (-21164083243294) false).map Grid.toRows)
private def box27686_26_gram583_left : Option (Grid 12) := box27686_26_gram583_leftRows.map Grid.ofRows
private theorem box27686_26_gram583_left_eq : splitChild? row27686Orientation.signs box27686_26_gram583_run0 0 0 3 7 (-21164083243294) false = box27686_26_gram583_left := by decide +kernel

private def box27686_26_gram583_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram583_run0 0 0 3 7 (-21164083243294) true).map Grid.toRows)
private def box27686_26_gram583_right : Option (Grid 12) := box27686_26_gram583_rightRows.map Grid.ofRows
private theorem box27686_26_gram583_right_eq : splitChild? row27686Orientation.signs box27686_26_gram583_run0 0 0 3 7 (-21164083243294) true = box27686_26_gram583_right := by decide +kernel

private def box27686_26_gram584_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram583_left.bind (run row27686Orientation.signs 32 0x43b9b375b793b375b732b265b573b792b352973192a09140b26592a3b573a940a9b8b7a8ba81b198b193b783908381738091b39887939873917397409140a2735273807390434031327087a3a371537143717031))).map Grid.toRows)
private def box27686_26_gram584_run0 : Option (Grid 12) := box27686_26_gram584_run0Rows.map Grid.ofRows
private theorem box27686_26_gram584_run0_eq : (box27686_26_gram583_left.bind (run row27686Orientation.signs 32 0x43b9b375b793b375b732b265b573b792b352973192a09140b26592a3b573a940a9b8b7a8ba81b198b193b783908381738091b39887939873917397409140a2735273807390434031327087a3a371537143717031)) = box27686_26_gram584_run0 := by decide +kernel

private def box27686_26_gram584_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram584_run0.bind (run row27686Orientation.signs 10 0x43b9b375b793b375b732b265b573b792b3529731))).map Grid.toRows)
private def box27686_26_gram584_run32 : Option (Grid 12) := box27686_26_gram584_run32Rows.map Grid.ofRows
private theorem box27686_26_gram584_run32_eq : (box27686_26_gram584_run0.bind (run row27686Orientation.signs 10 0x43b9b375b793b375b732b265b573b792b3529731)) = box27686_26_gram584_run32 := by decide +kernel

private theorem box27686_26_gram584_run : box27686_26_gram583_left.bind (run row27686Orientation.signs 42 0x43b9b375b793b375b732b265b573b792b352973192a09140b26592a3b573a940a9b8b7a8ba81b198b193b783908381738091b39887939873917397409140a2735273807390434031327087a3a371537143717031) = box27686_26_gram584_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x43b9b375b793b375b732b265b573b792b352973192a09140b26592a3b573a940a9b8b7a8ba81b198b193b783908381738091b39887939873917397409140a2735273807390434031327087a3a371537143717031 box27686_26_gram584_run0_eq (box27686_26_gram584_run32_eq)

def box27686_26_gram584 : Tree 12 := .close 42 0x43b9b375b793b375b732b265b573b792b352973192a09140b26592a3b573a940a9b8b7a8ba81b198b193b783908381738091b39887939873917397409140a2735273807390434031327087a3a371537143717031
private theorem box27686_26_gram584_checked : box27686_26_gram584.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram583_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram584_run (by decide +kernel)

private def box27686_26_gram585_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram583_right.bind (run row27686Orientation.signs 17 0x7632b78363526320b39887939873527360523270974087a352735073a37170313270))).map Grid.toRows)
private def box27686_26_gram585_run0 : Option (Grid 12) := box27686_26_gram585_run0Rows.map Grid.ofRows
private theorem box27686_26_gram585_run0_eq : (box27686_26_gram583_right.bind (run row27686Orientation.signs 17 0x7632b78363526320b39887939873527360523270974087a352735073a37170313270)) = box27686_26_gram585_run0 := by decide +kernel

private theorem box27686_26_gram585_run : box27686_26_gram583_right.bind (run row27686Orientation.signs 17 0x7632b78363526320b39887939873527360523270974087a352735073a37170313270) = box27686_26_gram585_run0 :=
  box27686_26_gram585_run0_eq

private def box27686_26_gram585_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram585_run0 0 0 1 7 (-101251313512863) false).map Grid.toRows)
private def box27686_26_gram585_left : Option (Grid 12) := box27686_26_gram585_leftRows.map Grid.ofRows
private theorem box27686_26_gram585_left_eq : splitChild? row27686Orientation.signs box27686_26_gram585_run0 0 0 1 7 (-101251313512863) false = box27686_26_gram585_left := by decide +kernel

private def box27686_26_gram585_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram585_run0 0 0 1 7 (-101251313512863) true).map Grid.toRows)
private def box27686_26_gram585_right : Option (Grid 12) := box27686_26_gram585_rightRows.map Grid.ofRows
private theorem box27686_26_gram585_right_eq : splitChild? row27686Orientation.signs box27686_26_gram585_run0 0 0 1 7 (-101251313512863) true = box27686_26_gram585_right := by decide +kernel

private def box27686_26_gram586_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram585_left.bind (run row27686Orientation.signs 16 0x85b995b8b5989873b573957385739740b79497a387a395a3a9838571a3717031))).map Grid.toRows)
private def box27686_26_gram586_run0 : Option (Grid 12) := box27686_26_gram586_run0Rows.map Grid.ofRows
private theorem box27686_26_gram586_run0_eq : (box27686_26_gram585_left.bind (run row27686Orientation.signs 16 0x85b995b8b5989873b573957385739740b79497a387a395a3a9838571a3717031)) = box27686_26_gram586_run0 := by decide +kernel

private theorem box27686_26_gram586_run : box27686_26_gram585_left.bind (run row27686Orientation.signs 16 0x85b995b8b5989873b573957385739740b79497a387a395a3a9838571a3717031) = box27686_26_gram586_run0 :=
  box27686_26_gram586_run0_eq

def box27686_26_gram586 : Tree 12 := .close 16 0x85b995b8b5989873b573957385739740b79497a387a395a3a9838571a3717031
private theorem box27686_26_gram586_checked : box27686_26_gram586.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram585_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram586_run (by decide +kernel)

private def box27686_26_gram587_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram585_right.bind (run row27686Orientation.signs 29 0x85b9b59895b696a39873b57395738573635296a185713270a940974061a5a675b79497a387a3a983a6539143635275a1a3716371537143717031))).map Grid.toRows)
private def box27686_26_gram587_run0 : Option (Grid 12) := box27686_26_gram587_run0Rows.map Grid.ofRows
private theorem box27686_26_gram587_run0_eq : (box27686_26_gram585_right.bind (run row27686Orientation.signs 29 0x85b9b59895b696a39873b57395738573635296a185713270a940974061a5a675b79497a387a3a983a6539143635275a1a3716371537143717031)) = box27686_26_gram587_run0 := by decide +kernel

private theorem box27686_26_gram587_run : box27686_26_gram585_right.bind (run row27686Orientation.signs 29 0x85b9b59895b696a39873b57395738573635296a185713270a940974061a5a675b79497a387a3a983a6539143635275a1a3716371537143717031) = box27686_26_gram587_run0 :=
  box27686_26_gram587_run0_eq

def box27686_26_gram587 : Tree 12 := .close 29 0x85b9b59895b696a39873b57395738573635296a185713270a940974061a5a675b79497a387a3a983a6539143635275a1a3716371537143717031
private theorem box27686_26_gram587_checked : box27686_26_gram587.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram585_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram587_run (by decide +kernel)

def box27686_26_gram585 : Tree 12 := .split 17 0x7632b78363526320b39887939873527360523270974087a352735073a37170313270 1 7 (-101251313512863) box27686_26_gram586 box27686_26_gram587
private theorem box27686_26_gram585_checked : box27686_26_gram585.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram583_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram585_run box27686_26_gram585_left_eq box27686_26_gram585_right_eq box27686_26_gram586_checked box27686_26_gram587_checked

def box27686_26_gram583 : Tree 12 := .split 7 0x5371984080a3849375a1a0419840 3 7 (-21164083243294) box27686_26_gram584 box27686_26_gram585
private theorem box27686_26_gram583_checked : box27686_26_gram583.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram579_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram583_run box27686_26_gram583_left_eq box27686_26_gram583_right_eq box27686_26_gram584_checked box27686_26_gram585_checked

def box27686_26_gram579 : Tree 12 := .split 14 0x849380738471974198318431403187a39143a072a471a37143717031 1 10 (129440497827532) box27686_26_gram580 box27686_26_gram583
private theorem box27686_26_gram579_checked : box27686_26_gram579.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram573_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram579_run box27686_26_gram579_left_eq box27686_26_gram579_right_eq box27686_26_gram580_checked box27686_26_gram583_checked

def box27686_26_gram573 : Tree 12 := .split 0 0x0 1 7 (-106910469005981) box27686_26_gram574 box27686_26_gram579
theorem box27686_26_gram573_checked : box27686_26_gram573.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram572_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram573_run box27686_26_gram573_left_eq box27686_26_gram573_right_eq box27686_26_gram574_checked box27686_26_gram579_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
