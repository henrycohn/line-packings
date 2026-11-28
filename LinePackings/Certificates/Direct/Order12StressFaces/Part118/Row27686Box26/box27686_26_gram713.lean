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
private theorem box27686_26_gram713_run : box27686_26_gram712_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram712_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram712_left

private def box27686_26_gram713_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram712_left 0 0 3 7 (8315320747142) false).map Grid.toRows)
private def box27686_26_gram713_left : Option (Grid 12) := box27686_26_gram713_leftRows.map Grid.ofRows
private theorem box27686_26_gram713_left_eq : splitChild? row27686Orientation.signs box27686_26_gram712_left 0 0 3 7 (8315320747142) false = box27686_26_gram713_left := by decide +kernel

private def box27686_26_gram713_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram712_left 0 0 3 7 (8315320747142) true).map Grid.toRows)
private def box27686_26_gram713_right : Option (Grid 12) := box27686_26_gram713_rightRows.map Grid.ofRows
private theorem box27686_26_gram713_right_eq : splitChild? row27686Orientation.signs box27686_26_gram712_left 0 0 3 7 (8315320747142) true = box27686_26_gram713_right := by decide +kernel

private def box27686_26_gram714_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram713_left.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_26_gram714_run0 : Option (Grid 12) := box27686_26_gram714_run0Rows.map Grid.ofRows
private theorem box27686_26_gram714_run0_eq : (box27686_26_gram713_left.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_26_gram714_run0 := by decide +kernel

private theorem box27686_26_gram714_run : box27686_26_gram713_left.bind (run row27686Orientation.signs 2 0x91434371) = box27686_26_gram714_run0 :=
  box27686_26_gram714_run0_eq

private def box27686_26_gram714_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram714_run0 0 0 1 7 (-106910469005981) false).map Grid.toRows)
private def box27686_26_gram714_left : Option (Grid 12) := box27686_26_gram714_leftRows.map Grid.ofRows
private theorem box27686_26_gram714_left_eq : splitChild? row27686Orientation.signs box27686_26_gram714_run0 0 0 1 7 (-106910469005981) false = box27686_26_gram714_left := by decide +kernel

private def box27686_26_gram714_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram714_run0 0 0 1 7 (-106910469005981) true).map Grid.toRows)
private def box27686_26_gram714_right : Option (Grid 12) := box27686_26_gram714_rightRows.map Grid.ofRows
private theorem box27686_26_gram714_right_eq : splitChild? row27686Orientation.signs box27686_26_gram714_run0 0 0 1 7 (-106910469005981) true = box27686_26_gram714_right := by decide +kernel

private def box27686_26_gram715_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram714_left.bind (run row27686Orientation.signs 21 0x8493984084938471984084a78793849380739871974087a32173a34140313270a471a371437197417031))).map Grid.toRows)
private def box27686_26_gram715_run0 : Option (Grid 12) := box27686_26_gram715_run0Rows.map Grid.ofRows
private theorem box27686_26_gram715_run0_eq : (box27686_26_gram714_left.bind (run row27686Orientation.signs 21 0x8493984084938471984084a78793849380739871974087a32173a34140313270a471a371437197417031)) = box27686_26_gram715_run0 := by decide +kernel

private theorem box27686_26_gram715_run : box27686_26_gram714_left.bind (run row27686Orientation.signs 21 0x8493984084938471984084a78793849380739871974087a32173a34140313270a471a371437197417031) = box27686_26_gram715_run0 :=
  box27686_26_gram715_run0_eq

private def box27686_26_gram715_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram715_run0 0 0 1 10 (129440497827532) false).map Grid.toRows)
private def box27686_26_gram715_left : Option (Grid 12) := box27686_26_gram715_leftRows.map Grid.ofRows
private theorem box27686_26_gram715_left_eq : splitChild? row27686Orientation.signs box27686_26_gram715_run0 0 0 1 10 (129440497827532) false = box27686_26_gram715_left := by decide +kernel

private def box27686_26_gram715_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram715_run0 0 0 1 10 (129440497827532) true).map Grid.toRows)
private def box27686_26_gram715_right : Option (Grid 12) := box27686_26_gram715_rightRows.map Grid.ofRows
private theorem box27686_26_gram715_right_eq : splitChild? row27686Orientation.signs box27686_26_gram715_run0 0 0 1 10 (129440497827532) true = box27686_26_gram715_right := by decide +kernel

private def box27686_26_gram716_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram715_left.bind (run row27686Orientation.signs 9 0x40a880a4a09480a3a983a073a471a371a341))).map Grid.toRows)
private def box27686_26_gram716_run0 : Option (Grid 12) := box27686_26_gram716_run0Rows.map Grid.ofRows
private theorem box27686_26_gram716_run0_eq : (box27686_26_gram715_left.bind (run row27686Orientation.signs 9 0x40a880a4a09480a3a983a073a471a371a341)) = box27686_26_gram716_run0 := by decide +kernel

private theorem box27686_26_gram716_run : box27686_26_gram715_left.bind (run row27686Orientation.signs 9 0x40a880a4a09480a3a983a073a471a371a341) = box27686_26_gram716_run0 :=
  box27686_26_gram716_run0_eq

def box27686_26_gram716 : Tree 12 := .close 9 0x40a880a4a09480a3a983a073a471a371a341
private theorem box27686_26_gram716_checked : box27686_26_gram716.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram715_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram716_run (by decide +kernel)

private def box27686_26_gram717_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram715_right.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273b732b3a9a9b8b7a852b6b265ba73b573b273b732b7a852b6b375b265ba73b573b732b3a9b7a8b265b573b792ba81a940b265b573b781b7a8b19881739073ba81b3a9b1988793b193987392a0a9409740b39898739073a0515031917497a387a392a3a983a2735273917350735371a341a940a98375a1a471a051a041))).map Grid.toRows)
private def box27686_26_gram717_run0 : Option (Grid 12) := box27686_26_gram717_run0Rows.map Grid.ofRows
private theorem box27686_26_gram717_run0_eq : (box27686_26_gram715_right.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273b732b3a9a9b8b7a852b6b265ba73b573b273b732b7a852b6b375b265ba73b573b732b3a9b7a8b265b573b792ba81a940b265b573b781b7a8b19881739073ba81b3a9b1988793b193987392a0a9409740b39898739073a0515031917497a387a392a3a983a2735273917350735371a341a940a98375a1a471a051a041)) = box27686_26_gram717_run0 := by decide +kernel

private def box27686_26_gram717_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram717_run0.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273b732b3a9a9b8b7a852b6b265ba73b573b273b732b7a852b6b375b265ba73b573b732b3a9b7a8b265b573b792ba81a940b265b573b781b7a8b1988173))).map Grid.toRows)
private def box27686_26_gram717_run32 : Option (Grid 12) := box27686_26_gram717_run32Rows.map Grid.ofRows
private theorem box27686_26_gram717_run32_eq : (box27686_26_gram717_run0.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b573b273b732b3a9a9b8b7a852b6b265ba73b573b273b732b7a852b6b375b265ba73b573b732b3a9b7a8b265b573b792ba81a940b265b573b781b7a8b1988173)) = box27686_26_gram717_run32 := by decide +kernel

private def box27686_26_gram717_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram717_run32.bind (run row27686Orientation.signs 4 0xa152a25152b6b265))).map Grid.toRows)
private def box27686_26_gram717_run64 : Option (Grid 12) := box27686_26_gram717_run64Rows.map Grid.ofRows
private theorem box27686_26_gram717_run64_eq : (box27686_26_gram717_run32.bind (run row27686Orientation.signs 4 0xa152a25152b6b265)) = box27686_26_gram717_run64 := by decide +kernel

private theorem box27686_26_gram717_run : box27686_26_gram715_right.bind (run row27686Orientation.signs 68 0xa152a25152b6b265b573b273b732b3a9a9b8b7a852b6b265ba73b573b273b732b7a852b6b375b265ba73b573b732b3a9b7a8b265b573b792ba81a940b265b573b781b7a8b19881739073ba81b3a9b1988793b193987392a0a9409740b39898739073a0515031917497a387a392a3a983a2735273917350735371a341a940a98375a1a471a051a041) = box27686_26_gram717_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0xa152a25152b6b265b573b273b732b3a9a9b8b7a852b6b265ba73b573b273b732b7a852b6b375b265ba73b573b732b3a9b7a8b265b573b792ba81a940b265b573b781b7a8b19881739073ba81b3a9b1988793b193987392a0a9409740b39898739073a0515031917497a387a392a3a983a2735273917350735371a341a940a98375a1a471a051a041 box27686_26_gram717_run0_eq (run_from_eq row27686Orientation.signs 32 4 0xa152a25152b6b265b573b273b732b3a9a9b8b7a852b6b265ba73b573b273b732b7a852b6b375b265ba73b573b732b3a9b7a8b265b573b792ba81a940b265b573b781b7a8b1988173 box27686_26_gram717_run32_eq (box27686_26_gram717_run64_eq))

def box27686_26_gram717 : Tree 12 := .close 68 0xa152a25152b6b265b573b273b732b3a9a9b8b7a852b6b265ba73b573b273b732b7a852b6b375b265ba73b573b732b3a9b7a8b265b573b792ba81a940b265b573b781b7a8b19881739073ba81b3a9b1988793b193987392a0a9409740b39898739073a0515031917497a387a392a3a983a2735273917350735371a341a940a98375a1a471a051a041
private theorem box27686_26_gram717_checked : box27686_26_gram717.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram715_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram717_run (by decide +kernel)

def box27686_26_gram715 : Tree 12 := .split 21 0x8493984084938471984084a78793849380739871974087a32173a34140313270a471a371437197417031 1 10 (129440497827532) box27686_26_gram716 box27686_26_gram717
private theorem box27686_26_gram715_checked : box27686_26_gram715.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram714_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram715_run box27686_26_gram715_left_eq box27686_26_gram715_right_eq box27686_26_gram716_checked box27686_26_gram717_checked

private def box27686_26_gram718_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram714_right.bind (run row27686Orientation.signs 7 0x973140319143a471a37143717031))).map Grid.toRows)
private def box27686_26_gram718_run0 : Option (Grid 12) := box27686_26_gram718_run0Rows.map Grid.ofRows
private theorem box27686_26_gram718_run0_eq : (box27686_26_gram714_right.bind (run row27686Orientation.signs 7 0x973140319143a471a37143717031)) = box27686_26_gram718_run0 := by decide +kernel

private theorem box27686_26_gram718_run : box27686_26_gram714_right.bind (run row27686Orientation.signs 7 0x973140319143a471a37143717031) = box27686_26_gram718_run0 :=
  box27686_26_gram718_run0_eq

private def box27686_26_gram718_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram718_run0 0 0 1 10 (129440497827532) false).map Grid.toRows)
private def box27686_26_gram718_left : Option (Grid 12) := box27686_26_gram718_leftRows.map Grid.ofRows
private theorem box27686_26_gram718_left_eq : splitChild? row27686Orientation.signs box27686_26_gram718_run0 0 0 1 10 (129440497827532) false = box27686_26_gram718_left := by decide +kernel

private def box27686_26_gram718_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram718_run0 0 0 1 10 (129440497827532) true).map Grid.toRows)
private def box27686_26_gram718_right : Option (Grid 12) := box27686_26_gram718_rightRows.map Grid.ofRows
private theorem box27686_26_gram718_right_eq : splitChild? row27686Orientation.signs box27686_26_gram718_run0 0 0 1 10 (129440497827532) true = box27686_26_gram718_right := by decide +kernel

private def box27686_26_gram719_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram718_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b7a8b398b26598a387a3a983b5735273ba81b7818741a341a4903270a940b398b198b79498a390a3b1938173a091a940b398917487938493a98397839873a07398715371a341974087a375a1a471a371a341))).map Grid.toRows)
private def box27686_26_gram719_run0 : Option (Grid 12) := box27686_26_gram719_run0Rows.map Grid.ofRows
private theorem box27686_26_gram719_run0_eq : (box27686_26_gram718_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b732b7a8b398b26598a387a3a983b5735273ba81b7818741a341a4903270a940b398b198b79498a390a3b1938173a091a940b398917487938493a98397839873a07398715371a341974087a375a1a471a371a341)) = box27686_26_gram719_run0 := by decide +kernel

private def box27686_26_gram719_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram719_run0.bind (run row27686Orientation.signs 14 0x52b6b265b573b273b732b7a8b398b26598a387a3a983b5735273ba81))).map Grid.toRows)
private def box27686_26_gram719_run32 : Option (Grid 12) := box27686_26_gram719_run32Rows.map Grid.ofRows
private theorem box27686_26_gram719_run32_eq : (box27686_26_gram719_run0.bind (run row27686Orientation.signs 14 0x52b6b265b573b273b732b7a8b398b26598a387a3a983b5735273ba81)) = box27686_26_gram719_run32 := by decide +kernel

private theorem box27686_26_gram719_run : box27686_26_gram718_left.bind (run row27686Orientation.signs 46 0x52b6b265b573b273b732b7a8b398b26598a387a3a983b5735273ba81b7818741a341a4903270a940b398b198b79498a390a3b1938173a091a940b398917487938493a98397839873a07398715371a341974087a375a1a471a371a341) = box27686_26_gram719_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x52b6b265b573b273b732b7a8b398b26598a387a3a983b5735273ba81b7818741a341a4903270a940b398b198b79498a390a3b1938173a091a940b398917487938493a98397839873a07398715371a341974087a375a1a471a371a341 box27686_26_gram719_run0_eq (box27686_26_gram719_run32_eq)

def box27686_26_gram719 : Tree 12 := .close 46 0x52b6b265b573b273b732b7a8b398b26598a387a3a983b5735273ba81b7818741a341a4903270a940b398b198b79498a390a3b1938173a091a940b398917487938493a98397839873a07398715371a341974087a375a1a471a371a341
private theorem box27686_26_gram719_checked : box27686_26_gram719.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram718_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram719_run (by decide +kernel)

private def box27686_26_gram720_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram718_right.bind (run row27686Orientation.signs 15 0x984084718793849380739871a3419740914084a787a387a175a1a471a341))).map Grid.toRows)
private def box27686_26_gram720_run0 : Option (Grid 12) := box27686_26_gram720_run0Rows.map Grid.ofRows
private theorem box27686_26_gram720_run0_eq : (box27686_26_gram718_right.bind (run row27686Orientation.signs 15 0x984084718793849380739871a3419740914084a787a387a175a1a471a341)) = box27686_26_gram720_run0 := by decide +kernel

private theorem box27686_26_gram720_run : box27686_26_gram718_right.bind (run row27686Orientation.signs 15 0x984084718793849380739871a3419740914084a787a387a175a1a471a341) = box27686_26_gram720_run0 :=
  box27686_26_gram720_run0_eq

private def box27686_26_gram720_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram720_run0 0 0 3 7 (2419439949055) false).map Grid.toRows)
private def box27686_26_gram720_left : Option (Grid 12) := box27686_26_gram720_leftRows.map Grid.ofRows
private theorem box27686_26_gram720_left_eq : splitChild? row27686Orientation.signs box27686_26_gram720_run0 0 0 3 7 (2419439949055) false = box27686_26_gram720_left := by decide +kernel

private def box27686_26_gram720_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram720_run0 0 0 3 7 (2419439949055) true).map Grid.toRows)
private def box27686_26_gram720_right : Option (Grid 12) := box27686_26_gram720_rightRows.map Grid.ofRows
private theorem box27686_26_gram720_right_eq : splitChild? row27686Orientation.signs box27686_26_gram720_run0 0 0 3 7 (2419439949055) true = box27686_26_gram720_right := by decide +kernel

private def box27686_26_gram721_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram720_left.bind (run row27686Orientation.signs 32 0xb253b382b56282b1b281b175b265b573b732b7a8b265b184b573b792ba81b398b198b265b1939873b57382739173817392a09740b398b79497a387a392a390a38793b7839873a2735273a3413270a940974087a38793a9832173a073a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram721_run0 : Option (Grid 12) := box27686_26_gram721_run0Rows.map Grid.ofRows
private theorem box27686_26_gram721_run0_eq : (box27686_26_gram720_left.bind (run row27686Orientation.signs 32 0xb253b382b56282b1b281b175b265b573b732b7a8b265b184b573b792ba81b398b198b265b1939873b57382739173817392a09740b398b79497a387a392a390a38793b7839873a2735273a3413270a940974087a38793a9832173a073a3715371437170313270)) = box27686_26_gram721_run0 := by decide +kernel

private def box27686_26_gram721_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram721_run0.bind (run row27686Orientation.signs 19 0xb253b382b56282b1b281b175b265b573b732b7a8b265b184b573b792ba81b398b198b265b193))).map Grid.toRows)
private def box27686_26_gram721_run32 : Option (Grid 12) := box27686_26_gram721_run32Rows.map Grid.ofRows
private theorem box27686_26_gram721_run32_eq : (box27686_26_gram721_run0.bind (run row27686Orientation.signs 19 0xb253b382b56282b1b281b175b265b573b732b7a8b265b184b573b792ba81b398b198b265b193)) = box27686_26_gram721_run32 := by decide +kernel

private theorem box27686_26_gram721_run : box27686_26_gram720_left.bind (run row27686Orientation.signs 51 0xb253b382b56282b1b281b175b265b573b732b7a8b265b184b573b792ba81b398b198b265b1939873b57382739173817392a09740b398b79497a387a392a390a38793b7839873a2735273a3413270a940974087a38793a9832173a073a3715371437170313270) = box27686_26_gram721_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0xb253b382b56282b1b281b175b265b573b732b7a8b265b184b573b792ba81b398b198b265b1939873b57382739173817392a09740b398b79497a387a392a390a38793b7839873a2735273a3413270a940974087a38793a9832173a073a3715371437170313270 box27686_26_gram721_run0_eq (box27686_26_gram721_run32_eq)

def box27686_26_gram721 : Tree 12 := .close 51 0xb253b382b56282b1b281b175b265b573b732b7a8b265b184b573b792ba81b398b198b265b1939873b57382739173817392a09740b398b79497a387a392a390a38793b7839873a2735273a3413270a940974087a38793a9832173a073a3715371437170313270
private theorem box27686_26_gram721_checked : box27686_26_gram721.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram720_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram721_run (by decide +kernel)

private def box27686_26_gram722_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram720_right.bind (run row27686Orientation.signs 32 0xb753b562b732b7a8b2a852b6b265b2a3b5738273ba81b781b398b198b7948793b19397839873917381739740b39887a390a387939873a2735273a34140313270a94087a3a983a073a371537143717031))).map Grid.toRows)
private def box27686_26_gram722_run0 : Option (Grid 12) := box27686_26_gram722_run0Rows.map Grid.ofRows
private theorem box27686_26_gram722_run0_eq : (box27686_26_gram720_right.bind (run row27686Orientation.signs 32 0xb753b562b732b7a8b2a852b6b265b2a3b5738273ba81b781b398b198b7948793b19397839873917381739740b39887a390a387939873a2735273a34140313270a94087a3a983a073a371537143717031)) = box27686_26_gram722_run0 := by decide +kernel

private def box27686_26_gram722_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram722_run0.bind (run row27686Orientation.signs 8 0xb753b562b732b7a8b2a852b6b265b2a3))).map Grid.toRows)
private def box27686_26_gram722_run32 : Option (Grid 12) := box27686_26_gram722_run32Rows.map Grid.ofRows
private theorem box27686_26_gram722_run32_eq : (box27686_26_gram722_run0.bind (run row27686Orientation.signs 8 0xb753b562b732b7a8b2a852b6b265b2a3)) = box27686_26_gram722_run32 := by decide +kernel

private theorem box27686_26_gram722_run : box27686_26_gram720_right.bind (run row27686Orientation.signs 40 0xb753b562b732b7a8b2a852b6b265b2a3b5738273ba81b781b398b198b7948793b19397839873917381739740b39887a390a387939873a2735273a34140313270a94087a3a983a073a371537143717031) = box27686_26_gram722_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xb753b562b732b7a8b2a852b6b265b2a3b5738273ba81b781b398b198b7948793b19397839873917381739740b39887a390a387939873a2735273a34140313270a94087a3a983a073a371537143717031 box27686_26_gram722_run0_eq (box27686_26_gram722_run32_eq)

def box27686_26_gram722 : Tree 12 := .close 40 0xb753b562b732b7a8b2a852b6b265b2a3b5738273ba81b781b398b198b7948793b19397839873917381739740b39887a390a387939873a2735273a34140313270a94087a3a983a073a371537143717031
private theorem box27686_26_gram722_checked : box27686_26_gram722.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram720_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram722_run (by decide +kernel)

def box27686_26_gram720 : Tree 12 := .split 15 0x984084718793849380739871a3419740914084a787a387a175a1a471a341 3 7 (2419439949055) box27686_26_gram721 box27686_26_gram722
private theorem box27686_26_gram720_checked : box27686_26_gram720.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram718_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram720_run box27686_26_gram720_left_eq box27686_26_gram720_right_eq box27686_26_gram721_checked box27686_26_gram722_checked

def box27686_26_gram718 : Tree 12 := .split 7 0x973140319143a471a37143717031 1 10 (129440497827532) box27686_26_gram719 box27686_26_gram720
private theorem box27686_26_gram718_checked : box27686_26_gram718.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram714_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram718_run box27686_26_gram718_left_eq box27686_26_gram718_right_eq box27686_26_gram719_checked box27686_26_gram720_checked

def box27686_26_gram714 : Tree 12 := .split 2 0x91434371 1 7 (-106910469005981) box27686_26_gram715 box27686_26_gram718
private theorem box27686_26_gram714_checked : box27686_26_gram714.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram713_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram714_run box27686_26_gram714_left_eq box27686_26_gram714_right_eq box27686_26_gram715_checked box27686_26_gram718_checked

private theorem box27686_26_gram723_run : box27686_26_gram713_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram713_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram713_right

private def box27686_26_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram713_right 0 0 1 7 (-106910469005981) false).map Grid.toRows)
private def box27686_26_gram723_left : Option (Grid 12) := box27686_26_gram723_leftRows.map Grid.ofRows
private theorem box27686_26_gram723_left_eq : splitChild? row27686Orientation.signs box27686_26_gram713_right 0 0 1 7 (-106910469005981) false = box27686_26_gram723_left := by decide +kernel

private def box27686_26_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram713_right 0 0 1 7 (-106910469005981) true).map Grid.toRows)
private def box27686_26_gram723_right : Option (Grid 12) := box27686_26_gram723_rightRows.map Grid.ofRows
private theorem box27686_26_gram723_right_eq : splitChild? row27686Orientation.signs box27686_26_gram713_right 0 0 1 7 (-106910469005981) true = box27686_26_gram723_right := by decide +kernel

private def box27686_26_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram723_left.bind (run row27686Orientation.signs 17 0x984084a787938493907380739871974087a35073a34140319143a471437197417031))).map Grid.toRows)
private def box27686_26_gram724_run0 : Option (Grid 12) := box27686_26_gram724_run0Rows.map Grid.ofRows
private theorem box27686_26_gram724_run0_eq : (box27686_26_gram723_left.bind (run row27686Orientation.signs 17 0x984084a787938493907380739871974087a35073a34140319143a471437197417031)) = box27686_26_gram724_run0 := by decide +kernel

private theorem box27686_26_gram724_run : box27686_26_gram723_left.bind (run row27686Orientation.signs 17 0x984084a787938493907380739871974087a35073a34140319143a471437197417031) = box27686_26_gram724_run0 :=
  box27686_26_gram724_run0_eq

private def box27686_26_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram724_run0 0 0 1 10 (129440497827532) false).map Grid.toRows)
private def box27686_26_gram724_left : Option (Grid 12) := box27686_26_gram724_leftRows.map Grid.ofRows
private theorem box27686_26_gram724_left_eq : splitChild? row27686Orientation.signs box27686_26_gram724_run0 0 0 1 10 (129440497827532) false = box27686_26_gram724_left := by decide +kernel

private def box27686_26_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram724_run0 0 0 1 10 (129440497827532) true).map Grid.toRows)
private def box27686_26_gram724_right : Option (Grid 12) := box27686_26_gram724_rightRows.map Grid.ofRows
private theorem box27686_26_gram724_right_eq : splitChild? row27686Orientation.signs box27686_26_gram724_run0 0 0 1 10 (129440497827532) true = box27686_26_gram724_right := by decide +kernel

private def box27686_26_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram724_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341))).map Grid.toRows)
private def box27686_26_gram725_run0 : Option (Grid 12) := box27686_26_gram725_run0Rows.map Grid.ofRows
private theorem box27686_26_gram725_run0_eq : (box27686_26_gram724_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341)) = box27686_26_gram725_run0 := by decide +kernel

private theorem box27686_26_gram725_run : box27686_26_gram724_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341) = box27686_26_gram725_run0 :=
  box27686_26_gram725_run0_eq

def box27686_26_gram725 : Tree 12 := .close 5 0xa094a983a073a471a341
private theorem box27686_26_gram725_checked : box27686_26_gram725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram724_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram725_run (by decide +kernel)

private def box27686_26_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram724_right.bind (run row27686Orientation.signs 11 0xa094a983a073a341a490a940a983a073a471a051a341))).map Grid.toRows)
private def box27686_26_gram726_run0 : Option (Grid 12) := box27686_26_gram726_run0Rows.map Grid.ofRows
private theorem box27686_26_gram726_run0_eq : (box27686_26_gram724_right.bind (run row27686Orientation.signs 11 0xa094a983a073a341a490a940a983a073a471a051a341)) = box27686_26_gram726_run0 := by decide +kernel

private theorem box27686_26_gram726_run : box27686_26_gram724_right.bind (run row27686Orientation.signs 11 0xa094a983a073a341a490a940a983a073a471a051a341) = box27686_26_gram726_run0 :=
  box27686_26_gram726_run0_eq

def box27686_26_gram726 : Tree 12 := .close 11 0xa094a983a073a341a490a940a983a073a471a051a341
private theorem box27686_26_gram726_checked : box27686_26_gram726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram724_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram726_run (by decide +kernel)

def box27686_26_gram724 : Tree 12 := .split 17 0x984084a787938493907380739871974087a35073a34140319143a471437197417031 1 10 (129440497827532) box27686_26_gram725 box27686_26_gram726
private theorem box27686_26_gram724_checked : box27686_26_gram724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram723_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram724_run box27686_26_gram724_left_eq box27686_26_gram724_right_eq box27686_26_gram725_checked box27686_26_gram726_checked

private def box27686_26_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram723_right.bind (run row27686Orientation.signs 23 0x8493a9409840a9838471984084a787938493807398719740914087a3a073a341973140319143a471a37143717031))).map Grid.toRows)
private def box27686_26_gram727_run0 : Option (Grid 12) := box27686_26_gram727_run0Rows.map Grid.ofRows
private theorem box27686_26_gram727_run0_eq : (box27686_26_gram723_right.bind (run row27686Orientation.signs 23 0x8493a9409840a9838471984084a787938493807398719740914087a3a073a341973140319143a471a37143717031)) = box27686_26_gram727_run0 := by decide +kernel

private theorem box27686_26_gram727_run : box27686_26_gram723_right.bind (run row27686Orientation.signs 23 0x8493a9409840a9838471984084a787938493807398719740914087a3a073a341973140319143a471a37143717031) = box27686_26_gram727_run0 :=
  box27686_26_gram727_run0_eq

private def box27686_26_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram727_run0 0 0 1 10 (129440497827532) false).map Grid.toRows)
private def box27686_26_gram727_left : Option (Grid 12) := box27686_26_gram727_leftRows.map Grid.ofRows
private theorem box27686_26_gram727_left_eq : splitChild? row27686Orientation.signs box27686_26_gram727_run0 0 0 1 10 (129440497827532) false = box27686_26_gram727_left := by decide +kernel

private def box27686_26_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram727_run0 0 0 1 10 (129440497827532) true).map Grid.toRows)
private def box27686_26_gram727_right : Option (Grid 12) := box27686_26_gram727_rightRows.map Grid.ofRows
private theorem box27686_26_gram727_right_eq : splitChild? row27686Orientation.signs box27686_26_gram727_run0 0 0 1 10 (129440497827532) true = box27686_26_gram727_right := by decide +kernel

private def box27686_26_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram727_left.bind (run row27686Orientation.signs 19 0xa094a08490a3a98380738091a34184a0a490a094917497a387a390a3a983a073a471a371a341))).map Grid.toRows)
private def box27686_26_gram728_run0 : Option (Grid 12) := box27686_26_gram728_run0Rows.map Grid.ofRows
private theorem box27686_26_gram728_run0_eq : (box27686_26_gram727_left.bind (run row27686Orientation.signs 19 0xa094a08490a3a98380738091a34184a0a490a094917497a387a390a3a983a073a471a371a341)) = box27686_26_gram728_run0 := by decide +kernel

private theorem box27686_26_gram728_run : box27686_26_gram727_left.bind (run row27686Orientation.signs 19 0xa094a08490a3a98380738091a34184a0a490a094917497a387a390a3a983a073a471a371a341) = box27686_26_gram728_run0 :=
  box27686_26_gram728_run0_eq

def box27686_26_gram728 : Tree 12 := .close 19 0xa094a08490a3a98380738091a34184a0a490a094917497a387a390a3a983a073a471a371a341
private theorem box27686_26_gram728_checked : box27686_26_gram728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram727_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram728_run (by decide +kernel)

private def box27686_26_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram727_right.bind (run row27686Orientation.signs 23 0x9740b3a9b39890a387939873a940974090a3a0515031a94097a387a390a3a9839873a0735371a341504175a1a471))).map Grid.toRows)
private def box27686_26_gram729_run0 : Option (Grid 12) := box27686_26_gram729_run0Rows.map Grid.ofRows
private theorem box27686_26_gram729_run0_eq : (box27686_26_gram727_right.bind (run row27686Orientation.signs 23 0x9740b3a9b39890a387939873a940974090a3a0515031a94097a387a390a3a9839873a0735371a341504175a1a471)) = box27686_26_gram729_run0 := by decide +kernel

private theorem box27686_26_gram729_run : box27686_26_gram727_right.bind (run row27686Orientation.signs 23 0x9740b3a9b39890a387939873a940974090a3a0515031a94097a387a390a3a9839873a0735371a341504175a1a471) = box27686_26_gram729_run0 :=
  box27686_26_gram729_run0_eq

private def box27686_26_gram729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram729_run0 0 0 3 7 (14211201545229) false).map Grid.toRows)
private def box27686_26_gram729_left : Option (Grid 12) := box27686_26_gram729_leftRows.map Grid.ofRows
private theorem box27686_26_gram729_left_eq : splitChild? row27686Orientation.signs box27686_26_gram729_run0 0 0 3 7 (14211201545229) false = box27686_26_gram729_left := by decide +kernel

private def box27686_26_gram729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram729_run0 0 0 3 7 (14211201545229) true).map Grid.toRows)
private def box27686_26_gram729_right : Option (Grid 12) := box27686_26_gram729_rightRows.map Grid.ofRows
private theorem box27686_26_gram729_right_eq : splitChild? row27686Orientation.signs box27686_26_gram729_run0 0 0 3 7 (14211201545229) true = box27686_26_gram729_right := by decide +kernel

private def box27686_26_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram729_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b781b7a8b2a8b398b198b265917497839873b573a2738273ba81b781b198b794917497a387a38793b193a9839873527391738173a37153713270))).map Grid.toRows)
private def box27686_26_gram730_run0 : Option (Grid 12) := box27686_26_gram730_run0Rows.map Grid.ofRows
private theorem box27686_26_gram730_run0_eq : (box27686_26_gram729_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b781b7a8b2a8b398b198b265917497839873b573a2738273ba81b781b198b794917497a387a38793b193a9839873527391738173a37153713270)) = box27686_26_gram730_run0 := by decide +kernel

private def box27686_26_gram730_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram730_run0.bind (run row27686Orientation.signs 1 0x52b6))).map Grid.toRows)
private def box27686_26_gram730_run32 : Option (Grid 12) := box27686_26_gram730_run32Rows.map Grid.ofRows
private theorem box27686_26_gram730_run32_eq : (box27686_26_gram730_run0.bind (run row27686Orientation.signs 1 0x52b6)) = box27686_26_gram730_run32 := by decide +kernel

private theorem box27686_26_gram730_run : box27686_26_gram729_left.bind (run row27686Orientation.signs 33 0x52b6b573b273b732b781b7a8b2a8b398b198b265917497839873b573a2738273ba81b781b198b794917497a387a38793b193a9839873527391738173a37153713270) = box27686_26_gram730_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x52b6b573b273b732b781b7a8b2a8b398b198b265917497839873b573a2738273ba81b781b198b794917497a387a38793b193a9839873527391738173a37153713270 box27686_26_gram730_run0_eq (box27686_26_gram730_run32_eq)

def box27686_26_gram730 : Tree 12 := .close 33 0x52b6b573b273b732b781b7a8b2a8b398b198b265917497839873b573a2738273ba81b781b198b794917497a387a38793b193a9839873527391738173a37153713270
private theorem box27686_26_gram730_checked : box27686_26_gram730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram729_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram730_run (by decide +kernel)

private def box27686_26_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram729_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b781b7a8b398b198b26598a39873b573ba81b7818741a34132709740b398b19884a7b794917497a38493b193a98398735273917381739143a3715371437170313270))).map Grid.toRows)
private def box27686_26_gram731_run0 : Option (Grid 12) := box27686_26_gram731_run0Rows.map Grid.ofRows
private theorem box27686_26_gram731_run0_eq : (box27686_26_gram729_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b781b7a8b398b198b26598a39873b573ba81b7818741a34132709740b398b19884a7b794917497a38493b193a98398735273917381739143a3715371437170313270)) = box27686_26_gram731_run0 := by decide +kernel

private def box27686_26_gram731_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram731_run0.bind (run row27686Orientation.signs 5 0x52b6b573b273b732b781))).map Grid.toRows)
private def box27686_26_gram731_run32 : Option (Grid 12) := box27686_26_gram731_run32Rows.map Grid.ofRows
private theorem box27686_26_gram731_run32_eq : (box27686_26_gram731_run0.bind (run row27686Orientation.signs 5 0x52b6b573b273b732b781)) = box27686_26_gram731_run32 := by decide +kernel

private theorem box27686_26_gram731_run : box27686_26_gram729_right.bind (run row27686Orientation.signs 37 0x52b6b573b273b732b781b7a8b398b198b26598a39873b573ba81b7818741a34132709740b398b19884a7b794917497a38493b193a98398735273917381739143a3715371437170313270) = box27686_26_gram731_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52b6b573b273b732b781b7a8b398b198b26598a39873b573ba81b7818741a34132709740b398b19884a7b794917497a38493b193a98398735273917381739143a3715371437170313270 box27686_26_gram731_run0_eq (box27686_26_gram731_run32_eq)

def box27686_26_gram731 : Tree 12 := .close 37 0x52b6b573b273b732b781b7a8b398b198b26598a39873b573ba81b7818741a34132709740b398b19884a7b794917497a38493b193a98398735273917381739143a3715371437170313270
private theorem box27686_26_gram731_checked : box27686_26_gram731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram729_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram731_run (by decide +kernel)

def box27686_26_gram729 : Tree 12 := .split 23 0x9740b3a9b39890a387939873a940974090a3a0515031a94097a387a390a3a9839873a0735371a341504175a1a471 3 7 (14211201545229) box27686_26_gram730 box27686_26_gram731
private theorem box27686_26_gram729_checked : box27686_26_gram729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram727_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram729_run box27686_26_gram729_left_eq box27686_26_gram729_right_eq box27686_26_gram730_checked box27686_26_gram731_checked

def box27686_26_gram727 : Tree 12 := .split 23 0x8493a9409840a9838471984084a787938493807398719740914087a3a073a341973140319143a471a37143717031 1 10 (129440497827532) box27686_26_gram728 box27686_26_gram729
private theorem box27686_26_gram727_checked : box27686_26_gram727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram723_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram727_run box27686_26_gram727_left_eq box27686_26_gram727_right_eq box27686_26_gram728_checked box27686_26_gram729_checked

def box27686_26_gram723 : Tree 12 := .split 0 0x0 1 7 (-106910469005981) box27686_26_gram724 box27686_26_gram727
private theorem box27686_26_gram723_checked : box27686_26_gram723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram713_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram723_run box27686_26_gram723_left_eq box27686_26_gram723_right_eq box27686_26_gram724_checked box27686_26_gram727_checked

def box27686_26_gram713 : Tree 12 := .split 0 0x0 3 7 (8315320747142) box27686_26_gram714 box27686_26_gram723
theorem box27686_26_gram713_checked : box27686_26_gram713.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram712_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram713_run box27686_26_gram713_left_eq box27686_26_gram713_right_eq box27686_26_gram714_checked box27686_26_gram723_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
