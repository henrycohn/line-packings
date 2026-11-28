module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_30_gram679_run : box27686_30_gram678_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram678_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram678_left

private def box27686_30_gram679_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram678_left 0 0 1 7 (-108467895340889) false).map Grid.toRows)
private def box27686_30_gram679_left : Option (Grid 12) := box27686_30_gram679_leftRows.map Grid.ofRows
private theorem box27686_30_gram679_left_eq : splitChild? row27686Orientation.signs box27686_30_gram678_left 0 0 1 7 (-108467895340889) false = box27686_30_gram679_left := by decide +kernel

private def box27686_30_gram679_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram678_left 0 0 1 7 (-108467895340889) true).map Grid.toRows)
private def box27686_30_gram679_right : Option (Grid 12) := box27686_30_gram679_rightRows.map Grid.ofRows
private theorem box27686_30_gram679_right_eq : splitChild? row27686Orientation.signs box27686_30_gram678_left 0 0 1 7 (-108467895340889) true = box27686_30_gram679_right := by decide +kernel

private def box27686_30_gram680_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram679_left.bind (run row27686Orientation.signs 15 0x84939871847184314031a940974087a3a0738073a471a371437197417031))).map Grid.toRows)
private def box27686_30_gram680_run0 : Option (Grid 12) := box27686_30_gram680_run0Rows.map Grid.ofRows
private theorem box27686_30_gram680_run0_eq : (box27686_30_gram679_left.bind (run row27686Orientation.signs 15 0x84939871847184314031a940974087a3a0738073a471a371437197417031)) = box27686_30_gram680_run0 := by decide +kernel

private theorem box27686_30_gram680_run : box27686_30_gram679_left.bind (run row27686Orientation.signs 15 0x84939871847184314031a940974087a3a0738073a471a371437197417031) = box27686_30_gram680_run0 :=
  box27686_30_gram680_run0_eq

private def box27686_30_gram680_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram680_run0 0 0 1 10 (130499680364681) false).map Grid.toRows)
private def box27686_30_gram680_left : Option (Grid 12) := box27686_30_gram680_leftRows.map Grid.ofRows
private theorem box27686_30_gram680_left_eq : splitChild? row27686Orientation.signs box27686_30_gram680_run0 0 0 1 10 (130499680364681) false = box27686_30_gram680_left := by decide +kernel

private def box27686_30_gram680_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram680_run0 0 0 1 10 (130499680364681) true).map Grid.toRows)
private def box27686_30_gram680_right : Option (Grid 12) := box27686_30_gram680_rightRows.map Grid.ofRows
private theorem box27686_30_gram680_right_eq : splitChild? row27686Orientation.signs box27686_30_gram680_run0 0 0 1 10 (130499680364681) true = box27686_30_gram680_right := by decide +kernel

private def box27686_30_gram681_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram680_left.bind (run row27686Orientation.signs 26 0xba819740b198b193a940b3a9b39887a390a38793a98398739173a341a041a9409840974097a387a380a3a98375a1a471a371a041))).map Grid.toRows)
private def box27686_30_gram681_run0 : Option (Grid 12) := box27686_30_gram681_run0Rows.map Grid.ofRows
private theorem box27686_30_gram681_run0_eq : (box27686_30_gram680_left.bind (run row27686Orientation.signs 26 0xba819740b198b193a940b3a9b39887a390a38793a98398739173a341a041a9409840974097a387a380a3a98375a1a471a371a041)) = box27686_30_gram681_run0 := by decide +kernel

private theorem box27686_30_gram681_run : box27686_30_gram680_left.bind (run row27686Orientation.signs 26 0xba819740b198b193a940b3a9b39887a390a38793a98398739173a341a041a9409840974097a387a380a3a98375a1a471a371a041) = box27686_30_gram681_run0 :=
  box27686_30_gram681_run0_eq

private def box27686_30_gram681_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram681_run0 0 0 3 7 (-19252040791285) false).map Grid.toRows)
private def box27686_30_gram681_left : Option (Grid 12) := box27686_30_gram681_leftRows.map Grid.ofRows
private theorem box27686_30_gram681_left_eq : splitChild? row27686Orientation.signs box27686_30_gram681_run0 0 0 3 7 (-19252040791285) false = box27686_30_gram681_left := by decide +kernel

private def box27686_30_gram681_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram681_run0 0 0 3 7 (-19252040791285) true).map Grid.toRows)
private def box27686_30_gram681_right : Option (Grid 12) := box27686_30_gram681_rightRows.map Grid.ofRows
private theorem box27686_30_gram681_right_eq : splitChild? row27686Orientation.signs box27686_30_gram681_run0 0 0 3 7 (-19252040791285) true = box27686_30_gram681_right := by decide +kernel

private def box27686_30_gram682_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram681_left.bind (run row27686Orientation.signs 26 0x85b985a995b885a78793a9839873b57395738573b781a9409740b3a9b7a8b198a38787a38793a98398738173a073a37153717031))).map Grid.toRows)
private def box27686_30_gram682_run0 : Option (Grid 12) := box27686_30_gram682_run0Rows.map Grid.ofRows
private theorem box27686_30_gram682_run0_eq : (box27686_30_gram681_left.bind (run row27686Orientation.signs 26 0x85b985a995b885a78793a9839873b57395738573b781a9409740b3a9b7a8b198a38787a38793a98398738173a073a37153717031)) = box27686_30_gram682_run0 := by decide +kernel

private theorem box27686_30_gram682_run : box27686_30_gram681_left.bind (run row27686Orientation.signs 26 0x85b985a995b885a78793a9839873b57395738573b781a9409740b3a9b7a8b198a38787a38793a98398738173a073a37153717031) = box27686_30_gram682_run0 :=
  box27686_30_gram682_run0_eq

def box27686_30_gram682 : Tree 12 := .close 26 0x85b985a995b885a78793a9839873b57395738573b781a9409740b3a9b7a8b198a38787a38793a98398738173a073a37153717031
private theorem box27686_30_gram682_checked : box27686_30_gram682.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram681_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram682_run (by decide +kernel)

private def box27686_30_gram683_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram681_right.bind (run row27686Orientation.signs 15 0x93a8a38787a38793a9839873a9409740a387a09487a38793a983a3717031))).map Grid.toRows)
private def box27686_30_gram683_run0 : Option (Grid 12) := box27686_30_gram683_run0Rows.map Grid.ofRows
private theorem box27686_30_gram683_run0_eq : (box27686_30_gram681_right.bind (run row27686Orientation.signs 15 0x93a8a38787a38793a9839873a9409740a387a09487a38793a983a3717031)) = box27686_30_gram683_run0 := by decide +kernel

private theorem box27686_30_gram683_run : box27686_30_gram681_right.bind (run row27686Orientation.signs 15 0x93a8a38787a38793a9839873a9409740a387a09487a38793a983a3717031) = box27686_30_gram683_run0 :=
  box27686_30_gram683_run0_eq

def box27686_30_gram683 : Tree 12 := .close 15 0x93a8a38787a38793a9839873a9409740a387a09487a38793a983a3717031
private theorem box27686_30_gram683_checked : box27686_30_gram683.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram681_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram683_run (by decide +kernel)

def box27686_30_gram681 : Tree 12 := .split 26 0xba819740b198b193a940b3a9b39887a390a38793a98398739173a341a041a9409840974097a387a380a3a98375a1a471a371a041 3 7 (-19252040791285) box27686_30_gram682 box27686_30_gram683
private theorem box27686_30_gram681_checked : box27686_30_gram681.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram680_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram681_run box27686_30_gram681_left_eq box27686_30_gram681_right_eq box27686_30_gram682_checked box27686_30_gram683_checked

private def box27686_30_gram684_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram680_right.bind (run row27686Orientation.signs 5 0x984080a375a1a471a041))).map Grid.toRows)
private def box27686_30_gram684_run0 : Option (Grid 12) := box27686_30_gram684_run0Rows.map Grid.ofRows
private theorem box27686_30_gram684_run0_eq : (box27686_30_gram680_right.bind (run row27686Orientation.signs 5 0x984080a375a1a471a041)) = box27686_30_gram684_run0 := by decide +kernel

private theorem box27686_30_gram684_run : box27686_30_gram680_right.bind (run row27686Orientation.signs 5 0x984080a375a1a471a041) = box27686_30_gram684_run0 :=
  box27686_30_gram684_run0_eq

private def box27686_30_gram684_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram684_run0 0 0 3 7 (-19252040791285) false).map Grid.toRows)
private def box27686_30_gram684_left : Option (Grid 12) := box27686_30_gram684_leftRows.map Grid.ofRows
private theorem box27686_30_gram684_left_eq : splitChild? row27686Orientation.signs box27686_30_gram684_run0 0 0 3 7 (-19252040791285) false = box27686_30_gram684_left := by decide +kernel

private def box27686_30_gram684_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram684_run0 0 0 3 7 (-19252040791285) true).map Grid.toRows)
private def box27686_30_gram684_right : Option (Grid 12) := box27686_30_gram684_rightRows.map Grid.ofRows
private theorem box27686_30_gram684_right_eq : splitChild? row27686Orientation.signs box27686_30_gram684_run0 0 0 3 7 (-19252040791285) true = box27686_30_gram684_right := by decide +kernel

private def box27686_30_gram685_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram684_left.bind (run row27686Orientation.signs 32 0xa3b9a3b8b375ba93b793b573b3a9a9b8b7a8b375ba93b793b375b793b573b375b732a940b265b5739073b79292a0a940b7a8b26597a392a390a3b573ba81b781a9b8b7a8b1988173ba81b398b1988793b1939873917381739740b3989873a2735273a051a041503140313270974097a387a390a38793a9835073a371537143717031))).map Grid.toRows)
private def box27686_30_gram685_run0 : Option (Grid 12) := box27686_30_gram685_run0Rows.map Grid.ofRows
private theorem box27686_30_gram685_run0_eq : (box27686_30_gram684_left.bind (run row27686Orientation.signs 32 0xa3b9a3b8b375ba93b793b573b3a9a9b8b7a8b375ba93b793b375b793b573b375b732a940b265b5739073b79292a0a940b7a8b26597a392a390a3b573ba81b781a9b8b7a8b1988173ba81b398b1988793b1939873917381739740b3989873a2735273a051a041503140313270974097a387a390a38793a9835073a371537143717031)) = box27686_30_gram685_run0 := by decide +kernel

private def box27686_30_gram685_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram685_run0.bind (run row27686Orientation.signs 32 0xa3b9a3b8b375ba93b793b573b3a9a9b8b7a8b375ba93b793b375b793b573b375b732a940b265b5739073b79292a0a940b7a8b26597a392a390a3b573ba81b781a9b8))).map Grid.toRows)
private def box27686_30_gram685_run32 : Option (Grid 12) := box27686_30_gram685_run32Rows.map Grid.ofRows
private theorem box27686_30_gram685_run32_eq : (box27686_30_gram685_run0.bind (run row27686Orientation.signs 32 0xa3b9a3b8b375ba93b793b573b3a9a9b8b7a8b375ba93b793b375b793b573b375b732a940b265b5739073b79292a0a940b7a8b26597a392a390a3b573ba81b781a9b8)) = box27686_30_gram685_run32 := by decide +kernel

private def box27686_30_gram685_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram685_run32.bind (run row27686Orientation.signs 1 0xa3b9))).map Grid.toRows)
private def box27686_30_gram685_run64 : Option (Grid 12) := box27686_30_gram685_run64Rows.map Grid.ofRows
private theorem box27686_30_gram685_run64_eq : (box27686_30_gram685_run32.bind (run row27686Orientation.signs 1 0xa3b9)) = box27686_30_gram685_run64 := by decide +kernel

private theorem box27686_30_gram685_run : box27686_30_gram684_left.bind (run row27686Orientation.signs 65 0xa3b9a3b8b375ba93b793b573b3a9a9b8b7a8b375ba93b793b375b793b573b375b732a940b265b5739073b79292a0a940b7a8b26597a392a390a3b573ba81b781a9b8b7a8b1988173ba81b398b1988793b1939873917381739740b3989873a2735273a051a041503140313270974097a387a390a38793a9835073a371537143717031) = box27686_30_gram685_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0xa3b9a3b8b375ba93b793b573b3a9a9b8b7a8b375ba93b793b375b793b573b375b732a940b265b5739073b79292a0a940b7a8b26597a392a390a3b573ba81b781a9b8b7a8b1988173ba81b398b1988793b1939873917381739740b3989873a2735273a051a041503140313270974097a387a390a38793a9835073a371537143717031 box27686_30_gram685_run0_eq (run_from_eq row27686Orientation.signs 32 1 0xa3b9a3b8b375ba93b793b573b3a9a9b8b7a8b375ba93b793b375b793b573b375b732a940b265b5739073b79292a0a940b7a8b26597a392a390a3b573ba81b781a9b8 box27686_30_gram685_run32_eq (box27686_30_gram685_run64_eq))

def box27686_30_gram685 : Tree 12 := .close 65 0xa3b9a3b8b375ba93b793b573b3a9a9b8b7a8b375ba93b793b375b793b573b375b732a940b265b5739073b79292a0a940b7a8b26597a392a390a3b573ba81b781a9b8b7a8b1988173ba81b398b1988793b1939873917381739740b3989873a2735273a051a041503140313270974097a387a390a38793a9835073a371537143717031
private theorem box27686_30_gram685_checked : box27686_30_gram685.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram684_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram685_run (by decide +kernel)

private def box27686_30_gram686_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram684_right.bind (run row27686Orientation.signs 19 0xa940b7a8ba81b198b1938173b39887939873917390733270974087a38793a0739073a3717031))).map Grid.toRows)
private def box27686_30_gram686_run0 : Option (Grid 12) := box27686_30_gram686_run0Rows.map Grid.ofRows
private theorem box27686_30_gram686_run0_eq : (box27686_30_gram684_right.bind (run row27686Orientation.signs 19 0xa940b7a8ba81b198b1938173b39887939873917390733270974087a38793a0739073a3717031)) = box27686_30_gram686_run0 := by decide +kernel

private theorem box27686_30_gram686_run : box27686_30_gram684_right.bind (run row27686Orientation.signs 19 0xa940b7a8ba81b198b1938173b39887939873917390733270974087a38793a0739073a3717031) = box27686_30_gram686_run0 :=
  box27686_30_gram686_run0_eq

private def box27686_30_gram686_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram686_run0 0 0 1 7 (-114081575582838) false).map Grid.toRows)
private def box27686_30_gram686_left : Option (Grid 12) := box27686_30_gram686_leftRows.map Grid.ofRows
private theorem box27686_30_gram686_left_eq : splitChild? row27686Orientation.signs box27686_30_gram686_run0 0 0 1 7 (-114081575582838) false = box27686_30_gram686_left := by decide +kernel

private def box27686_30_gram686_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram686_run0 0 0 1 7 (-114081575582838) true).map Grid.toRows)
private def box27686_30_gram686_right : Option (Grid 12) := box27686_30_gram686_rightRows.map Grid.ofRows
private theorem box27686_30_gram686_right_eq : splitChild? row27686Orientation.signs box27686_30_gram686_run0 0 0 1 7 (-114081575582838) true = box27686_30_gram686_right := by decide +kernel

private def box27686_30_gram687_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram686_left.bind (run row27686Orientation.signs 21 0x52b6b265b573b2735273b352b73253713270b3a9b7a8b26587a3a983b573527375a1b781a37153717031))).map Grid.toRows)
private def box27686_30_gram687_run0 : Option (Grid 12) := box27686_30_gram687_run0Rows.map Grid.ofRows
private theorem box27686_30_gram687_run0_eq : (box27686_30_gram686_left.bind (run row27686Orientation.signs 21 0x52b6b265b573b2735273b352b73253713270b3a9b7a8b26587a3a983b573527375a1b781a37153717031)) = box27686_30_gram687_run0 := by decide +kernel

private theorem box27686_30_gram687_run : box27686_30_gram686_left.bind (run row27686Orientation.signs 21 0x52b6b265b573b2735273b352b73253713270b3a9b7a8b26587a3a983b573527375a1b781a37153717031) = box27686_30_gram687_run0 :=
  box27686_30_gram687_run0_eq

def box27686_30_gram687 : Tree 12 := .close 21 0x52b6b265b573b2735273b352b73253713270b3a9b7a8b26587a3a983b573527375a1b781a37153717031
private theorem box27686_30_gram687_checked : box27686_30_gram687.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram686_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram687_run (by decide +kernel)

private def box27686_30_gram688_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram686_right.bind (run row27686Orientation.signs 18 0x52b6b265b573b2735273b7323270b3a9b7a8b26587a3a983b5735273b781a37153717031))).map Grid.toRows)
private def box27686_30_gram688_run0 : Option (Grid 12) := box27686_30_gram688_run0Rows.map Grid.ofRows
private theorem box27686_30_gram688_run0_eq : (box27686_30_gram686_right.bind (run row27686Orientation.signs 18 0x52b6b265b573b2735273b7323270b3a9b7a8b26587a3a983b5735273b781a37153717031)) = box27686_30_gram688_run0 := by decide +kernel

private theorem box27686_30_gram688_run : box27686_30_gram686_right.bind (run row27686Orientation.signs 18 0x52b6b265b573b2735273b7323270b3a9b7a8b26587a3a983b5735273b781a37153717031) = box27686_30_gram688_run0 :=
  box27686_30_gram688_run0_eq

def box27686_30_gram688 : Tree 12 := .close 18 0x52b6b265b573b2735273b7323270b3a9b7a8b26587a3a983b5735273b781a37153717031
private theorem box27686_30_gram688_checked : box27686_30_gram688.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram686_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram688_run (by decide +kernel)

def box27686_30_gram686 : Tree 12 := .split 19 0xa940b7a8ba81b198b1938173b39887939873917390733270974087a38793a0739073a3717031 1 7 (-114081575582838) box27686_30_gram687 box27686_30_gram688
private theorem box27686_30_gram686_checked : box27686_30_gram686.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram684_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram686_run box27686_30_gram686_left_eq box27686_30_gram686_right_eq box27686_30_gram687_checked box27686_30_gram688_checked

def box27686_30_gram684 : Tree 12 := .split 5 0x984080a375a1a471a041 3 7 (-19252040791285) box27686_30_gram685 box27686_30_gram686
private theorem box27686_30_gram684_checked : box27686_30_gram684.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram680_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram684_run box27686_30_gram684_left_eq box27686_30_gram684_right_eq box27686_30_gram685_checked box27686_30_gram686_checked

def box27686_30_gram680 : Tree 12 := .split 15 0x84939871847184314031a940974087a3a0738073a471a371437197417031 1 10 (130499680364681) box27686_30_gram681 box27686_30_gram684
private theorem box27686_30_gram680_checked : box27686_30_gram680.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram679_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram680_run box27686_30_gram680_left_eq box27686_30_gram680_right_eq box27686_30_gram681_checked box27686_30_gram684_checked

private def box27686_30_gram689_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram679_right.bind (run row27686Orientation.signs 11 0x847198318431403187a3a07380739143a37143717031))).map Grid.toRows)
private def box27686_30_gram689_run0 : Option (Grid 12) := box27686_30_gram689_run0Rows.map Grid.ofRows
private theorem box27686_30_gram689_run0_eq : (box27686_30_gram679_right.bind (run row27686Orientation.signs 11 0x847198318431403187a3a07380739143a37143717031)) = box27686_30_gram689_run0 := by decide +kernel

private theorem box27686_30_gram689_run : box27686_30_gram679_right.bind (run row27686Orientation.signs 11 0x847198318431403187a3a07380739143a37143717031) = box27686_30_gram689_run0 :=
  box27686_30_gram689_run0_eq

private def box27686_30_gram689_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram689_run0 0 0 1 10 (130499680364681) false).map Grid.toRows)
private def box27686_30_gram689_left : Option (Grid 12) := box27686_30_gram689_leftRows.map Grid.ofRows
private theorem box27686_30_gram689_left_eq : splitChild? row27686Orientation.signs box27686_30_gram689_run0 0 0 1 10 (130499680364681) false = box27686_30_gram689_left := by decide +kernel

private def box27686_30_gram689_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram689_run0 0 0 1 10 (130499680364681) true).map Grid.toRows)
private def box27686_30_gram689_right : Option (Grid 12) := box27686_30_gram689_rightRows.map Grid.ofRows
private theorem box27686_30_gram689_right_eq : splitChild? row27686Orientation.signs box27686_30_gram689_run0 0 0 1 10 (130499680364681) true = box27686_30_gram689_right := by decide +kernel

private def box27686_30_gram690_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram689_left.bind (run row27686Orientation.signs 26 0x974097a38793a9837051504150319840974097a390a38493a9838073847154715371a041a940984087a380a3849375a1a471a371))).map Grid.toRows)
private def box27686_30_gram690_run0 : Option (Grid 12) := box27686_30_gram690_run0Rows.map Grid.ofRows
private theorem box27686_30_gram690_run0_eq : (box27686_30_gram689_left.bind (run row27686Orientation.signs 26 0x974097a38793a9837051504150319840974097a390a38493a9838073847154715371a041a940984087a380a3849375a1a471a371)) = box27686_30_gram690_run0 := by decide +kernel

private theorem box27686_30_gram690_run : box27686_30_gram689_left.bind (run row27686Orientation.signs 26 0x974097a38793a9837051504150319840974097a390a38493a9838073847154715371a041a940984087a380a3849375a1a471a371) = box27686_30_gram690_run0 :=
  box27686_30_gram690_run0_eq

private def box27686_30_gram690_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram690_run0 0 0 3 7 (-19252040791285) false).map Grid.toRows)
private def box27686_30_gram690_left : Option (Grid 12) := box27686_30_gram690_leftRows.map Grid.ofRows
private theorem box27686_30_gram690_left_eq : splitChild? row27686Orientation.signs box27686_30_gram690_run0 0 0 3 7 (-19252040791285) false = box27686_30_gram690_left := by decide +kernel

private def box27686_30_gram690_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram690_run0 0 0 3 7 (-19252040791285) true).map Grid.toRows)
private def box27686_30_gram690_right : Option (Grid 12) := box27686_30_gram690_rightRows.map Grid.ofRows
private theorem box27686_30_gram690_right_eq : splitChild? row27686Orientation.signs box27686_30_gram690_run0 0 0 3 7 (-19252040791285) true = box27686_30_gram690_right := by decide +kernel

private def box27686_30_gram691_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram690_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b76352637632b781b28163b886b5b375b175b573b73285718621b7a8b198b1a5b265b573857382738173b792ba81b398b19861a5b2658793b1939873b573a653635297406320b39892a3b7839873527391738173217360525031403192a03270a9409740b398b79497a387a38793a9839873a2735273a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram691_run0 : Option (Grid 12) := box27686_30_gram691_run0Rows.map Grid.ofRows
private theorem box27686_30_gram691_run0_eq : (box27686_30_gram690_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b76352637632b781b28163b886b5b375b175b573b73285718621b7a8b198b1a5b265b573857382738173b792ba81b398b19861a5b2658793b1939873b573a653635297406320b39892a3b7839873527391738173217360525031403192a03270a9409740b398b79497a387a38793a9839873a2735273a3715371437170313270)) = box27686_30_gram691_run0 := by decide +kernel

private def box27686_30_gram691_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram691_run0.bind (run row27686Orientation.signs 32 0x52b6b265b573b76352637632b781b28163b886b5b375b175b573b73285718621b7a8b198b1a5b265b573857382738173b792ba81b398b19861a5b2658793b1939873b573a653))).map Grid.toRows)
private def box27686_30_gram691_run32 : Option (Grid 12) := box27686_30_gram691_run32Rows.map Grid.ofRows
private theorem box27686_30_gram691_run32_eq : (box27686_30_gram691_run0.bind (run row27686Orientation.signs 32 0x52b6b265b573b76352637632b781b28163b886b5b375b175b573b73285718621b7a8b198b1a5b265b573857382738173b792ba81b398b19861a5b2658793b1939873b573a653)) = box27686_30_gram691_run32 := by decide +kernel

private def box27686_30_gram691_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram691_run32.bind (run row27686Orientation.signs 3 0x52b6b265b573))).map Grid.toRows)
private def box27686_30_gram691_run64 : Option (Grid 12) := box27686_30_gram691_run64Rows.map Grid.ofRows
private theorem box27686_30_gram691_run64_eq : (box27686_30_gram691_run32.bind (run row27686Orientation.signs 3 0x52b6b265b573)) = box27686_30_gram691_run64 := by decide +kernel

private theorem box27686_30_gram691_run : box27686_30_gram690_left.bind (run row27686Orientation.signs 67 0x52b6b265b573b76352637632b781b28163b886b5b375b175b573b73285718621b7a8b198b1a5b265b573857382738173b792ba81b398b19861a5b2658793b1939873b573a653635297406320b39892a3b7839873527391738173217360525031403192a03270a9409740b398b79497a387a38793a9839873a2735273a3715371437170313270) = box27686_30_gram691_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x52b6b265b573b76352637632b781b28163b886b5b375b175b573b73285718621b7a8b198b1a5b265b573857382738173b792ba81b398b19861a5b2658793b1939873b573a653635297406320b39892a3b7839873527391738173217360525031403192a03270a9409740b398b79497a387a38793a9839873a2735273a3715371437170313270 box27686_30_gram691_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x52b6b265b573b76352637632b781b28163b886b5b375b175b573b73285718621b7a8b198b1a5b265b573857382738173b792ba81b398b19861a5b2658793b1939873b573a653 box27686_30_gram691_run32_eq (box27686_30_gram691_run64_eq))

def box27686_30_gram691 : Tree 12 := .close 67 0x52b6b265b573b76352637632b781b28163b886b5b375b175b573b73285718621b7a8b198b1a5b265b573857382738173b792ba81b398b19861a5b2658793b1939873b573a653635297406320b39892a3b7839873527391738173217360525031403192a03270a9409740b398b79497a387a38793a9839873a2735273a3715371437170313270
private theorem box27686_30_gram691_checked : box27686_30_gram691.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram690_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram691_run (by decide +kernel)

private def box27686_30_gram692_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram690_right.bind (run row27686Orientation.signs 32 0x53b2b382b56282b1b281b175b265b573b173b352b732b7a8b265b573b792ba81b398b198b26592a38793b1939873b573a2738273527391738173217332709740b398b794b78397839873705192a0b39887a38793a9839873a2735073a3717031))).map Grid.toRows)
private def box27686_30_gram692_run0 : Option (Grid 12) := box27686_30_gram692_run0Rows.map Grid.ofRows
private theorem box27686_30_gram692_run0_eq : (box27686_30_gram690_right.bind (run row27686Orientation.signs 32 0x53b2b382b56282b1b281b175b265b573b173b352b732b7a8b265b573b792ba81b398b198b26592a38793b1939873b573a2738273527391738173217332709740b398b794b78397839873705192a0b39887a38793a9839873a2735073a3717031)) = box27686_30_gram692_run0 := by decide +kernel

private def box27686_30_gram692_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram692_run0.bind (run row27686Orientation.signs 16 0x53b2b382b56282b1b281b175b265b573b173b352b732b7a8b265b573b792ba81))).map Grid.toRows)
private def box27686_30_gram692_run32 : Option (Grid 12) := box27686_30_gram692_run32Rows.map Grid.ofRows
private theorem box27686_30_gram692_run32_eq : (box27686_30_gram692_run0.bind (run row27686Orientation.signs 16 0x53b2b382b56282b1b281b175b265b573b173b352b732b7a8b265b573b792ba81)) = box27686_30_gram692_run32 := by decide +kernel

private theorem box27686_30_gram692_run : box27686_30_gram690_right.bind (run row27686Orientation.signs 48 0x53b2b382b56282b1b281b175b265b573b173b352b732b7a8b265b573b792ba81b398b198b26592a38793b1939873b573a2738273527391738173217332709740b398b794b78397839873705192a0b39887a38793a9839873a2735073a3717031) = box27686_30_gram692_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x53b2b382b56282b1b281b175b265b573b173b352b732b7a8b265b573b792ba81b398b198b26592a38793b1939873b573a2738273527391738173217332709740b398b794b78397839873705192a0b39887a38793a9839873a2735073a3717031 box27686_30_gram692_run0_eq (box27686_30_gram692_run32_eq)

def box27686_30_gram692 : Tree 12 := .close 48 0x53b2b382b56282b1b281b175b265b573b173b352b732b7a8b265b573b792ba81b398b198b26592a38793b1939873b573a2738273527391738173217332709740b398b794b78397839873705192a0b39887a38793a9839873a2735073a3717031
private theorem box27686_30_gram692_checked : box27686_30_gram692.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram690_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram692_run (by decide +kernel)

def box27686_30_gram690 : Tree 12 := .split 26 0x974097a38793a9837051504150319840974097a390a38493a9838073847154715371a041a940984087a380a3849375a1a471a371 3 7 (-19252040791285) box27686_30_gram691 box27686_30_gram692
private theorem box27686_30_gram690_checked : box27686_30_gram690.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram689_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram690_run box27686_30_gram690_left_eq box27686_30_gram690_right_eq box27686_30_gram691_checked box27686_30_gram692_checked

private def box27686_30_gram693_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram689_right.bind (run row27686Orientation.signs 14 0x5031984080a3849384715371a041984087a380a3849375a1a471a371))).map Grid.toRows)
private def box27686_30_gram693_run0 : Option (Grid 12) := box27686_30_gram693_run0Rows.map Grid.ofRows
private theorem box27686_30_gram693_run0_eq : (box27686_30_gram689_right.bind (run row27686Orientation.signs 14 0x5031984080a3849384715371a041984087a380a3849375a1a471a371)) = box27686_30_gram693_run0 := by decide +kernel

private theorem box27686_30_gram693_run : box27686_30_gram689_right.bind (run row27686Orientation.signs 14 0x5031984080a3849384715371a041984087a380a3849375a1a471a371) = box27686_30_gram693_run0 :=
  box27686_30_gram693_run0_eq

private def box27686_30_gram693_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram693_run0 0 0 3 7 (-19252040791285) false).map Grid.toRows)
private def box27686_30_gram693_left : Option (Grid 12) := box27686_30_gram693_leftRows.map Grid.ofRows
private theorem box27686_30_gram693_left_eq : splitChild? row27686Orientation.signs box27686_30_gram693_run0 0 0 3 7 (-19252040791285) false = box27686_30_gram693_left := by decide +kernel

private def box27686_30_gram693_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram693_run0 0 0 3 7 (-19252040791285) true).map Grid.toRows)
private def box27686_30_gram693_right : Option (Grid 12) := box27686_30_gram693_rightRows.map Grid.ofRows
private theorem box27686_30_gram693_right_eq : splitChild? row27686Orientation.signs box27686_30_gram693_run0 0 0 3 7 (-19252040791285) true = box27686_30_gram693_right := by decide +kernel

private def box27686_30_gram694_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram693_left.bind (run row27686Orientation.signs 22 0xb783b39887939873a94097406320908398736052804140313270974087a384935273a3714371973170313270))).map Grid.toRows)
private def box27686_30_gram694_run0 : Option (Grid 12) := box27686_30_gram694_run0Rows.map Grid.ofRows
private theorem box27686_30_gram694_run0_eq : (box27686_30_gram693_left.bind (run row27686Orientation.signs 22 0xb783b39887939873a94097406320908398736052804140313270974087a384935273a3714371973170313270)) = box27686_30_gram694_run0 := by decide +kernel

private theorem box27686_30_gram694_run : box27686_30_gram693_left.bind (run row27686Orientation.signs 22 0xb783b39887939873a94097406320908398736052804140313270974087a384935273a3714371973170313270) = box27686_30_gram694_run0 :=
  box27686_30_gram694_run0_eq

private def box27686_30_gram694_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram694_run0 0 0 1 7 (-102854215098940) false).map Grid.toRows)
private def box27686_30_gram694_left : Option (Grid 12) := box27686_30_gram694_leftRows.map Grid.ofRows
private theorem box27686_30_gram694_left_eq : splitChild? row27686Orientation.signs box27686_30_gram694_run0 0 0 1 7 (-102854215098940) false = box27686_30_gram694_left := by decide +kernel

private def box27686_30_gram694_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram694_run0 0 0 1 7 (-102854215098940) true).map Grid.toRows)
private def box27686_30_gram694_right : Option (Grid 12) := box27686_30_gram694_rightRows.map Grid.ofRows
private theorem box27686_30_gram694_right_eq : splitChild? row27686Orientation.signs box27686_30_gram694_run0 0 0 1 7 (-102854215098940) true = box27686_30_gram694_right := by decide +kernel

private def box27686_30_gram695_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram694_left.bind (run row27686Orientation.signs 32 0x85b995b685b698739673b573957376926352b7327632b78185718621632197409610b3a9b398b19861a5b26592a38793b1939873b573a27382735273917381732173a65363526052537140313270a94097409140b79497a387a390a3a9835273a07375a1a471a371537143717031))).map Grid.toRows)
private def box27686_30_gram695_run0 : Option (Grid 12) := box27686_30_gram695_run0Rows.map Grid.ofRows
private theorem box27686_30_gram695_run0_eq : (box27686_30_gram694_left.bind (run row27686Orientation.signs 32 0x85b995b685b698739673b573957376926352b7327632b78185718621632197409610b3a9b398b19861a5b26592a38793b1939873b573a27382735273917381732173a65363526052537140313270a94097409140b79497a387a390a3a9835273a07375a1a471a371537143717031)) = box27686_30_gram695_run0 := by decide +kernel

private def box27686_30_gram695_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram695_run0.bind (run row27686Orientation.signs 23 0x85b995b685b698739673b573957376926352b7327632b78185718621632197409610b3a9b398b19861a5b26592a3))).map Grid.toRows)
private def box27686_30_gram695_run32 : Option (Grid 12) := box27686_30_gram695_run32Rows.map Grid.ofRows
private theorem box27686_30_gram695_run32_eq : (box27686_30_gram695_run0.bind (run row27686Orientation.signs 23 0x85b995b685b698739673b573957376926352b7327632b78185718621632197409610b3a9b398b19861a5b26592a3)) = box27686_30_gram695_run32 := by decide +kernel

private theorem box27686_30_gram695_run : box27686_30_gram694_left.bind (run row27686Orientation.signs 55 0x85b995b685b698739673b573957376926352b7327632b78185718621632197409610b3a9b398b19861a5b26592a38793b1939873b573a27382735273917381732173a65363526052537140313270a94097409140b79497a387a390a3a9835273a07375a1a471a371537143717031) = box27686_30_gram695_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x85b995b685b698739673b573957376926352b7327632b78185718621632197409610b3a9b398b19861a5b26592a38793b1939873b573a27382735273917381732173a65363526052537140313270a94097409140b79497a387a390a3a9835273a07375a1a471a371537143717031 box27686_30_gram695_run0_eq (box27686_30_gram695_run32_eq)

def box27686_30_gram695 : Tree 12 := .close 55 0x85b995b685b698739673b573957376926352b7327632b78185718621632197409610b3a9b398b19861a5b26592a38793b1939873b573a27382735273917381732173a65363526052537140313270a94097409140b79497a387a390a3a9835273a07375a1a471a371537143717031
private theorem box27686_30_gram695_checked : box27686_30_gram695.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram694_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram695_run (by decide +kernel)

private def box27686_30_gram696_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram694_right.bind (run row27686Orientation.signs 32 0x92659574967392739753765395b652969673b573957363527632547153719621632191409610b39861a5b79492a392839873a2738273527391732173a6537653635260523270a940974087a35273a073507375a1a37153717031))).map Grid.toRows)
private def box27686_30_gram696_run0 : Option (Grid 12) := box27686_30_gram696_run0Rows.map Grid.ofRows
private theorem box27686_30_gram696_run0_eq : (box27686_30_gram694_right.bind (run row27686Orientation.signs 32 0x92659574967392739753765395b652969673b573957363527632547153719621632191409610b39861a5b79492a392839873a2738273527391732173a6537653635260523270a940974087a35273a073507375a1a37153717031)) = box27686_30_gram696_run0 := by decide +kernel

private def box27686_30_gram696_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram696_run0.bind (run row27686Orientation.signs 13 0x92659574967392739753765395b652969673b573957363527632))).map Grid.toRows)
private def box27686_30_gram696_run32 : Option (Grid 12) := box27686_30_gram696_run32Rows.map Grid.ofRows
private theorem box27686_30_gram696_run32_eq : (box27686_30_gram696_run0.bind (run row27686Orientation.signs 13 0x92659574967392739753765395b652969673b573957363527632)) = box27686_30_gram696_run32 := by decide +kernel

private theorem box27686_30_gram696_run : box27686_30_gram694_right.bind (run row27686Orientation.signs 45 0x92659574967392739753765395b652969673b573957363527632547153719621632191409610b39861a5b79492a392839873a2738273527391732173a6537653635260523270a940974087a35273a073507375a1a37153717031) = box27686_30_gram696_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x92659574967392739753765395b652969673b573957363527632547153719621632191409610b39861a5b79492a392839873a2738273527391732173a6537653635260523270a940974087a35273a073507375a1a37153717031 box27686_30_gram696_run0_eq (box27686_30_gram696_run32_eq)

def box27686_30_gram696 : Tree 12 := .close 45 0x92659574967392739753765395b652969673b573957363527632547153719621632191409610b39861a5b79492a392839873a2738273527391732173a6537653635260523270a940974087a35273a073507375a1a37153717031
private theorem box27686_30_gram696_checked : box27686_30_gram696.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram694_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram696_run (by decide +kernel)

def box27686_30_gram694 : Tree 12 := .split 22 0xb783b39887939873a94097406320908398736052804140313270974087a384935273a3714371973170313270 1 7 (-102854215098940) box27686_30_gram695 box27686_30_gram696
private theorem box27686_30_gram694_checked : box27686_30_gram694.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram693_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram694_run box27686_30_gram694_left_eq box27686_30_gram694_right_eq box27686_30_gram695_checked box27686_30_gram696_checked

private def box27686_30_gram697_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram693_right.bind (run row27686Orientation.signs 9 0x7653635263206052a9405273327063717031))).map Grid.toRows)
private def box27686_30_gram697_run0 : Option (Grid 12) := box27686_30_gram697_run0Rows.map Grid.ofRows
private theorem box27686_30_gram697_run0_eq : (box27686_30_gram693_right.bind (run row27686Orientation.signs 9 0x7653635263206052a9405273327063717031)) = box27686_30_gram697_run0 := by decide +kernel

private theorem box27686_30_gram697_run : box27686_30_gram693_right.bind (run row27686Orientation.signs 9 0x7653635263206052a9405273327063717031) = box27686_30_gram697_run0 :=
  box27686_30_gram697_run0_eq

private def box27686_30_gram697_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram697_run0 0 0 1 7 (-102854215098940) false).map Grid.toRows)
private def box27686_30_gram697_left : Option (Grid 12) := box27686_30_gram697_leftRows.map Grid.ofRows
private theorem box27686_30_gram697_left_eq : splitChild? row27686Orientation.signs box27686_30_gram697_run0 0 0 1 7 (-102854215098940) false = box27686_30_gram697_left := by decide +kernel

private def box27686_30_gram697_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram697_run0 0 0 1 7 (-102854215098940) true).map Grid.toRows)
private def box27686_30_gram697_right : Option (Grid 12) := box27686_30_gram697_rightRows.map Grid.ofRows
private theorem box27686_30_gram697_right_eq : splitChild? row27686Orientation.signs box27686_30_gram697_run0 0 0 1 7 (-102854215098940) true = box27686_30_gram697_right := by decide +kernel

private def box27686_30_gram698_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram697_left.bind (run row27686Orientation.signs 32 0x98b696529621862192a086b9529696a561a596a392a398739573a2738273527391732173a6536352537196703270a9409740a62097a387a390a3a983a2735273a0737653607275a1a371637153717031))).map Grid.toRows)
private def box27686_30_gram698_run0 : Option (Grid 12) := box27686_30_gram698_run0Rows.map Grid.ofRows
private theorem box27686_30_gram698_run0_eq : (box27686_30_gram697_left.bind (run row27686Orientation.signs 32 0x98b696529621862192a086b9529696a561a596a392a398739573a2738273527391732173a6536352537196703270a9409740a62097a387a390a3a983a2735273a0737653607275a1a371637153717031)) = box27686_30_gram698_run0 := by decide +kernel

private def box27686_30_gram698_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram698_run0.bind (run row27686Orientation.signs 8 0x98b696529621862192a086b9529696a5))).map Grid.toRows)
private def box27686_30_gram698_run32 : Option (Grid 12) := box27686_30_gram698_run32Rows.map Grid.ofRows
private theorem box27686_30_gram698_run32_eq : (box27686_30_gram698_run0.bind (run row27686Orientation.signs 8 0x98b696529621862192a086b9529696a5)) = box27686_30_gram698_run32 := by decide +kernel

private theorem box27686_30_gram698_run : box27686_30_gram697_left.bind (run row27686Orientation.signs 40 0x98b696529621862192a086b9529696a561a596a392a398739573a2738273527391732173a6536352537196703270a9409740a62097a387a390a3a983a2735273a0737653607275a1a371637153717031) = box27686_30_gram698_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x98b696529621862192a086b9529696a561a596a392a398739573a2738273527391732173a6536352537196703270a9409740a62097a387a390a3a983a2735273a0737653607275a1a371637153717031 box27686_30_gram698_run0_eq (box27686_30_gram698_run32_eq)

def box27686_30_gram698 : Tree 12 := .close 40 0x98b696529621862192a086b9529696a561a596a392a398739573a2738273527391732173a6536352537196703270a9409740a62097a387a390a3a983a2735273a0737653607275a1a371637153717031
private theorem box27686_30_gram698_checked : box27686_30_gram698.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram697_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram698_run (by decide +kernel)

private def box27686_30_gram699_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram697_right.bind (run row27686Orientation.signs 32 0x926595749273975395629652753295b652969673b5739573b792769263527632632192a096709740b39892a39873a2735273217376536072635260527632547153715031403132709740b79497a387a390a3a98375a1a371537143717031))).map Grid.toRows)
private def box27686_30_gram699_run0 : Option (Grid 12) := box27686_30_gram699_run0Rows.map Grid.ofRows
private theorem box27686_30_gram699_run0_eq : (box27686_30_gram697_right.bind (run row27686Orientation.signs 32 0x926595749273975395629652753295b652969673b5739573b792769263527632632192a096709740b39892a39873a2735273217376536072635260527632547153715031403132709740b79497a387a390a3a98375a1a371537143717031)) = box27686_30_gram699_run0 := by decide +kernel

private def box27686_30_gram699_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram699_run0.bind (run row27686Orientation.signs 15 0x926595749273975395629652753295b652969673b5739573b79276926352))).map Grid.toRows)
private def box27686_30_gram699_run32 : Option (Grid 12) := box27686_30_gram699_run32Rows.map Grid.ofRows
private theorem box27686_30_gram699_run32_eq : (box27686_30_gram699_run0.bind (run row27686Orientation.signs 15 0x926595749273975395629652753295b652969673b5739573b79276926352)) = box27686_30_gram699_run32 := by decide +kernel

private theorem box27686_30_gram699_run : box27686_30_gram697_right.bind (run row27686Orientation.signs 47 0x926595749273975395629652753295b652969673b5739573b792769263527632632192a096709740b39892a39873a2735273217376536072635260527632547153715031403132709740b79497a387a390a3a98375a1a371537143717031) = box27686_30_gram699_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x926595749273975395629652753295b652969673b5739573b792769263527632632192a096709740b39892a39873a2735273217376536072635260527632547153715031403132709740b79497a387a390a3a98375a1a371537143717031 box27686_30_gram699_run0_eq (box27686_30_gram699_run32_eq)

def box27686_30_gram699 : Tree 12 := .close 47 0x926595749273975395629652753295b652969673b5739573b792769263527632632192a096709740b39892a39873a2735273217376536072635260527632547153715031403132709740b79497a387a390a3a98375a1a371537143717031
private theorem box27686_30_gram699_checked : box27686_30_gram699.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram697_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram699_run (by decide +kernel)

def box27686_30_gram697 : Tree 12 := .split 9 0x7653635263206052a9405273327063717031 1 7 (-102854215098940) box27686_30_gram698 box27686_30_gram699
private theorem box27686_30_gram697_checked : box27686_30_gram697.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram693_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram697_run box27686_30_gram697_left_eq box27686_30_gram697_right_eq box27686_30_gram698_checked box27686_30_gram699_checked

def box27686_30_gram693 : Tree 12 := .split 14 0x5031984080a3849384715371a041984087a380a3849375a1a471a371 3 7 (-19252040791285) box27686_30_gram694 box27686_30_gram697
private theorem box27686_30_gram693_checked : box27686_30_gram693.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram689_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram693_run box27686_30_gram693_left_eq box27686_30_gram693_right_eq box27686_30_gram694_checked box27686_30_gram697_checked

def box27686_30_gram689 : Tree 12 := .split 11 0x847198318431403187a3a07380739143a37143717031 1 10 (130499680364681) box27686_30_gram690 box27686_30_gram693
private theorem box27686_30_gram689_checked : box27686_30_gram689.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram679_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram689_run box27686_30_gram689_left_eq box27686_30_gram689_right_eq box27686_30_gram690_checked box27686_30_gram693_checked

def box27686_30_gram679 : Tree 12 := .split 0 0x0 1 7 (-108467895340889) box27686_30_gram680 box27686_30_gram689
theorem box27686_30_gram679_checked : box27686_30_gram679.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram678_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram679_run box27686_30_gram679_left_eq box27686_30_gram679_right_eq box27686_30_gram680_checked box27686_30_gram689_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
