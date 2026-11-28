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
private theorem box27686_30_gram853_run : box27686_30_gram852_left.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram852_left :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram852_left

private def box27686_30_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram852_left 0 0 3 7 (10076956707081) false).map Grid.toRows)
private def box27686_30_gram853_left : Option (Grid 12) := box27686_30_gram853_leftRows.map Grid.ofRows
private theorem box27686_30_gram853_left_eq : splitChild? row27686Orientation.signs box27686_30_gram852_left 0 0 3 7 (10076956707081) false = box27686_30_gram853_left := by decide +kernel

private def box27686_30_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram852_left 0 0 3 7 (10076956707081) true).map Grid.toRows)
private def box27686_30_gram853_right : Option (Grid 12) := box27686_30_gram853_rightRows.map Grid.ofRows
private theorem box27686_30_gram853_right_eq : splitChild? row27686Orientation.signs box27686_30_gram852_left 0 0 3 7 (10076956707081) true = box27686_30_gram853_right := by decide +kernel

private def box27686_30_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram853_left.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_30_gram854_run0 : Option (Grid 12) := box27686_30_gram854_run0Rows.map Grid.ofRows
private theorem box27686_30_gram854_run0_eq : (box27686_30_gram853_left.bind (run row27686Orientation.signs 1 0x9173)) = box27686_30_gram854_run0 := by decide +kernel

private theorem box27686_30_gram854_run : box27686_30_gram853_left.bind (run row27686Orientation.signs 1 0x9173) = box27686_30_gram854_run0 :=
  box27686_30_gram854_run0_eq

private def box27686_30_gram854_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram854_run0 0 0 1 7 (-108467895340889) false).map Grid.toRows)
private def box27686_30_gram854_left : Option (Grid 12) := box27686_30_gram854_leftRows.map Grid.ofRows
private theorem box27686_30_gram854_left_eq : splitChild? row27686Orientation.signs box27686_30_gram854_run0 0 0 1 7 (-108467895340889) false = box27686_30_gram854_left := by decide +kernel

private def box27686_30_gram854_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram854_run0 0 0 1 7 (-108467895340889) true).map Grid.toRows)
private def box27686_30_gram854_right : Option (Grid 12) := box27686_30_gram854_rightRows.map Grid.ofRows
private theorem box27686_30_gram854_right_eq : splitChild? row27686Orientation.signs box27686_30_gram854_run0 0 0 1 7 (-108467895340889) true = box27686_30_gram854_right := by decide +kernel

private def box27686_30_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram854_left.bind (run row27686Orientation.signs 21 0x98408493907380738471984084a787938493807398719740914087a340319143a471a371437197417031))).map Grid.toRows)
private def box27686_30_gram855_run0 : Option (Grid 12) := box27686_30_gram855_run0Rows.map Grid.ofRows
private theorem box27686_30_gram855_run0_eq : (box27686_30_gram854_left.bind (run row27686Orientation.signs 21 0x98408493907380738471984084a787938493807398719740914087a340319143a471a371437197417031)) = box27686_30_gram855_run0 := by decide +kernel

private theorem box27686_30_gram855_run : box27686_30_gram854_left.bind (run row27686Orientation.signs 21 0x98408493907380738471984084a787938493807398719740914087a340319143a471a371437197417031) = box27686_30_gram855_run0 :=
  box27686_30_gram855_run0_eq

private def box27686_30_gram855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram855_run0 0 0 1 10 (130499680364681) false).map Grid.toRows)
private def box27686_30_gram855_left : Option (Grid 12) := box27686_30_gram855_leftRows.map Grid.ofRows
private theorem box27686_30_gram855_left_eq : splitChild? row27686Orientation.signs box27686_30_gram855_run0 0 0 1 10 (130499680364681) false = box27686_30_gram855_left := by decide +kernel

private def box27686_30_gram855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram855_run0 0 0 1 10 (130499680364681) true).map Grid.toRows)
private def box27686_30_gram855_right : Option (Grid 12) := box27686_30_gram855_rightRows.map Grid.ofRows
private theorem box27686_30_gram855_right_eq : splitChild? row27686Orientation.signs box27686_30_gram855_run0 0 0 1 10 (130499680364681) true = box27686_30_gram855_right := by decide +kernel

private def box27686_30_gram856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram855_left.bind (run row27686Orientation.signs 12 0xa09490a3a983a341a490a940a094a983a073a471a371a341))).map Grid.toRows)
private def box27686_30_gram856_run0 : Option (Grid 12) := box27686_30_gram856_run0Rows.map Grid.ofRows
private theorem box27686_30_gram856_run0_eq : (box27686_30_gram855_left.bind (run row27686Orientation.signs 12 0xa09490a3a983a341a490a940a094a983a073a471a371a341)) = box27686_30_gram856_run0 := by decide +kernel

private theorem box27686_30_gram856_run : box27686_30_gram855_left.bind (run row27686Orientation.signs 12 0xa09490a3a983a341a490a940a094a983a073a471a371a341) = box27686_30_gram856_run0 :=
  box27686_30_gram856_run0_eq

def box27686_30_gram856 : Tree 12 := .close 12 0xa09490a3a983a341a490a940a094a983a073a471a371a341
private theorem box27686_30_gram856_checked : box27686_30_gram856.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram855_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram856_run (by decide +kernel)

private def box27686_30_gram857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram855_right.bind (run row27686Orientation.signs 9 0x97a387a3a983a341a940a983a07375a1a471))).map Grid.toRows)
private def box27686_30_gram857_run0 : Option (Grid 12) := box27686_30_gram857_run0Rows.map Grid.ofRows
private theorem box27686_30_gram857_run0_eq : (box27686_30_gram855_right.bind (run row27686Orientation.signs 9 0x97a387a3a983a341a940a983a07375a1a471)) = box27686_30_gram857_run0 := by decide +kernel

private theorem box27686_30_gram857_run : box27686_30_gram855_right.bind (run row27686Orientation.signs 9 0x97a387a3a983a341a940a983a07375a1a471) = box27686_30_gram857_run0 :=
  box27686_30_gram857_run0_eq

private def box27686_30_gram857_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram857_run0 0 0 3 7 (4211157207408) false).map Grid.toRows)
private def box27686_30_gram857_left : Option (Grid 12) := box27686_30_gram857_leftRows.map Grid.ofRows
private theorem box27686_30_gram857_left_eq : splitChild? row27686Orientation.signs box27686_30_gram857_run0 0 0 3 7 (4211157207408) false = box27686_30_gram857_left := by decide +kernel

private def box27686_30_gram857_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram857_run0 0 0 3 7 (4211157207408) true).map Grid.toRows)
private def box27686_30_gram857_right : Option (Grid 12) := box27686_30_gram857_rightRows.map Grid.ofRows
private theorem box27686_30_gram857_right_eq : splitChild? row27686Orientation.signs box27686_30_gram857_run0 0 0 3 7 (4211157207408) true = box27686_30_gram857_right := by decide +kernel

private def box27686_30_gram858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram857_left.bind (run row27686Orientation.signs 32 0x537252b6b573b273b732b3a9b7a8b2658793b573ba81b781a9409740b3a9b198b79497a387a38793b193a9839873527391738173a0739073a34140313270a9409740b39897a387a387939873a0739073537143717031))).map Grid.toRows)
private def box27686_30_gram858_run0 : Option (Grid 12) := box27686_30_gram858_run0Rows.map Grid.ofRows
private theorem box27686_30_gram858_run0_eq : (box27686_30_gram857_left.bind (run row27686Orientation.signs 32 0x537252b6b573b273b732b3a9b7a8b2658793b573ba81b781a9409740b3a9b198b79497a387a38793b193a9839873527391738173a0739073a34140313270a9409740b39897a387a387939873a0739073537143717031)) = box27686_30_gram858_run0 := by decide +kernel

private def box27686_30_gram858_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram858_run0.bind (run row27686Orientation.signs 11 0x537252b6b573b273b732b3a9b7a8b2658793b573ba81))).map Grid.toRows)
private def box27686_30_gram858_run32 : Option (Grid 12) := box27686_30_gram858_run32Rows.map Grid.ofRows
private theorem box27686_30_gram858_run32_eq : (box27686_30_gram858_run0.bind (run row27686Orientation.signs 11 0x537252b6b573b273b732b3a9b7a8b2658793b573ba81)) = box27686_30_gram858_run32 := by decide +kernel

private theorem box27686_30_gram858_run : box27686_30_gram857_left.bind (run row27686Orientation.signs 43 0x537252b6b573b273b732b3a9b7a8b2658793b573ba81b781a9409740b3a9b198b79497a387a38793b193a9839873527391738173a0739073a34140313270a9409740b39897a387a387939873a0739073537143717031) = box27686_30_gram858_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x537252b6b573b273b732b3a9b7a8b2658793b573ba81b781a9409740b3a9b198b79497a387a38793b193a9839873527391738173a0739073a34140313270a9409740b39897a387a387939873a0739073537143717031 box27686_30_gram858_run0_eq (box27686_30_gram858_run32_eq)

def box27686_30_gram858 : Tree 12 := .close 43 0x537252b6b573b273b732b3a9b7a8b2658793b573ba81b781a9409740b3a9b198b79497a387a38793b193a9839873527391738173a0739073a34140313270a9409740b39897a387a387939873a0739073537143717031
private theorem box27686_30_gram858_checked : box27686_30_gram858.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram857_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram858_run (by decide +kernel)

private def box27686_30_gram859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram857_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b7a8b3a8ba989873ba81a9409740b198917497a387a3b193a983987352738173a0739073a341403132709740b39887a387939873a37143717031))).map Grid.toRows)
private def box27686_30_gram859_run0 : Option (Grid 12) := box27686_30_gram859_run0Rows.map Grid.ofRows
private theorem box27686_30_gram859_run0_eq : (box27686_30_gram857_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b7a8b3a8ba989873ba81a9409740b198917497a387a3b193a983987352738173a0739073a341403132709740b39887a387939873a37143717031)) = box27686_30_gram859_run0 := by decide +kernel

private def box27686_30_gram859_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram859_run0.bind (run row27686Orientation.signs 1 0xb265))).map Grid.toRows)
private def box27686_30_gram859_run32 : Option (Grid 12) := box27686_30_gram859_run32Rows.map Grid.ofRows
private theorem box27686_30_gram859_run32_eq : (box27686_30_gram859_run0.bind (run row27686Orientation.signs 1 0xb265)) = box27686_30_gram859_run32 := by decide +kernel

private theorem box27686_30_gram859_run : box27686_30_gram857_right.bind (run row27686Orientation.signs 33 0xb265b573b273b753b7a8b3a8ba989873ba81a9409740b198917497a387a3b193a983987352738173a0739073a341403132709740b39887a387939873a37143717031) = box27686_30_gram859_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xb265b573b273b753b7a8b3a8ba989873ba81a9409740b198917497a387a3b193a983987352738173a0739073a341403132709740b39887a387939873a37143717031 box27686_30_gram859_run0_eq (box27686_30_gram859_run32_eq)

def box27686_30_gram859 : Tree 12 := .close 33 0xb265b573b273b753b7a8b3a8ba989873ba81a9409740b198917497a387a3b193a983987352738173a0739073a341403132709740b39887a387939873a37143717031
private theorem box27686_30_gram859_checked : box27686_30_gram859.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram857_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram859_run (by decide +kernel)

def box27686_30_gram857 : Tree 12 := .split 9 0x97a387a3a983a341a940a983a07375a1a471 3 7 (4211157207408) box27686_30_gram858 box27686_30_gram859
private theorem box27686_30_gram857_checked : box27686_30_gram857.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram855_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram857_run box27686_30_gram857_left_eq box27686_30_gram857_right_eq box27686_30_gram858_checked box27686_30_gram859_checked

def box27686_30_gram855 : Tree 12 := .split 21 0x98408493907380738471984084a787938493807398719740914087a340319143a471a371437197417031 1 10 (130499680364681) box27686_30_gram856 box27686_30_gram857
private theorem box27686_30_gram855_checked : box27686_30_gram855.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram854_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram855_run box27686_30_gram855_left_eq box27686_30_gram855_right_eq box27686_30_gram856_checked box27686_30_gram857_checked

private def box27686_30_gram860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram854_right.bind (run row27686Orientation.signs 10 0x927398319731403132709143a471a37143717031))).map Grid.toRows)
private def box27686_30_gram860_run0 : Option (Grid 12) := box27686_30_gram860_run0Rows.map Grid.ofRows
private theorem box27686_30_gram860_run0_eq : (box27686_30_gram854_right.bind (run row27686Orientation.signs 10 0x927398319731403132709143a471a37143717031)) = box27686_30_gram860_run0 := by decide +kernel

private theorem box27686_30_gram860_run : box27686_30_gram854_right.bind (run row27686Orientation.signs 10 0x927398319731403132709143a471a37143717031) = box27686_30_gram860_run0 :=
  box27686_30_gram860_run0_eq

private def box27686_30_gram860_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram860_run0 0 0 1 10 (130499680364681) false).map Grid.toRows)
private def box27686_30_gram860_left : Option (Grid 12) := box27686_30_gram860_leftRows.map Grid.ofRows
private theorem box27686_30_gram860_left_eq : splitChild? row27686Orientation.signs box27686_30_gram860_run0 0 0 1 10 (130499680364681) false = box27686_30_gram860_left := by decide +kernel

private def box27686_30_gram860_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram860_run0 0 0 1 10 (130499680364681) true).map Grid.toRows)
private def box27686_30_gram860_right : Option (Grid 12) := box27686_30_gram860_rightRows.map Grid.ofRows
private theorem box27686_30_gram860_right_eq : splitChild? row27686Orientation.signs box27686_30_gram860_run0 0 0 1 10 (130499680364681) true = box27686_30_gram860_right := by decide +kernel

private def box27686_30_gram861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram860_left.bind (run row27686Orientation.signs 32 0xb265b573b792b265b573b792b265b573b792b7a8b265b573b792ba81b398b198b2659873b5738173b792a9409740b265b573b792b26590a38793b573b78192a0a9409740b39892a390a387939873a27352733270a9409740b198b794917490a3b193978398738173a073a05170515031a9409140b398917487a38793a98397839873a073507398715371a341974087a375a1a471a371a341))).map Grid.toRows)
private def box27686_30_gram861_run0 : Option (Grid 12) := box27686_30_gram861_run0Rows.map Grid.ofRows
private theorem box27686_30_gram861_run0_eq : (box27686_30_gram860_left.bind (run row27686Orientation.signs 32 0xb265b573b792b265b573b792b265b573b792b7a8b265b573b792ba81b398b198b2659873b5738173b792a9409740b265b573b792b26590a38793b573b78192a0a9409740b39892a390a387939873a27352733270a9409740b198b794917490a3b193978398738173a073a05170515031a9409140b398917487a38793a98397839873a073507398715371a341974087a375a1a471a371a341)) = box27686_30_gram861_run0 := by decide +kernel

private def box27686_30_gram861_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram861_run0.bind (run row27686Orientation.signs 32 0xb265b573b792b265b573b792b265b573b792b7a8b265b573b792ba81b398b198b2659873b5738173b792a9409740b265b573b792b26590a38793b573b78192a0a9409740b39892a390a387939873a27352733270a9409740))).map Grid.toRows)
private def box27686_30_gram861_run32 : Option (Grid 12) := box27686_30_gram861_run32Rows.map Grid.ofRows
private theorem box27686_30_gram861_run32_eq : (box27686_30_gram861_run0.bind (run row27686Orientation.signs 32 0xb265b573b792b265b573b792b265b573b792b7a8b265b573b792ba81b398b198b2659873b5738173b792a9409740b265b573b792b26590a38793b573b78192a0a9409740b39892a390a387939873a27352733270a9409740)) = box27686_30_gram861_run32 := by decide +kernel

private def box27686_30_gram861_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram861_run32.bind (run row27686Orientation.signs 12 0xb265b573b792b265b573b792b265b573b792b7a8b265b573))).map Grid.toRows)
private def box27686_30_gram861_run64 : Option (Grid 12) := box27686_30_gram861_run64Rows.map Grid.ofRows
private theorem box27686_30_gram861_run64_eq : (box27686_30_gram861_run32.bind (run row27686Orientation.signs 12 0xb265b573b792b265b573b792b265b573b792b7a8b265b573)) = box27686_30_gram861_run64 := by decide +kernel

private theorem box27686_30_gram861_run : box27686_30_gram860_left.bind (run row27686Orientation.signs 76 0xb265b573b792b265b573b792b265b573b792b7a8b265b573b792ba81b398b198b2659873b5738173b792a9409740b265b573b792b26590a38793b573b78192a0a9409740b39892a390a387939873a27352733270a9409740b198b794917490a3b193978398738173a073a05170515031a9409140b398917487a38793a98397839873a073507398715371a341974087a375a1a471a371a341) = box27686_30_gram861_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0xb265b573b792b265b573b792b265b573b792b7a8b265b573b792ba81b398b198b2659873b5738173b792a9409740b265b573b792b26590a38793b573b78192a0a9409740b39892a390a387939873a27352733270a9409740b198b794917490a3b193978398738173a073a05170515031a9409140b398917487a38793a98397839873a073507398715371a341974087a375a1a471a371a341 box27686_30_gram861_run0_eq (run_from_eq row27686Orientation.signs 32 12 0xb265b573b792b265b573b792b265b573b792b7a8b265b573b792ba81b398b198b2659873b5738173b792a9409740b265b573b792b26590a38793b573b78192a0a9409740b39892a390a387939873a27352733270a9409740 box27686_30_gram861_run32_eq (box27686_30_gram861_run64_eq))

private def box27686_30_gram861_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram861_run64 0 0 3 7 (4211157207408) false).map Grid.toRows)
private def box27686_30_gram861_left : Option (Grid 12) := box27686_30_gram861_leftRows.map Grid.ofRows
private theorem box27686_30_gram861_left_eq : splitChild? row27686Orientation.signs box27686_30_gram861_run64 0 0 3 7 (4211157207408) false = box27686_30_gram861_left := by decide +kernel

private def box27686_30_gram861_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram861_run64 0 0 3 7 (4211157207408) true).map Grid.toRows)
private def box27686_30_gram861_right : Option (Grid 12) := box27686_30_gram861_rightRows.map Grid.ofRows
private theorem box27686_30_gram861_right_eq : splitChild? row27686Orientation.signs box27686_30_gram861_run64 0 0 3 7 (4211157207408) true = box27686_30_gram861_right := by decide +kernel

private def box27686_30_gram862_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram861_left.bind (run row27686Orientation.signs 26 0x7320321021b8b1a5b265ba73b5738273527381732173b7323270b7a8b398b26598a387a38793b5735273b792a371537170313270))).map Grid.toRows)
private def box27686_30_gram862_run0 : Option (Grid 12) := box27686_30_gram862_run0Rows.map Grid.ofRows
private theorem box27686_30_gram862_run0_eq : (box27686_30_gram861_left.bind (run row27686Orientation.signs 26 0x7320321021b8b1a5b265ba73b5738273527381732173b7323270b7a8b398b26598a387a38793b5735273b792a371537170313270)) = box27686_30_gram862_run0 := by decide +kernel

private theorem box27686_30_gram862_run : box27686_30_gram861_left.bind (run row27686Orientation.signs 26 0x7320321021b8b1a5b265ba73b5738273527381732173b7323270b7a8b398b26598a387a38793b5735273b792a371537170313270) = box27686_30_gram862_run0 :=
  box27686_30_gram862_run0_eq

def box27686_30_gram862 : Tree 12 := .close 26 0x7320321021b8b1a5b265ba73b5738273527381732173b7323270b7a8b398b26598a387a38793b5735273b792a371537170313270
private theorem box27686_30_gram862_checked : box27686_30_gram862.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram861_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram862_run (by decide +kernel)

private def box27686_30_gram863_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram861_right.bind (run row27686Orientation.signs 32 0x7320321021b8b1a5b265ba73b573827352738173b7328741a341a4903270a940b7a8b39884a7b265a09498a387a390a387938493a983b573527381732173a073b792a3715371437170313270))).map Grid.toRows)
private def box27686_30_gram863_run0 : Option (Grid 12) := box27686_30_gram863_run0Rows.map Grid.ofRows
private theorem box27686_30_gram863_run0_eq : (box27686_30_gram861_right.bind (run row27686Orientation.signs 32 0x7320321021b8b1a5b265ba73b573827352738173b7328741a341a4903270a940b7a8b39884a7b265a09498a387a390a387938493a983b573527381732173a073b792a3715371437170313270)) = box27686_30_gram863_run0 := by decide +kernel

private def box27686_30_gram863_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram863_run0.bind (run row27686Orientation.signs 6 0x7320321021b8b1a5b265ba73))).map Grid.toRows)
private def box27686_30_gram863_run32 : Option (Grid 12) := box27686_30_gram863_run32Rows.map Grid.ofRows
private theorem box27686_30_gram863_run32_eq : (box27686_30_gram863_run0.bind (run row27686Orientation.signs 6 0x7320321021b8b1a5b265ba73)) = box27686_30_gram863_run32 := by decide +kernel

private theorem box27686_30_gram863_run : box27686_30_gram861_right.bind (run row27686Orientation.signs 38 0x7320321021b8b1a5b265ba73b573827352738173b7328741a341a4903270a940b7a8b39884a7b265a09498a387a390a387938493a983b573527381732173a073b792a3715371437170313270) = box27686_30_gram863_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x7320321021b8b1a5b265ba73b573827352738173b7328741a341a4903270a940b7a8b39884a7b265a09498a387a390a387938493a983b573527381732173a073b792a3715371437170313270 box27686_30_gram863_run0_eq (box27686_30_gram863_run32_eq)

def box27686_30_gram863 : Tree 12 := .close 38 0x7320321021b8b1a5b265ba73b573827352738173b7328741a341a4903270a940b7a8b39884a7b265a09498a387a390a387938493a983b573527381732173a073b792a3715371437170313270
private theorem box27686_30_gram863_checked : box27686_30_gram863.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram861_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram863_run (by decide +kernel)

def box27686_30_gram861 : Tree 12 := .split 76 0xb265b573b792b265b573b792b265b573b792b7a8b265b573b792ba81b398b198b2659873b5738173b792a9409740b265b573b792b26590a38793b573b78192a0a9409740b39892a390a387939873a27352733270a9409740b198b794917490a3b193978398738173a073a05170515031a9409140b398917487a38793a98397839873a073507398715371a341974087a375a1a471a371a341 3 7 (4211157207408) box27686_30_gram862 box27686_30_gram863
private theorem box27686_30_gram861_checked : box27686_30_gram861.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram860_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram861_run box27686_30_gram861_left_eq box27686_30_gram861_right_eq box27686_30_gram862_checked box27686_30_gram863_checked

private def box27686_30_gram864_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram860_right.bind (run row27686Orientation.signs 12 0x98408493847198408493807384a787a387a175a1a471a341))).map Grid.toRows)
private def box27686_30_gram864_run0 : Option (Grid 12) := box27686_30_gram864_run0Rows.map Grid.ofRows
private theorem box27686_30_gram864_run0_eq : (box27686_30_gram860_right.bind (run row27686Orientation.signs 12 0x98408493847198408493807384a787a387a175a1a471a341)) = box27686_30_gram864_run0 := by decide +kernel

private theorem box27686_30_gram864_run : box27686_30_gram860_right.bind (run row27686Orientation.signs 12 0x98408493847198408493807384a787a387a175a1a471a341) = box27686_30_gram864_run0 :=
  box27686_30_gram864_run0_eq

private def box27686_30_gram864_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram864_run0 0 0 3 7 (4211157207408) false).map Grid.toRows)
private def box27686_30_gram864_left : Option (Grid 12) := box27686_30_gram864_leftRows.map Grid.ofRows
private theorem box27686_30_gram864_left_eq : splitChild? row27686Orientation.signs box27686_30_gram864_run0 0 0 3 7 (4211157207408) false = box27686_30_gram864_left := by decide +kernel

private def box27686_30_gram864_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram864_run0 0 0 3 7 (4211157207408) true).map Grid.toRows)
private def box27686_30_gram864_right : Option (Grid 12) := box27686_30_gram864_rightRows.map Grid.ofRows
private theorem box27686_30_gram864_right_eq : splitChild? row27686Orientation.signs box27686_30_gram864_run0 0 0 3 7 (4211157207408) true = box27686_30_gram864_right := by decide +kernel

private def box27686_30_gram865_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram864_left.bind (run row27686Orientation.signs 12 0xb783b39887939873a940974087a3a983a073a37170313270))).map Grid.toRows)
private def box27686_30_gram865_run0 : Option (Grid 12) := box27686_30_gram865_run0Rows.map Grid.ofRows
private theorem box27686_30_gram865_run0_eq : (box27686_30_gram864_left.bind (run row27686Orientation.signs 12 0xb783b39887939873a940974087a3a983a073a37170313270)) = box27686_30_gram865_run0 := by decide +kernel

private theorem box27686_30_gram865_run : box27686_30_gram864_left.bind (run row27686Orientation.signs 12 0xb783b39887939873a940974087a3a983a073a37170313270) = box27686_30_gram865_run0 :=
  box27686_30_gram865_run0_eq

private def box27686_30_gram865_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram865_run0 0 0 1 7 (-102854215098940) false).map Grid.toRows)
private def box27686_30_gram865_left : Option (Grid 12) := box27686_30_gram865_leftRows.map Grid.ofRows
private theorem box27686_30_gram865_left_eq : splitChild? row27686Orientation.signs box27686_30_gram865_run0 0 0 1 7 (-102854215098940) false = box27686_30_gram865_left := by decide +kernel

private def box27686_30_gram865_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram865_run0 0 0 1 7 (-102854215098940) true).map Grid.toRows)
private def box27686_30_gram865_right : Option (Grid 12) := box27686_30_gram865_rightRows.map Grid.ofRows
private theorem box27686_30_gram865_right_eq : splitChild? row27686Orientation.signs box27686_30_gram865_run0 0 0 1 7 (-102854215098940) true = box27686_30_gram865_right := by decide +kernel

private def box27686_30_gram866_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram865_left.bind (run row27686Orientation.signs 19 0x85b995b8b5989873b5739573857395719740b7949574917497a387a3a9838571a37153717031))).map Grid.toRows)
private def box27686_30_gram866_run0 : Option (Grid 12) := box27686_30_gram866_run0Rows.map Grid.ofRows
private theorem box27686_30_gram866_run0_eq : (box27686_30_gram865_left.bind (run row27686Orientation.signs 19 0x85b995b8b5989873b5739573857395719740b7949574917497a387a3a9838571a37153717031)) = box27686_30_gram866_run0 := by decide +kernel

private theorem box27686_30_gram866_run : box27686_30_gram865_left.bind (run row27686Orientation.signs 19 0x85b995b8b5989873b5739573857395719740b7949574917497a387a3a9838571a37153717031) = box27686_30_gram866_run0 :=
  box27686_30_gram866_run0_eq

def box27686_30_gram866 : Tree 12 := .close 19 0x85b995b8b5989873b5739573857395719740b7949574917497a387a3a9838571a37153717031
private theorem box27686_30_gram866_checked : box27686_30_gram866.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram865_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram866_run (by decide +kernel)

private def box27686_30_gram867_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram865_right.bind (run row27686Orientation.signs 32 0x926595749783965275818751962192a09670a9409740914085b995b8b59892a387939873b57395738573a2735273217376926152605295718571547153715031403192a032709740b79497a387a395a390a3a983a27352732173a073914375a1a371537143717031))).map Grid.toRows)
private def box27686_30_gram867_run0 : Option (Grid 12) := box27686_30_gram867_run0Rows.map Grid.ofRows
private theorem box27686_30_gram867_run0_eq : (box27686_30_gram865_right.bind (run row27686Orientation.signs 32 0x926595749783965275818751962192a09670a9409740914085b995b8b59892a387939873b57395738573a2735273217376926152605295718571547153715031403192a032709740b79497a387a395a390a3a983a27352732173a073914375a1a371537143717031)) = box27686_30_gram867_run0 := by decide +kernel

private def box27686_30_gram867_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram867_run0.bind (run row27686Orientation.signs 20 0x926595749783965275818751962192a09670a9409740914085b995b8b59892a387939873b5739573))).map Grid.toRows)
private def box27686_30_gram867_run32 : Option (Grid 12) := box27686_30_gram867_run32Rows.map Grid.ofRows
private theorem box27686_30_gram867_run32_eq : (box27686_30_gram867_run0.bind (run row27686Orientation.signs 20 0x926595749783965275818751962192a09670a9409740914085b995b8b59892a387939873b5739573)) = box27686_30_gram867_run32 := by decide +kernel

private theorem box27686_30_gram867_run : box27686_30_gram865_right.bind (run row27686Orientation.signs 52 0x926595749783965275818751962192a09670a9409740914085b995b8b59892a387939873b57395738573a2735273217376926152605295718571547153715031403192a032709740b79497a387a395a390a3a983a27352732173a073914375a1a371537143717031) = box27686_30_gram867_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x926595749783965275818751962192a09670a9409740914085b995b8b59892a387939873b57395738573a2735273217376926152605295718571547153715031403192a032709740b79497a387a395a390a3a983a27352732173a073914375a1a371537143717031 box27686_30_gram867_run0_eq (box27686_30_gram867_run32_eq)

def box27686_30_gram867 : Tree 12 := .close 52 0x926595749783965275818751962192a09670a9409740914085b995b8b59892a387939873b57395738573a2735273217376926152605295718571547153715031403192a032709740b79497a387a395a390a3a983a27352732173a073914375a1a371537143717031
private theorem box27686_30_gram867_checked : box27686_30_gram867.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram865_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram867_run (by decide +kernel)

def box27686_30_gram865 : Tree 12 := .split 12 0xb783b39887939873a940974087a3a983a073a37170313270 1 7 (-102854215098940) box27686_30_gram866 box27686_30_gram867
private theorem box27686_30_gram865_checked : box27686_30_gram865.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram864_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram865_run box27686_30_gram865_left_eq box27686_30_gram865_right_eq box27686_30_gram866_checked box27686_30_gram867_checked

private def box27686_30_gram868_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram864_right.bind (run row27686Orientation.signs 14 0xb39887939873a940974087a3a983a073a3414031a371437170313270))).map Grid.toRows)
private def box27686_30_gram868_run0 : Option (Grid 12) := box27686_30_gram868_run0Rows.map Grid.ofRows
private theorem box27686_30_gram868_run0_eq : (box27686_30_gram864_right.bind (run row27686Orientation.signs 14 0xb39887939873a940974087a3a983a073a3414031a371437170313270)) = box27686_30_gram868_run0 := by decide +kernel

private theorem box27686_30_gram868_run : box27686_30_gram864_right.bind (run row27686Orientation.signs 14 0xb39887939873a940974087a3a983a073a3414031a371437170313270) = box27686_30_gram868_run0 :=
  box27686_30_gram868_run0_eq

private def box27686_30_gram868_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram868_run0 0 0 1 7 (-102854215098940) false).map Grid.toRows)
private def box27686_30_gram868_left : Option (Grid 12) := box27686_30_gram868_leftRows.map Grid.ofRows
private theorem box27686_30_gram868_left_eq : splitChild? row27686Orientation.signs box27686_30_gram868_run0 0 0 1 7 (-102854215098940) false = box27686_30_gram868_left := by decide +kernel

private def box27686_30_gram868_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram868_run0 0 0 1 7 (-102854215098940) true).map Grid.toRows)
private def box27686_30_gram868_right : Option (Grid 12) := box27686_30_gram868_rightRows.map Grid.ofRows
private theorem box27686_30_gram868_right_eq : splitChild? row27686Orientation.signs box27686_30_gram868_run0 0 0 1 7 (-102854215098940) true = box27686_30_gram868_right := by decide +kernel

private def box27686_30_gram869_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram868_left.bind (run row27686Orientation.signs 11 0x93a8a9839873a940974087a390a3a073a471a3717031))).map Grid.toRows)
private def box27686_30_gram869_run0 : Option (Grid 12) := box27686_30_gram869_run0Rows.map Grid.ofRows
private theorem box27686_30_gram869_run0_eq : (box27686_30_gram868_left.bind (run row27686Orientation.signs 11 0x93a8a9839873a940974087a390a3a073a471a3717031)) = box27686_30_gram869_run0 := by decide +kernel

private theorem box27686_30_gram869_run : box27686_30_gram868_left.bind (run row27686Orientation.signs 11 0x93a8a9839873a940974087a390a3a073a471a3717031) = box27686_30_gram869_run0 :=
  box27686_30_gram869_run0_eq

def box27686_30_gram869 : Tree 12 := .close 11 0x93a8a9839873a940974087a390a3a073a471a3717031
private theorem box27686_30_gram869_checked : box27686_30_gram869.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram868_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram869_run (by decide +kernel)

private def box27686_30_gram870_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram868_right.bind (run row27686Orientation.signs 31 0x845185b995b8b5989873b57395738573b792957185715471537192a0a9409740b79497a387a395a390a38493a983a273a073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram870_run0 : Option (Grid 12) := box27686_30_gram870_run0Rows.map Grid.ofRows
private theorem box27686_30_gram870_run0_eq : (box27686_30_gram868_right.bind (run row27686Orientation.signs 31 0x845185b995b8b5989873b57395738573b792957185715471537192a0a9409740b79497a387a395a390a38493a983a273a073914375a1a471a37143717031)) = box27686_30_gram870_run0 := by decide +kernel

private theorem box27686_30_gram870_run : box27686_30_gram868_right.bind (run row27686Orientation.signs 31 0x845185b995b8b5989873b57395738573b792957185715471537192a0a9409740b79497a387a395a390a38493a983a273a073914375a1a471a37143717031) = box27686_30_gram870_run0 :=
  box27686_30_gram870_run0_eq

def box27686_30_gram870 : Tree 12 := .close 31 0x845185b995b8b5989873b57395738573b792957185715471537192a0a9409740b79497a387a395a390a38493a983a273a073914375a1a471a37143717031
private theorem box27686_30_gram870_checked : box27686_30_gram870.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram868_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram870_run (by decide +kernel)

def box27686_30_gram868 : Tree 12 := .split 14 0xb39887939873a940974087a3a983a073a3414031a371437170313270 1 7 (-102854215098940) box27686_30_gram869 box27686_30_gram870
private theorem box27686_30_gram868_checked : box27686_30_gram868.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram864_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram868_run box27686_30_gram868_left_eq box27686_30_gram868_right_eq box27686_30_gram869_checked box27686_30_gram870_checked

def box27686_30_gram864 : Tree 12 := .split 12 0x98408493847198408493807384a787a387a175a1a471a341 3 7 (4211157207408) box27686_30_gram865 box27686_30_gram868
private theorem box27686_30_gram864_checked : box27686_30_gram864.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram860_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram864_run box27686_30_gram864_left_eq box27686_30_gram864_right_eq box27686_30_gram865_checked box27686_30_gram868_checked

def box27686_30_gram860 : Tree 12 := .split 10 0x927398319731403132709143a471a37143717031 1 10 (130499680364681) box27686_30_gram861 box27686_30_gram864
private theorem box27686_30_gram860_checked : box27686_30_gram860.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram854_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram860_run box27686_30_gram860_left_eq box27686_30_gram860_right_eq box27686_30_gram861_checked box27686_30_gram864_checked

def box27686_30_gram854 : Tree 12 := .split 1 0x9173 1 7 (-108467895340889) box27686_30_gram855 box27686_30_gram860
private theorem box27686_30_gram854_checked : box27686_30_gram854.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram853_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram854_run box27686_30_gram854_left_eq box27686_30_gram854_right_eq box27686_30_gram855_checked box27686_30_gram860_checked

private def box27686_30_gram871_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram853_right.bind (run row27686Orientation.signs 1 0x9173))).map Grid.toRows)
private def box27686_30_gram871_run0 : Option (Grid 12) := box27686_30_gram871_run0Rows.map Grid.ofRows
private theorem box27686_30_gram871_run0_eq : (box27686_30_gram853_right.bind (run row27686Orientation.signs 1 0x9173)) = box27686_30_gram871_run0 := by decide +kernel

private theorem box27686_30_gram871_run : box27686_30_gram853_right.bind (run row27686Orientation.signs 1 0x9173) = box27686_30_gram871_run0 :=
  box27686_30_gram871_run0_eq

private def box27686_30_gram871_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram871_run0 0 0 1 7 (-108467895340889) false).map Grid.toRows)
private def box27686_30_gram871_left : Option (Grid 12) := box27686_30_gram871_leftRows.map Grid.ofRows
private theorem box27686_30_gram871_left_eq : splitChild? row27686Orientation.signs box27686_30_gram871_run0 0 0 1 7 (-108467895340889) false = box27686_30_gram871_left := by decide +kernel

private def box27686_30_gram871_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram871_run0 0 0 1 7 (-108467895340889) true).map Grid.toRows)
private def box27686_30_gram871_right : Option (Grid 12) := box27686_30_gram871_rightRows.map Grid.ofRows
private theorem box27686_30_gram871_right_eq : splitChild? row27686Orientation.signs box27686_30_gram871_run0 0 0 1 7 (-108467895340889) true = box27686_30_gram871_right := by decide +kernel

private def box27686_30_gram872_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram871_left.bind (run row27686Orientation.signs 17 0x984084a787938493907380739871974087a35073a34140319143a471437197417031))).map Grid.toRows)
private def box27686_30_gram872_run0 : Option (Grid 12) := box27686_30_gram872_run0Rows.map Grid.ofRows
private theorem box27686_30_gram872_run0_eq : (box27686_30_gram871_left.bind (run row27686Orientation.signs 17 0x984084a787938493907380739871974087a35073a34140319143a471437197417031)) = box27686_30_gram872_run0 := by decide +kernel

private theorem box27686_30_gram872_run : box27686_30_gram871_left.bind (run row27686Orientation.signs 17 0x984084a787938493907380739871974087a35073a34140319143a471437197417031) = box27686_30_gram872_run0 :=
  box27686_30_gram872_run0_eq

private def box27686_30_gram872_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram872_run0 0 0 1 10 (130499680364681) false).map Grid.toRows)
private def box27686_30_gram872_left : Option (Grid 12) := box27686_30_gram872_leftRows.map Grid.ofRows
private theorem box27686_30_gram872_left_eq : splitChild? row27686Orientation.signs box27686_30_gram872_run0 0 0 1 10 (130499680364681) false = box27686_30_gram872_left := by decide +kernel

private def box27686_30_gram872_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram872_run0 0 0 1 10 (130499680364681) true).map Grid.toRows)
private def box27686_30_gram872_right : Option (Grid 12) := box27686_30_gram872_rightRows.map Grid.ofRows
private theorem box27686_30_gram872_right_eq : splitChild? row27686Orientation.signs box27686_30_gram872_run0 0 0 1 10 (130499680364681) true = box27686_30_gram872_right := by decide +kernel

private def box27686_30_gram873_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram872_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341))).map Grid.toRows)
private def box27686_30_gram873_run0 : Option (Grid 12) := box27686_30_gram873_run0Rows.map Grid.ofRows
private theorem box27686_30_gram873_run0_eq : (box27686_30_gram872_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341)) = box27686_30_gram873_run0 := by decide +kernel

private theorem box27686_30_gram873_run : box27686_30_gram872_left.bind (run row27686Orientation.signs 5 0xa094a983a073a471a341) = box27686_30_gram873_run0 :=
  box27686_30_gram873_run0_eq

def box27686_30_gram873 : Tree 12 := .close 5 0xa094a983a073a471a341
private theorem box27686_30_gram873_checked : box27686_30_gram873.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram872_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram873_run (by decide +kernel)

private def box27686_30_gram874_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram872_right.bind (run row27686Orientation.signs 21 0x40a8a09490a38493a9838073a3414031a49043a987a390a3a983a341a490a940a983a073a471a051a341))).map Grid.toRows)
private def box27686_30_gram874_run0 : Option (Grid 12) := box27686_30_gram874_run0Rows.map Grid.ofRows
private theorem box27686_30_gram874_run0_eq : (box27686_30_gram872_right.bind (run row27686Orientation.signs 21 0x40a8a09490a38493a9838073a3414031a49043a987a390a3a983a341a490a940a983a073a471a051a341)) = box27686_30_gram874_run0 := by decide +kernel

private theorem box27686_30_gram874_run : box27686_30_gram872_right.bind (run row27686Orientation.signs 21 0x40a8a09490a38493a9838073a3414031a49043a987a390a3a983a341a490a940a983a073a471a051a341) = box27686_30_gram874_run0 :=
  box27686_30_gram874_run0_eq

def box27686_30_gram874 : Tree 12 := .close 21 0x40a8a09490a38493a9838073a3414031a49043a987a390a3a983a341a490a940a983a073a471a051a341
private theorem box27686_30_gram874_checked : box27686_30_gram874.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram872_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram874_run (by decide +kernel)

def box27686_30_gram872 : Tree 12 := .split 17 0x984084a787938493907380739871974087a35073a34140319143a471437197417031 1 10 (130499680364681) box27686_30_gram873 box27686_30_gram874
private theorem box27686_30_gram872_checked : box27686_30_gram872.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram871_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram872_run box27686_30_gram872_left_eq box27686_30_gram872_right_eq box27686_30_gram873_checked box27686_30_gram874_checked

private def box27686_30_gram875_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram871_right.bind (run row27686Orientation.signs 28 0x87938493987398408471879384938073984084a78793849392739073807398719740914087a3a341403132709143a471a371437197417031))).map Grid.toRows)
private def box27686_30_gram875_run0 : Option (Grid 12) := box27686_30_gram875_run0Rows.map Grid.ofRows
private theorem box27686_30_gram875_run0_eq : (box27686_30_gram871_right.bind (run row27686Orientation.signs 28 0x87938493987398408471879384938073984084a78793849392739073807398719740914087a3a341403132709143a471a371437197417031)) = box27686_30_gram875_run0 := by decide +kernel

private theorem box27686_30_gram875_run : box27686_30_gram871_right.bind (run row27686Orientation.signs 28 0x87938493987398408471879384938073984084a78793849392739073807398719740914087a3a341403132709143a471a371437197417031) = box27686_30_gram875_run0 :=
  box27686_30_gram875_run0_eq

private def box27686_30_gram875_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram875_run0 0 0 1 10 (130499680364681) false).map Grid.toRows)
private def box27686_30_gram875_left : Option (Grid 12) := box27686_30_gram875_leftRows.map Grid.ofRows
private theorem box27686_30_gram875_left_eq : splitChild? row27686Orientation.signs box27686_30_gram875_run0 0 0 1 10 (130499680364681) false = box27686_30_gram875_left := by decide +kernel

private def box27686_30_gram875_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram875_run0 0 0 1 10 (130499680364681) true).map Grid.toRows)
private def box27686_30_gram875_right : Option (Grid 12) := box27686_30_gram875_rightRows.map Grid.ofRows
private theorem box27686_30_gram875_right_eq : splitChild? row27686Orientation.signs box27686_30_gram875_run0 0 0 1 10 (130499680364681) true = box27686_30_gram875_right := by decide +kernel

private def box27686_30_gram876_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram875_left.bind (run row27686Orientation.signs 32 0xa194a174a9839173a34197a0a490a37090a4a094a08490a3a9838073a09180918471a341a490a94091a4917497a387a390a3a9838173a073a341a94087a3a983a073a471a371a341))).map Grid.toRows)
private def box27686_30_gram876_run0 : Option (Grid 12) := box27686_30_gram876_run0Rows.map Grid.ofRows
private theorem box27686_30_gram876_run0_eq : (box27686_30_gram875_left.bind (run row27686Orientation.signs 32 0xa194a174a9839173a34197a0a490a37090a4a094a08490a3a9838073a09180918471a341a490a94091a4917497a387a390a3a9838173a073a341a94087a3a983a073a471a371a341)) = box27686_30_gram876_run0 := by decide +kernel

private def box27686_30_gram876_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram876_run0.bind (run row27686Orientation.signs 4 0xa194a174a9839173))).map Grid.toRows)
private def box27686_30_gram876_run32 : Option (Grid 12) := box27686_30_gram876_run32Rows.map Grid.ofRows
private theorem box27686_30_gram876_run32_eq : (box27686_30_gram876_run0.bind (run row27686Orientation.signs 4 0xa194a174a9839173)) = box27686_30_gram876_run32 := by decide +kernel

private theorem box27686_30_gram876_run : box27686_30_gram875_left.bind (run row27686Orientation.signs 36 0xa194a174a9839173a34197a0a490a37090a4a094a08490a3a9838073a09180918471a341a490a94091a4917497a387a390a3a9838173a073a341a94087a3a983a073a471a371a341) = box27686_30_gram876_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xa194a174a9839173a34197a0a490a37090a4a094a08490a3a9838073a09180918471a341a490a94091a4917497a387a390a3a9838173a073a341a94087a3a983a073a471a371a341 box27686_30_gram876_run0_eq (box27686_30_gram876_run32_eq)

def box27686_30_gram876 : Tree 12 := .close 36 0xa194a174a9839173a34197a0a490a37090a4a094a08490a3a9838073a09180918471a341a490a94091a4917497a387a390a3a9838173a073a341a94087a3a983a073a471a371a341
private theorem box27686_30_gram876_checked : box27686_30_gram876.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram875_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram876_run (by decide +kernel)

private def box27686_30_gram877_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram875_right.bind (run row27686Orientation.signs 14 0xa940974090a3a0515031a94087a3a983a07350735371a34175a1a471))).map Grid.toRows)
private def box27686_30_gram877_run0 : Option (Grid 12) := box27686_30_gram877_run0Rows.map Grid.ofRows
private theorem box27686_30_gram877_run0_eq : (box27686_30_gram875_right.bind (run row27686Orientation.signs 14 0xa940974090a3a0515031a94087a3a983a07350735371a34175a1a471)) = box27686_30_gram877_run0 := by decide +kernel

private theorem box27686_30_gram877_run : box27686_30_gram875_right.bind (run row27686Orientation.signs 14 0xa940974090a3a0515031a94087a3a983a07350735371a34175a1a471) = box27686_30_gram877_run0 :=
  box27686_30_gram877_run0_eq

private def box27686_30_gram877_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram877_run0 0 0 3 7 (15942756206754) false).map Grid.toRows)
private def box27686_30_gram877_left : Option (Grid 12) := box27686_30_gram877_leftRows.map Grid.ofRows
private theorem box27686_30_gram877_left_eq : splitChild? row27686Orientation.signs box27686_30_gram877_run0 0 0 3 7 (15942756206754) false = box27686_30_gram877_left := by decide +kernel

private def box27686_30_gram877_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram877_run0 0 0 3 7 (15942756206754) true).map Grid.toRows)
private def box27686_30_gram877_right : Option (Grid 12) := box27686_30_gram877_rightRows.map Grid.ofRows
private theorem box27686_30_gram877_right_eq : splitChild? row27686Orientation.signs box27686_30_gram877_run0 0 0 3 7 (15942756206754) true = box27686_30_gram877_right := by decide +kernel

private def box27686_30_gram878_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram877_left.bind (run row27686Orientation.signs 32 0x7352753252b6b265b573b273b352b732b7a852b6b265ba73b573b273b732b7a8b398b26587939873b573b792ba8192a0a9409740b398b198b26590a3b1939873b57391738173a9409740b398b79497a387a392a390a38793a983b7839873a2735273a073a34140313270a9409740b39887a390a387939873a073537143717031))).map Grid.toRows)
private def box27686_30_gram878_run0 : Option (Grid 12) := box27686_30_gram878_run0Rows.map Grid.ofRows
private theorem box27686_30_gram878_run0_eq : (box27686_30_gram877_left.bind (run row27686Orientation.signs 32 0x7352753252b6b265b573b273b352b732b7a852b6b265ba73b573b273b732b7a8b398b26587939873b573b792ba8192a0a9409740b398b198b26590a3b1939873b57391738173a9409740b398b79497a387a392a390a38793a983b7839873a2735273a073a34140313270a9409740b39887a390a387939873a073537143717031)) = box27686_30_gram878_run0 := by decide +kernel

private def box27686_30_gram878_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram878_run0.bind (run row27686Orientation.signs 32 0x7352753252b6b265b573b273b352b732b7a852b6b265ba73b573b273b732b7a8b398b26587939873b573b792ba8192a0a9409740b398b198b26590a3b1939873))).map Grid.toRows)
private def box27686_30_gram878_run32 : Option (Grid 12) := box27686_30_gram878_run32Rows.map Grid.ofRows
private theorem box27686_30_gram878_run32_eq : (box27686_30_gram878_run0.bind (run row27686Orientation.signs 32 0x7352753252b6b265b573b273b352b732b7a852b6b265ba73b573b273b732b7a8b398b26587939873b573b792ba8192a0a9409740b398b198b26590a3b1939873)) = box27686_30_gram878_run32 := by decide +kernel

private theorem box27686_30_gram878_run : box27686_30_gram877_left.bind (run row27686Orientation.signs 64 0x7352753252b6b265b573b273b352b732b7a852b6b265ba73b573b273b732b7a8b398b26587939873b573b792ba8192a0a9409740b398b198b26590a3b1939873b57391738173a9409740b398b79497a387a392a390a38793a983b7839873a2735273a073a34140313270a9409740b39887a390a387939873a073537143717031) = box27686_30_gram878_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x7352753252b6b265b573b273b352b732b7a852b6b265ba73b573b273b732b7a8b398b26587939873b573b792ba8192a0a9409740b398b198b26590a3b1939873b57391738173a9409740b398b79497a387a392a390a38793a983b7839873a2735273a073a34140313270a9409740b39887a390a387939873a073537143717031 box27686_30_gram878_run0_eq (box27686_30_gram878_run32_eq)

def box27686_30_gram878 : Tree 12 := .close 64 0x7352753252b6b265b573b273b352b732b7a852b6b265ba73b573b273b732b7a8b398b26587939873b573b792ba8192a0a9409740b398b198b26590a3b1939873b57391738173a9409740b398b79497a387a392a390a38793a983b7839873a2735273a073a34140313270a9409740b39887a390a387939873a073537143717031
private theorem box27686_30_gram878_checked : box27686_30_gram878.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram877_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram878_run (by decide +kernel)

private def box27686_30_gram879_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram877_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b7a8b2a852b6b265b2a38793b5738273ba81b781b398b198b794b19397839873917381739740b39887a390a387939873a2735273a34140313270974043717031))).map Grid.toRows)
private def box27686_30_gram879_run0 : Option (Grid 12) := box27686_30_gram879_run0Rows.map Grid.ofRows
private theorem box27686_30_gram879_run0_eq : (box27686_30_gram877_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b7a8b2a852b6b265b2a38793b5738273ba81b781b398b198b794b19397839873917381739740b39887a390a387939873a2735273a34140313270974043717031)) = box27686_30_gram879_run0 := by decide +kernel

private def box27686_30_gram879_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram879_run0.bind (run row27686Orientation.signs 6 0xb265b573b273b753b562b732))).map Grid.toRows)
private def box27686_30_gram879_run32 : Option (Grid 12) := box27686_30_gram879_run32Rows.map Grid.ofRows
private theorem box27686_30_gram879_run32_eq : (box27686_30_gram879_run0.bind (run row27686Orientation.signs 6 0xb265b573b273b753b562b732)) = box27686_30_gram879_run32 := by decide +kernel

private theorem box27686_30_gram879_run : box27686_30_gram877_right.bind (run row27686Orientation.signs 38 0xb265b573b273b753b562b732b7a8b2a852b6b265b2a38793b5738273ba81b781b398b198b794b19397839873917381739740b39887a390a387939873a2735273a34140313270974043717031) = box27686_30_gram879_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xb265b573b273b753b562b732b7a8b2a852b6b265b2a38793b5738273ba81b781b398b198b794b19397839873917381739740b39887a390a387939873a2735273a34140313270974043717031 box27686_30_gram879_run0_eq (box27686_30_gram879_run32_eq)

def box27686_30_gram879 : Tree 12 := .close 38 0xb265b573b273b753b562b732b7a8b2a852b6b265b2a38793b5738273ba81b781b398b198b794b19397839873917381739740b39887a390a387939873a2735273a34140313270974043717031
private theorem box27686_30_gram879_checked : box27686_30_gram879.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram877_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram879_run (by decide +kernel)

def box27686_30_gram877 : Tree 12 := .split 14 0xa940974090a3a0515031a94087a3a983a07350735371a34175a1a471 3 7 (15942756206754) box27686_30_gram878 box27686_30_gram879
private theorem box27686_30_gram877_checked : box27686_30_gram877.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram875_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram877_run box27686_30_gram877_left_eq box27686_30_gram877_right_eq box27686_30_gram878_checked box27686_30_gram879_checked

def box27686_30_gram875 : Tree 12 := .split 28 0x87938493987398408471879384938073984084a78793849392739073807398719740914087a3a341403132709143a471a371437197417031 1 10 (130499680364681) box27686_30_gram876 box27686_30_gram877
private theorem box27686_30_gram875_checked : box27686_30_gram875.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram871_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram875_run box27686_30_gram875_left_eq box27686_30_gram875_right_eq box27686_30_gram876_checked box27686_30_gram877_checked

def box27686_30_gram871 : Tree 12 := .split 1 0x9173 1 7 (-108467895340889) box27686_30_gram872 box27686_30_gram875
private theorem box27686_30_gram871_checked : box27686_30_gram871.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram853_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram871_run box27686_30_gram871_left_eq box27686_30_gram871_right_eq box27686_30_gram872_checked box27686_30_gram875_checked

def box27686_30_gram853 : Tree 12 := .split 0 0x0 3 7 (10076956707081) box27686_30_gram854 box27686_30_gram871
theorem box27686_30_gram853_checked : box27686_30_gram853.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram852_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram853_run box27686_30_gram853_left_eq box27686_30_gram853_right_eq box27686_30_gram854_checked box27686_30_gram871_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
